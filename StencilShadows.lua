--[[
	Real-Time Stencil Shadows (GUI edition)  v3
	------------------------------------------------------------
	A client-side recreation of the old Roblox stencil-shadow look:
	hard, flat, evenly dark shadows cast by the sun (or moon) onto the
	map, from the map, players and loose parts.

	How it works
	  * Every part is sampled (corners / edges / curve rings).
	  * Each sample is raycast away from the light to find the surface
	    its shadow lands on.
	  * Samples are projected onto that surface, wrapped in a convex
	    hull and clipped to the receiving face.
	  * Overlapping shadows on the same face are merged with polygon
	    subtraction, so two shadows never stack into a darker patch
	    (this is what the old stencil buffer did).
	  * Map shadows are baked per chunk into EditableMeshes (wedge
	    triangles if EditableMesh is unavailable). Characters and moving
	    parts use pooled wedge triangles refreshed every frame or so.
	  * Shadows are black Neon: Neon ignores lighting, so there is no
	    shine or reflection on them.
	  * Roblox's own shadows are hidden per part (CastShadow), so the
	    map's lighting and ambient stay exactly as the game made them.

	Everything is controlled from the on-screen GUI (no keybinds).
	Re-executing the script unloads the previous copy first.
]]

--// Services
local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local Lighting = game:GetService("Lighting")
local AssetService = game:GetService("AssetService")
local UserInputService = game:GetService("UserInputService")
local CoreGui = game:GetService("CoreGui")

local LocalPlayer = Players.LocalPlayer
local Terrain = workspace.Terrain

--// Unload a previous copy
local G = (getgenv and getgenv()) or _G
if G.__StencilShadows and G.__StencilShadows.Unload then
	pcall(G.__StencilShadows.Unload)
end

--// Settings (all editable from the GUI)
local Settings = {
	Enabled = true,
	Darkness = 0.5,           -- 0..1, how dark shadows are
	RenderDistance = 250,     -- studs around the camera
	Quality = 1,              -- 1..3, sample density
	MovingRate = 15,          -- character / moving shadow updates per second
	SunThreshold = 3,         -- degrees the light must move before re-baking
	FrameBudget = 2,          -- ms of baking work per frame
	MaxMoving = 20,           -- max loose/moving parts with live shadows
	MergeOverlaps = true,     -- stencil-style: overlaps never get darker
	MoonShadows = true,
	CharacterShadows = true,
	MovingShadows = true,
	TransparentShadows = false,
	HideRobloxShadows = true,
}

--// Constants
local CHUNK_SIZE = 128
local SURFACE_OFFSET = 0.08
local WEDGE_THICKNESS = 0.002 -- thin, so wedge sides never show as dark seams
local MAX_RAY = 512
local MAX_TRIS_PER_MESH = 5000
local MIN_CAST_HEIGHT = 0.3   -- casters flush with a surface don't shadow it
local MIN_AREA = 0.002

--// State
local running = true
local connections = {}

local info = {}          -- part -> {cf, chunk, dyn, still}
local chunks = {}        -- key -> chunk
local dynamicSet = {}    -- part -> true (loose / moving parts)
local charModels = {}    -- model -> true (players and NPCs)
local charParts = {}     -- model -> {list = {...}, t = time}
local origCast = {}      -- part -> original CastShadow
local staticReg = {}     -- receiver -> faceKey -> chunkKey -> merged polys
local movingList = {}
local currentLight, lightName = nil, "None"
local bakedLight = nil
local useEditable = false
local stats = { dynTris = 0 }
local indexDone = false

--// Shadow container
local Root = Instance.new("Folder")
Root.Name = "StencilShadows"
local StaticFolder = Instance.new("Folder")
StaticFolder.Name = "Static"
StaticFolder.Parent = Root
local DynFolder = Instance.new("Folder")
DynFolder.Name = "Live"
DynFolder.Parent = Root
Root.Parent = workspace

local SHADOW_COLOR = Color3.new(0, 0, 0)

local function styleShadowPart(p)
	p.Anchored = true
	p.CanCollide = false
	p.CanTouch = false
	p.CanQuery = false
	p.CastShadow = false
	p.Massless = true
	p.Material = Enum.Material.Neon -- unlit: no specular, no reflections
	p.Reflectance = 0
	p.Color = SHADOW_COLOR
	p.Transparency = 1 - Settings.Darkness
end

local function applyVisuals()
	local t = 1 - Settings.Darkness
	for _, d in Root:GetDescendants() do
		if d:IsA("BasePart") then d.Transparency = t end
	end
end

--// Budget helper
local function makeBudget()
	local start = os.clock()
	return function()
		if os.clock() - start > Settings.FrameBudget / 1000 then
			RunService.Heartbeat:Wait()
			start = os.clock()
		end
	end
end

--// Roblox shadow hiding (per part, lighting untouched)
local function getCast(p)
	local o = origCast[p]
	if o == nil then return p.CastShadow end
	return o
end

local function hideCast(p)
	if Settings.Enabled and Settings.HideRobloxShadows then
		if origCast[p] == nil then origCast[p] = p.CastShadow end
		if p.CastShadow then p.CastShadow = false end
	end
end

local function restoreAllCast()
	for p, o in origCast do
		if p.Parent then pcall(function() p.CastShadow = o end) end
	end
	origCast = {}
end

--==================================================================
--// 2D polygon helpers (polygons are CCW lists of {x, y})
--==================================================================
local function hull2D(pts)
	table.sort(pts, function(a, b)
		return a[1] < b[1] or (a[1] == b[1] and a[2] < b[2])
	end)
	local function cross(o, a, b)
		return (a[1] - o[1]) * (b[2] - o[2]) - (a[2] - o[2]) * (b[1] - o[1])
	end
	local lower, upper = {}, {}
	for i = 1, #pts do
		local p = pts[i]
		while #lower >= 2 and cross(lower[#lower - 1], lower[#lower], p) <= 1e-9 do
			lower[#lower] = nil
		end
		lower[#lower + 1] = p
	end
	for i = #pts, 1, -1 do
		local p = pts[i]
		while #upper >= 2 and cross(upper[#upper - 1], upper[#upper], p) <= 1e-9 do
			upper[#upper] = nil
		end
		upper[#upper + 1] = p
	end
	lower[#lower] = nil
	upper[#upper] = nil
	for i = 1, #upper do lower[#lower + 1] = upper[i] end
	return lower
end

local function area2D(poly)
	local a = 0
	local n = #poly
	for i = 1, n do
		local p, q = poly[i], poly[i % n + 1]
		a += p[1] * q[2] - q[1] * p[2]
	end
	return a * 0.5
end

local function withBox(poly)
	local x0, y0, x1, y1 = math.huge, math.huge, -math.huge, -math.huge
	for _, p in poly do
		if p[1] < x0 then x0 = p[1] end
		if p[1] > x1 then x1 = p[1] end
		if p[2] < y0 then y0 = p[2] end
		if p[2] > y1 then y1 = p[2] end
	end
	poly.x0, poly.y0, poly.x1, poly.y1 = x0, y0, x1, y1
	return poly
end

-- keep the part where p[ax] <= lim (less) or p[ax] >= lim (not less)
local function clipAxis(poly, ax, lim, less)
	local out = {}
	local n = #poly
	for i = 1, n do
		local A, B = poly[i], poly[i % n + 1]
		local da = less and (A[ax] - lim) or (lim - A[ax])
		local db = less and (B[ax] - lim) or (lim - B[ax])
		if da <= 0 then out[#out + 1] = A end
		if (da <= 0) ~= (db <= 0) then
			local t = da / (da - db)
			out[#out + 1] = { A[1] + (B[1] - A[1]) * t, A[2] + (B[2] - A[2]) * t }
		end
	end
	return out
end

-- keep the side of line a->b that is left (keepLeft) or right
local function clipEdge(poly, a, b, keepLeft)
	local ex, ey = b[1] - a[1], b[2] - a[2]
	local out = {}
	local n = #poly
	for i = 1, n do
		local A, B = poly[i], poly[i % n + 1]
		local sa = ex * (A[2] - a[2]) - ey * (A[1] - a[1])
		local sb = ex * (B[2] - a[2]) - ey * (B[1] - a[1])
		if not keepLeft then sa, sb = -sa, -sb end
		if sa >= 0 then out[#out + 1] = A end
		if (sa >= 0) ~= (sb >= 0) then
			local t = sa / (sa - sb)
			out[#out + 1] = { A[1] + (B[1] - A[1]) * t, A[2] + (B[2] - A[2]) * t }
		end
	end
	return out
end

-- P minus Q (both convex, CCW) -> list of convex pieces
local function difference(P, Q)
	local out = {}
	local rem = P
	local n = #Q
	for i = 1, n do
		local a, b = Q[i], Q[i % n + 1]
		local outside = clipEdge(rem, a, b, false)
		if #outside >= 3 and area2D(outside) > MIN_AREA then
			out[#out + 1] = withBox(outside)
		end
		rem = clipEdge(rem, a, b, true)
		if #rem < 3 then break end
	end
	return out
end

local function subtract(pieces, Q)
	local out = {}
	for _, P in pieces do
		if P.x1 <= Q.x0 or P.x0 >= Q.x1 or P.y1 <= Q.y0 or P.y0 >= Q.y1 then
			out[#out + 1] = P
		else
			for _, d in difference(P, Q) do out[#out + 1] = d end
		end
	end
	return out
end

-- Union-by-subtraction: returns non-overlapping convex pieces covering
-- the union of `polys`, minus anything covered by `blockerLists`.
-- A grid keeps it fast, so there is no cap and nothing ever overlaps.
local MERGE_CELL = 16
local function mergePolys(polys, blockerLists)
	local result, grid, big = {}, {}, {}
	for _, P in polys do
		local pieces = { P }
		if blockerLists then
			for _, list in blockerLists do
				for _, Q in list do
					pieces = subtract(pieces, Q)
					if #pieces == 0 then break end
				end
				if #pieces == 0 then break end
			end
		end
		if #pieces > 0 then
			local seen = {}
			local function against(cell)
				for _, Q in cell do
					if not seen[Q] then
						seen[Q] = true
						pieces = subtract(pieces, Q)
						if #pieces == 0 then return true end
					end
				end
				return false
			end
			local done = against(big)
			if not done then
				for gx = math.floor(P.x0 / MERGE_CELL), math.floor(P.x1 / MERGE_CELL) do
					for gy = math.floor(P.y0 / MERGE_CELL), math.floor(P.y1 / MERGE_CELL) do
						local cell = grid[gx * 1048576 + gy]
						if cell and against(cell) then
							done = true
							break
						end
					end
					if done then break end
				end
			end
		end
		for _, pc in pieces do
			result[#result + 1] = pc
			local cx0, cx1 = math.floor(pc.x0 / MERGE_CELL), math.floor(pc.x1 / MERGE_CELL)
			local cy0, cy1 = math.floor(pc.y0 / MERGE_CELL), math.floor(pc.y1 / MERGE_CELL)
			if (cx1 - cx0 + 1) * (cy1 - cy0 + 1) > 256 then
				big[#big + 1] = pc -- huge sunset shadows: checked against everything
			else
				for gx = cx0, cx1 do
					for gy = cy0, cy1 do
						local k = gx * 1048576 + gy
						local cell = grid[k]
						if not cell then
							cell = {}
							grid[k] = cell
						end
						cell[#cell + 1] = pc
					end
				end
			end
		end
	end
	return result
end

--==================================================================
--// 3D helpers
--==================================================================
local AXES = { Vector3.xAxis, Vector3.yAxis, Vector3.zAxis }

-- If the receiver is a block, return the face that was hit so the
-- shadow can be clipped to it and merged with others on that face.
local function blockFace(part, normal)
	if not part:IsA("Part") or part.Shape ~= Enum.PartType.Block then return nil end
	local cf = part.CFrame
	local ln = cf:VectorToObjectSpace(normal)
	local comps = { ln.X, ln.Y, ln.Z }
	local best, bestAbs = 1, 0
	for i = 1, 3 do
		if math.abs(comps[i]) > bestAbs then best, bestAbs = i, math.abs(comps[i]) end
	end
	if bestAbs < 0.97 then return nil end
	local sign = comps[best] > 0 and 1 or -1
	local half = part.Size * 0.5
	local halves = { half.X, half.Y, half.Z }
	local n = cf:VectorToWorldSpace(AXES[best] * sign)
	local f = { key = best * sign, n = n, c = cf.Position + n * halves[best] }
	local k = 1
	for i = 1, 3 do
		if i ~= best then
			f["e" .. k] = cf:VectorToWorldSpace(AXES[i])
			f["h" .. k] = halves[i]
			k += 1
		end
	end
	return f
end

local function normalKey(n)
	return math.floor(n.X * 8 + 0.5) * 10000 + math.floor(n.Y * 8 + 0.5) * 100 + math.floor(n.Z * 8 + 0.5)
end

local function perpBasis(n)
	local u = (math.abs(n.Y) < 0.9 and n:Cross(Vector3.yAxis) or n:Cross(Vector3.xAxis)).Unit
	return u, n:Cross(u)
end

--// Sample points for a caster
local EDGE_STEP = { 16, 8, 5, 3 }
local function samplePoints(part, L)
	local q = Settings.Quality
	local cf, s = part.CFrame, part.Size * 0.5
	local pts = {}
	local shape = part:IsA("Part") and part.Shape or nil

	if shape == Enum.PartType.Ball then
		local r = math.min(s.X, s.Y, s.Z)
		local u, v = perpBasis(L)
		local n = 8 + 4 * q
		for i = 1, n do
			local a = i / n * math.pi * 2
			pts[#pts + 1] = cf.Position + (u * math.cos(a) + v * math.sin(a)) * r
		end
	elseif shape == Enum.PartType.Cylinder then
		local r = math.min(s.Y, s.Z)
		local n = 8 + 4 * q
		for i = 1, n do
			local a = i / n * math.pi * 2
			local y, z = math.cos(a) * r, math.sin(a) * r
			pts[#pts + 1] = cf * Vector3.new(s.X, y, z)
			pts[#pts + 1] = cf * Vector3.new(-s.X, y, z)
		end
	elseif part:IsA("WedgePart") then
		for _, x in { -1, 1 } do
			pts[#pts + 1] = cf * Vector3.new(x * s.X, -s.Y, -s.Z)
			pts[#pts + 1] = cf * Vector3.new(x * s.X, -s.Y, s.Z)
			pts[#pts + 1] = cf * Vector3.new(x * s.X, s.Y, s.Z)
		end
	else
		local corners = {}
		for k = 0, 7 do
			local x = bit32.band(k, 1) == 0 and -1 or 1
			local y = bit32.band(k, 2) == 0 and -1 or 1
			local z = bit32.band(k, 4) == 0 and -1 or 1
			local c = cf * Vector3.new(x * s.X, y * s.Y, z * s.Z)
			corners[k] = c
			pts[#pts + 1] = c
		end
		local step = EDGE_STEP[q] or 8
		for k = 0, 7 do
			for _, b in { 1, 2, 4 } do
				if bit32.band(k, b) == 0 then
					local a, c = corners[k], corners[bit32.bor(k, b)]
					local segs = math.clamp(math.floor((c - a).Magnitude / step), 0, 8)
					for i = 1, segs - 1 do
						pts[#pts + 1] = a:Lerp(c, i / segs)
					end
				end
			end
		end
	end
	return pts
end

--// Raycasting
local staticParams = RaycastParams.new()
staticParams.FilterType = Enum.RaycastFilterType.Exclude
staticParams.IgnoreWater = true
local dynParams = RaycastParams.new()
dynParams.FilterType = Enum.RaycastFilterType.Exclude
dynParams.IgnoreWater = true

local function refreshStaticFilter()
	local list = { Root }
	for m in charModels do
		if m.Parent then list[#list + 1] = m else charModels[m] = nil end
	end
	staticParams.FilterDescendantsInstances = list
end

local function castRay(origin, dirU, params, allowDynamic)
	local remaining = MAX_RAY
	for _ = 1, 6 do
		local r = workspace:Raycast(origin, dirU * remaining, params)
		if not r then return nil end
		local inst = r.Instance
		local ok = true
		if inst ~= Terrain then
			if inst.Transparency >= 0.9 then
				ok = false -- invisible walls never receive shadows
			elseif not allowDynamic then
				local i = info[inst]
				if not i or i.dyn then ok = false end
			end
		end
		if ok then return r end
		remaining -= (r.Position - origin).Magnitude + 0.02
		if remaining <= 0 then return nil end
		origin = r.Position + dirU * 0.02
	end
	return nil
end

--==================================================================
--// Planes. Every shadow is stored on a plane shared by ALL coplanar
--// surfaces (keyed by rounded normal + distance), so shadows falling
--// on touching or overlapping parts are merged together too.
--==================================================================
local planeCache = {}
local function getPlane(n, point)
	local nx = math.floor(n.X * 400 + 0.5)
	local ny = math.floor(n.Y * 400 + 0.5)
	local nz = math.floor(n.Z * 400 + 0.5)
	local dk = math.floor(point:Dot(n) * 10 + 0.5) -- 0.1 stud steps
	local key = nx .. "," .. ny .. "," .. nz .. ":" .. dk
	local pl = planeCache[key]
	if not pl then
		local nr = Vector3.new(nx, ny, nz)
		nr = nr.Magnitude > 0 and nr.Unit or Vector3.yAxis
		local u, v = perpBasis(nr)
		pl = { key = key, n = nr, d = dk / 10, u = u, v = v }
		planeCache[key] = pl
	end
	return pl
end

-- the receiving block face as a CCW rectangle in plane coordinates
local function faceRect(f, pl)
	local c, a, b = f.c, f.e1 * f.h1, f.e2 * f.h2
	local ws = { c + a + b, c - a + b, c - a - b, c + a - b }
	local r = {}
	for i, w in ws do r[i] = { w:Dot(pl.u), w:Dot(pl.v) } end
	if area2D(r) < 0 then r[2], r[4] = r[4], r[2] end
	return r
end

-- shadow polygon of `pts` (caster points) on plane `pl`, clipped to `rect`
local function shadowPoly(pts, dirU, pl, rect)
	local n = pl.n
	local denom = dirU:Dot(n)
	if denom > -0.05 then return nil end -- surface faces away from the light

	-- casters flush with / below this surface don't shadow it
	local maxH = -math.huge
	for _, p in pts do
		local h = p:Dot(n) - pl.d
		if h > maxH then maxH = h end
	end
	if maxH < MIN_CAST_HEIGHT then return nil end

	local proj = {}
	for _, o in pts do
		local t = (pl.d - o:Dot(n)) / denom
		if t > -0.1 and t < MAX_RAY then
			local q = o + dirU * t
			proj[#proj + 1] = { q:Dot(pl.u), q:Dot(pl.v) }
		end
	end
	if #proj < 3 then return nil end
	local poly = hull2D(proj)
	if rect then
		for i = 1, 4 do
			if #poly < 3 then break end
			poly = clipEdge(poly, rect[i], rect[i % 4 + 1], true)
		end
	end
	if #poly < 3 or area2D(poly) <= MIN_AREA then return nil end
	return withBox(poly)
end

local function addPoly(faces, pl, poly)
	local e = faces[pl.key]
	if not e then
		e = { pl = pl, polys = {} }
		faces[pl.key] = e
	end
	e.polys[#e.polys + 1] = poly
end

-- plane + clip rectangle for a receiver hit
local function receiverPlane(inst, normal, avgPoint, hits)
	if inst == Terrain then
		return getPlane(normal, avgPoint), nil
	end
	local f = blockFace(inst, normal)
	if f then
		local pl = getPlane(f.n, f.c)
		return pl, faceRect(f, pl)
	end
	-- non-block receiver: a single hit on a small curved part would float
	if hits < 2 and inst.Size.Magnitude < 12 then return nil end
	return getPlane(normal, avgPoint), nil
end

--// Shadow polygons for one map / loose part (raycast per sample point)
local function casterShadows(part, L, params, allowDynamic, faces)
	local pts = samplePoints(part, L)
	local dirU = -L
	local back = L * 0.08
	local origins = table.create(#pts)
	local groups, index = {}, {}

	for i, p in pts do
		local o = p + back
		origins[i] = o
		local r = castRay(o, dirU, params, allowDynamic)
		if r then
			local inst = r.Instance
			local face = inst ~= Terrain and blockFace(inst, r.Normal) or nil
			local key = face and face.key or (inst == Terrain and 0 or normalKey(r.Normal))
			local byInst = index[inst]
			if not byInst then
				byInst = {}
				index[inst] = byInst
			end
			local g = byInst[key]
			if not g then
				g = { inst = inst, sumP = Vector3.zero, sumN = Vector3.zero, c = 0 }
				byInst[key] = g
				groups[#groups + 1] = g
			end
			g.sumP += r.Position
			g.sumN += r.Normal
			g.c += 1
		end
	end

	for _, g in groups do
		local n = g.sumN.Magnitude > 1e-4 and g.sumN.Unit or Vector3.yAxis
		local pl, rect = receiverPlane(g.inst, n, g.sumP / g.c, g.c)
		if pl then
			local poly = shadowPoly(origins, dirU, pl, rect)
			if poly then addPoly(faces, pl, poly) end
		end
	end
end

local function faceTris(e, polys, out)
	local pl = e.pl
	local base = pl.n * (pl.d + SURFACE_OFFSET)
	local u, v = pl.u, pl.v
	for _, P in polys do
		local a = base + u * P[1][1] + v * P[1][2]
		for k = 2, #P - 1 do
			out[#out + 1] = a
			out[#out + 1] = base + u * P[k][1] + v * P[k][2]
			out[#out + 1] = base + u * P[k + 1][1] + v * P[k + 1][2]
		end
	end
end

--==================================================================
--// Character silhouettes. Body parts, accessories, packages and held
--// tools use their real mesh shape when Roblox lets the mesh load;
--// otherwise a rounded shape that matches the part.
--==================================================================
local function fibDirs(n)
	local t = {}
	for i = 0, n - 1 do
		local y = 1 - (i + 0.5) / n * 2
		local r = math.sqrt(1 - y * y)
		local th = i * 2.399963
		t[#t + 1] = Vector3.new(math.cos(th) * r, y, math.sin(th) * r)
	end
	return t
end
local MESH_DIRS = fibDirs(90)
local ROUND_DIRS = fibDirs(40)

local meshCache = {}   -- normalized id -> data | true (loading) | false (failed)
local meshLoading = 0

local function normalizeId(id)
	if type(id) == "number" then
		return id > 0 and ("rbxassetid://" .. id) or nil
	end
	if type(id) ~= "string" or id == "" then return nil end
	local num = id:match("id=(%d+)") or id:match("(%d+)%s*$")
	return num and ("rbxassetid://" .. num) or nil
end

-- keep only the points that stick out furthest in 90 directions:
-- a few dozen points that trace the mesh's outline from any angle
local function extremePoints(verts)
	local out, seen = {}, {}
	for _, d in MESH_DIRS do
		local best, bestDot = nil, -math.huge
		for _, p in verts do
			local k = p:Dot(d)
			if k > bestDot then best, bestDot = p, k end
		end
		if best and not seen[best] then
			seen[best] = true
			out[#out + 1] = best
		end
	end
	return out
end

local function loadMesh(id)
	if meshLoading >= 2 then return end -- try again on a later frame
	meshCache[id] = true
	meshLoading += 1
	task.spawn(function()
		local em
		local ok = pcall(function() em = AssetService:CreateEditableMeshAsync(Content.fromUri(id)) end)
		if not ok or not em then
			ok = pcall(function() em = AssetService:CreateEditableMeshAsync(id) end)
		end
		local result = false
		if ok and em then
			pcall(function()
				local verts = {}
				local mn, mx
				for _, vid in em:GetVertices() do
					local p = em:GetPosition(vid)
					verts[#verts + 1] = p
					mn = mn and mn:Min(p) or p
					mx = mx and mx:Max(p) or p
				end
				if #verts >= 4 then
					result = { pts = extremePoints(verts), center = (mn + mx) / 2, size = mx - mn }
				end
			end)
			pcall(function() em:Destroy() end)
		end
		meshCache[id] = result
		meshLoading -= 1
	end)
end

local function getMesh(rawId)
	local id = normalizeId(rawId)
	if not id then return nil end
	local m = meshCache[id]
	if m == nil then
		loadMesh(id)
		return nil
	end
	if m == true or m == false then return nil end
	return m
end

local function sgnPow(x)
	return (x < 0 and -1 or 1) * math.abs(x) ^ 0.35
end

local function roundedBox(cf, h, out)
	for _, d in ROUND_DIRS do
		out[#out + 1] = cf * Vector3.new(sgnPow(d.X) * h.X, sgnPow(d.Y) * h.Y, sgnPow(d.Z) * h.Z)
	end
end

local function ellipsoid(cf, h, out)
	for _, d in ROUND_DIRS do
		out[#out + 1] = cf * (d * h)
	end
end

local function headShape(cf, r, hh, out)
	for _, ring in { { hh, 0.78 }, { hh * 0.7, 1 }, { -hh * 0.7, 1 }, { -hh, 0.78 } } do
		for i = 1, 14 do
			local a = i / 14 * math.pi * 2
			out[#out + 1] = cf * Vector3.new(math.cos(a) * r * ring[2], ring[1], math.sin(a) * r * ring[2])
		end
	end
end

local function safeDiv(a, b)
	return Vector3.new(
		b.X > 1e-4 and a.X / b.X or 1,
		b.Y > 1e-4 and a.Y / b.Y or 1,
		b.Z > 1e-4 and a.Z / b.Z or 1
	)
end

-- world-space outline points for one character part
local function characterShape(p, packageMesh, L)
	local cf = p.CFrame
	local out = {}

	if packageMesh then -- R6 package limb (CharacterMesh)
		local m = getMesh(packageMesh)
		if m then
			for _, v in m.pts do out[#out + 1] = cf * v end
			return out
		end
		roundedBox(cf, p.Size * 0.5, out)
		return out
	end

	if p:IsA("MeshPart") then
		local m = getMesh(p.MeshId)
		if m then
			local scale = safeDiv(p.Size, m.size)
			for _, v in m.pts do out[#out + 1] = cf * ((v - m.center) * scale) end
			return out
		end
		roundedBox(cf, p.Size * 0.5, out)
		return out
	end

	local sm = p:FindFirstChildOfClass("SpecialMesh")
	if sm then
		local t = sm.MeshType
		if t == Enum.MeshType.FileMesh then
			local m = getMesh(sm.MeshId)
			if m then
				local off = sm.Offset
				local sc = sm.Scale
				for _, v in m.pts do out[#out + 1] = cf * (v * sc + off) end
				return out
			end
			ellipsoid(cf, p.Size * 0.5, out)
			return out
		elseif t == Enum.MeshType.Head then
			local s = p.Size * sm.Scale
			headShape(cf * CFrame.new(sm.Offset), math.min(s.X, s.Z) * 0.5, s.Y * 0.5, out)
			return out
		elseif t == Enum.MeshType.Sphere then
			ellipsoid(cf * CFrame.new(sm.Offset), p.Size * sm.Scale * 0.5, out)
			return out
		end
	end

	if p:IsA("Part") and p.Shape == Enum.PartType.Ball then
		ellipsoid(cf, Vector3.one * math.min(p.Size.X, p.Size.Y, p.Size.Z) * 0.5, out)
		return out
	end
	-- plain blocks (classic R6 limbs, tool parts) stay sharp
	return samplePoints(p, L)
end

--==================================================================
--// Static registry: map shadows per plane, so live shadows can avoid
--// stacking on top of them. Indexed in a grid for fast lookups.
--==================================================================
local GRID = 24

local function regRemoveChunk(ch)
	for _, key in ch.regs do
		local e = staticReg[key]
		if e then
			e.chunks[ch.key] = nil
			e.grid = nil
			if next(e.chunks) == nil then staticReg[key] = nil end
		end
	end
	ch.regs = {}
end

local function regAdd(ch, pl, polys)
	if #polys == 0 then return end
	local e = staticReg[pl.key]
	if not e then
		e = { chunks = {} }
		staticReg[pl.key] = e
	end
	e.chunks[ch.key] = polys
	e.grid = nil
	ch.regs[#ch.regs + 1] = pl.key
end

-- map shadows on this plane from every other chunk
local function regOtherChunks(key, exceptKey)
	local e = staticReg[key]
	if not e then return nil end
	local lists = {}
	for k, list in e.chunks do
		if k ~= exceptKey then lists[#lists + 1] = list end
	end
	return lists
end

-- map shadows on this plane near a box (for live shadows)
local function regNear(key, x0, y0, x1, y1)
	local e = staticReg[key]
	if not e then return nil end
	if not e.grid then
		local grid = {}
		for _, list in e.chunks do
			for _, Q in list do
				for gx = math.floor(Q.x0 / GRID), math.floor(Q.x1 / GRID) do
					for gy = math.floor(Q.y0 / GRID), math.floor(Q.y1 / GRID) do
						local k = gx .. ":" .. gy
						local cell = grid[k]
						if not cell then
							cell = {}
							grid[k] = cell
						end
						cell[#cell + 1] = Q
					end
				end
			end
		end
		e.grid = grid
	end
	local lists, seen = {}, {}
	for gx = math.floor(x0 / GRID), math.floor(x1 / GRID) do
		for gy = math.floor(y0 / GRID), math.floor(y1 / GRID) do
			local cell = e.grid[gx .. ":" .. gy]
			if cell and not seen[cell] then
				seen[cell] = true
				lists[#lists + 1] = cell
			end
		end
	end
	return lists
end

--==================================================================
--// Rendering: wedge triangles and EditableMesh baking
--==================================================================
local function newWedge()
	local w = Instance.new("WedgePart")
	w.TopSurface = Enum.SurfaceType.Smooth
	w.BottomSurface = Enum.SurfaceType.Smooth
	styleShadowPart(w)
	return w
end

local function placeTri(a, b, c, w1, w2)
	local ab, ac, bc = b - a, c - a, c - b
	local abd, acd, bcd = ab:Dot(ab), ac:Dot(ac), bc:Dot(bc)
	if abd > acd and abd > bcd then
		c, a = a, c
	elseif acd > bcd and acd > abd then
		a, b = b, a
	end
	ab, ac, bc = b - a, c - a, c - b
	local cr = ac:Cross(ab)
	if cr.Magnitude < 1e-5 or bc.Magnitude < 1e-3 then return false end
	local right = cr.Unit
	local up = bc:Cross(right).Unit
	local back = bc.Unit
	local height = math.abs(ab:Dot(up))
	w1.Size = Vector3.new(WEDGE_THICKNESS, height, math.abs(ab:Dot(back)))
	w1.CFrame = CFrame.fromMatrix((a + b) / 2, right, up, back)
	w2.Size = Vector3.new(WEDGE_THICKNESS, height, math.abs(ac:Dot(back)))
	w2.CFrame = CFrame.fromMatrix((a + c) / 2, -right, up, -back)
	return true
end

local function destroyMeshes(list)
	for _, m in list do
		if m.part then m.part:Destroy() end
		if m.em then pcall(function() m.em:Destroy() end) end
	end
end

local function bakeWedges(tris, parent, budget)
	local list = {}
	for k = 1, #tris, 3 do
		local w1, w2 = newWedge(), newWedge()
		if placeTri(tris[k], tris[k + 1], tris[k + 2], w1, w2) then
			w1.Parent, w2.Parent = parent, parent
			list[#list + 1] = { part = w1 }
			list[#list + 1] = { part = w2 }
		else
			w1:Destroy()
			w2:Destroy()
		end
		if budget then budget() end
	end
	return list
end

local function bakeEditable(tris, parent, budget)
	local list = {}
	local i = 1
	while i <= #tris do
		local j = math.min(#tris, i + MAX_TRIS_PER_MESH * 3 - 1)
		local mn, mx = tris[i], tris[i]
		for k = i, j do
			mn = mn:Min(tris[k])
			mx = mx:Max(tris[k])
		end
		mn -= Vector3.one * 0.05
		mx += Vector3.one * 0.05
		local center = (mn + mx) / 2

		local ok, em = pcall(function() return AssetService:CreateEditableMesh() end)
		local done = false
		if ok and em then
			for k = i, j, 3 do
				local a = em:AddVertex(tris[k] - center)
				local b = em:AddVertex(tris[k + 1] - center)
				local c = em:AddVertex(tris[k + 2] - center)
				em:AddTriangle(a, b, c)
				em:AddTriangle(a, c, b) -- double sided
				if budget and (k % 600 == 1) then budget() end
			end
			-- tiny anchors so the mesh bounds never collapse to zero thickness
			for _, corner in { mn, mx } do
				local p = corner - center
				local a = em:AddVertex(p)
				local b = em:AddVertex(p + Vector3.new(0.001, 0, 0))
				local c = em:AddVertex(p + Vector3.new(0, 0, 0.001))
				em:AddTriangle(a, b, c)
			end
			local okMp, mp = pcall(function()
				return AssetService:CreateMeshPartAsync(Content.fromObject(em))
			end)
			if okMp and mp then
				styleShadowPart(mp)
				mp.CFrame = CFrame.new(center)
				mp.Parent = parent
				list[#list + 1] = { part = mp, em = em }
				done = true
			else
				pcall(function() em:Destroy() end)
			end
		end
		if not done then
			for _, w in bakeWedges(table.move(tris, i, j, 1, {}), parent, budget) do list[#list + 1] = w end
		end
		i = j + 1
	end
	return list
end

local function bake(tris, parent, budget)
	if #tris == 0 then return {} end
	if useEditable then return bakeEditable(tris, parent, budget) end
	return bakeWedges(tris, parent, budget)
end

--==================================================================
--// Part classification
--==================================================================
local function getCharModel(p)
	local m = p.Parent
	while m and m ~= workspace and m ~= game do
		if m:IsA("Model") and m:FindFirstChildOfClass("Humanoid") then return m end
		m = m.Parent
	end
	return nil
end

local function canCast(p)
	if not getCast(p) then return false end
	local tr = p.Transparency
	if tr >= 0.95 then return false end
	if tr > 0.4 and not Settings.TransparentShadows then return false end
	local s = p.Size
	if s.X + s.Y + s.Z < 0.6 then return false end
	if math.max(s.X, s.Y, s.Z) > 2048 then return false end
	return true
end

local function chunkKey(pos)
	local cx, cz = math.floor(pos.X / CHUNK_SIZE), math.floor(pos.Z / CHUNK_SIZE)
	return cx .. "," .. cz, cx, cz
end

local function addToChunk(p, i)
	local key, cx, cz = chunkKey(p.Position)
	local ch = chunks[key]
	if not ch then
		ch = {
			key = key,
			center = Vector3.new((cx + 0.5) * CHUNK_SIZE, 0, (cz + 0.5) * CHUNK_SIZE),
			parts = {},
			count = 0,
			meshes = {},
			regs = {},
			tris = 0,
			built = false,
			dirty = true,
		}
		chunks[key] = ch
	end
	ch.parts[p] = true
	ch.count += 1
	ch.dirty = true
	i.chunk = ch
	i.dyn = false
	i.cf = p.CFrame
end

local function removeFromChunk(p, i)
	local ch = i.chunk
	if ch and ch.parts[p] then
		ch.parts[p] = nil
		ch.count -= 1
		ch.dirty = true
	end
	i.chunk = nil
end

local function toDynamic(p, i)
	removeFromChunk(p, i)
	i.dyn = true
	i.still = os.clock()
	i.cf = p.CFrame
	dynamicSet[p] = true
end

local function toStatic(p, i)
	dynamicSet[p] = nil
	addToChunk(p, i)
end

local function indexPart(p)
	if info[p] or origCast[p] ~= nil or not p:IsA("BasePart") or p == Terrain then return end
	if p:IsDescendantOf(Root) then return end
	hideCast(p)
	local cm = getCharModel(p)
	if cm then
		charModels[cm] = true
		charParts[cm] = nil -- refresh its part list
		return
	end
	local i = { cf = p.CFrame, still = os.clock() }
	info[p] = i
	local root = p.AssemblyRootPart
	local anchored = p.Anchored or (root and root.Anchored)
	if not anchored and p.AssemblyLinearVelocity.Magnitude > 0.2 then
		toDynamic(p, i)
	else
		addToChunk(p, i)
	end
end

local function unindexPart(p)
	-- give the part its own shadow setting back (it may just be reparenting)
	local o = origCast[p]
	if o ~= nil then
		pcall(function() p.CastShadow = o end)
		origCast[p] = nil
	end
	local i = info[p]
	if not i then return end
	removeFromChunk(p, i)
	dynamicSet[p] = nil
	info[p] = nil
end

local function moved(a, b)
	return (a.Position - b.Position).Magnitude > 0.05
		or a.LookVector:Dot(b.LookVector) < 0.9999
		or a.UpVector:Dot(b.UpVector) < 0.9999
end

--// Light direction
local function getLight()
	local sun = Lighting:GetSunDirection()
	if sun.Y > 0.03 then return sun, "Sun" end
	if Settings.MoonShadows then
		local moon = Lighting:GetMoonDirection()
		if moon.Y > 0.03 then return moon, "Moon" end
	end
	return nil, "None"
end

local function markAllDirty()
	-- the old map shadows stay on screen until each chunk is re-baked
	staticReg = {}
	for _, ch in chunks do
		ch.regs = {}
		ch.dirty = true
	end
end

local function camPos()
	local cam = workspace.CurrentCamera
	return cam and cam.CFrame.Position or Vector3.zero
end

local function chunkDistance(ch, cp)
	local dx, dz = ch.center.X - cp.X, ch.center.Z - cp.Z
	return math.max(0, math.sqrt(dx * dx + dz * dz) - CHUNK_SIZE * 0.71)
end

--==================================================================
--// Static chunk baker
--==================================================================
local function buildChunk(ch, L)
	ch.dirty = false
	ch.building = true
	refreshStaticFilter()
	local budget = makeBudget()
	local list = {}
	for p in ch.parts do list[#list + 1] = p end

	local faces = {}
	for _, p in list do
		if not running then return end
		if p.Parent and ch.parts[p] and canCast(p) then
			local i = info[p]
			if i then i.cf = p.CFrame end
			casterShadows(p, L, staticParams, false, faces)
			budget()
		end
	end
	if not running then return end

	regRemoveChunk(ch)
	local tris = {}
	for key, e in faces do
		local polys = e.polys
		if Settings.MergeOverlaps then
			polys = mergePolys(polys, regOtherChunks(key, ch.key))
			budget()
		end
		regAdd(ch, e.pl, polys)
		faceTris(e, polys, tris)
	end

	local newMeshes = bake(tris, StaticFolder, budget)
	destroyMeshes(ch.meshes)
	ch.meshes = newMeshes
	ch.tris = #tris / 3
	ch.built = true
	ch.building = false
end

local function unloadChunk(ch)
	regRemoveChunk(ch)
	destroyMeshes(ch.meshes)
	ch.meshes = {}
	ch.tris = 0
	ch.built = false
	ch.dirty = true
end

--==================================================================
--// Live shadows: characters and moving parts (pooled wedges)
--==================================================================
local pool, poolUsed = {}, 0
local function getWedge()
	poolUsed += 1
	local w = pool[poolUsed]
	if not w then
		w = newWedge()
		pool[poolUsed] = w
	end
	if w.Parent ~= DynFolder then w.Parent = DynFolder end
	return w
end

local function clearPool(from)
	for k = from, #pool do
		if pool[k].Parent then pool[k].Parent = nil end
	end
end

local PACKAGE_LIMBS = {
	[Enum.BodyPart.Head] = "Head",
	[Enum.BodyPart.Torso] = "Torso",
	[Enum.BodyPart.LeftArm] = "Left Arm",
	[Enum.BodyPart.RightArm] = "Right Arm",
	[Enum.BodyPart.LeftLeg] = "Left Leg",
	[Enum.BodyPart.RightLeg] = "Right Leg",
}

-- body parts, accessories and held tools, plus R6 package meshes
local function getCharacterParts(m)
	local c = charParts[m]
	local now = os.clock()
	if c and now - c.t < 1 then return c.list end
	local packages = {}
	for _, cm in m:GetChildren() do
		if cm:IsA("CharacterMesh") and cm.MeshId > 0 then
			local limb = PACKAGE_LIMBS[cm.BodyPart]
			if limb then packages[limb] = cm.MeshId end
		end
	end
	local list = {}
	for _, d in m:GetDescendants() do
		if d:IsA("BasePart") and d.Name ~= "HumanoidRootPart" then
			local pkg = d.Parent == m and packages[d.Name] or nil
			if pkg and d:FindFirstChildOfClass("SpecialMesh") then pkg = nil end
			list[#list + 1] = { part = d, package = pkg }
		end
	end
	charParts[m] = { list = list, t = now }
	return list
end

-- one ray per part finds the surface under it; the part's real outline
-- is then projected onto that surface (cheap, so it can use many points)
local function characterShadows(m, L, faces)
	local dirU = -L
	dynParams.FilterDescendantsInstances = { Root, m }
	for _, entry in getCharacterParts(m) do
		local p = entry.part
		if p.Parent and canCast(p) then
			local r = castRay(p.Position, dirU, dynParams, true)
			if r then
				local pl, rect = receiverPlane(r.Instance, r.Normal, r.Position, 1)
				if pl then
					local pts = characterShape(p, entry.package, L)
					local poly = shadowPoly(pts, dirU, pl, rect)
					if poly then addPoly(faces, pl, poly) end
				end
			end
		end
	end
end

local function updateDynamic(L)
	local faces = {}
	local cp = camPos()
	local range = Settings.RenderDistance

	if Settings.CharacterShadows then
		for m in charModels do
			if not m.Parent then
				charModels[m] = nil
				charParts[m] = nil
				continue
			end
			local pivot = m:FindFirstChild("HumanoidRootPart") or m.PrimaryPart or m:FindFirstChildWhichIsA("BasePart")
			if pivot and (pivot.Position - cp).Magnitude < range then
				characterShadows(m, L, faces)
			end
		end
	end

	if Settings.MovingShadows then
		for _, p in movingList do
			if p.Parent and canCast(p) then
				local m = p:FindFirstAncestorOfClass("Model")
				dynParams.FilterDescendantsInstances = { Root, (m and m ~= workspace) and m or p }
				casterShadows(p, L, dynParams, true, faces)
			end
		end
	end

	local tris = {}
	for key, e in faces do
		local polys = e.polys
		if Settings.MergeOverlaps then
			-- merge with each other, and cut away where map shadows already are
			local x0, y0, x1, y1 = math.huge, math.huge, -math.huge, -math.huge
			for _, P in polys do
				x0, y0 = math.min(x0, P.x0), math.min(y0, P.y0)
				x1, y1 = math.max(x1, P.x1), math.max(y1, P.y1)
			end
			polys = mergePolys(polys, regNear(key, x0, y0, x1, y1))
		end
		faceTris(e, polys, tris)
	end

	poolUsed = 0
	for k = 1, #tris, 3 do
		local w1, w2 = getWedge(), getWedge()
		if not placeTri(tris[k], tris[k + 1], tris[k + 2], w1, w2) then
			poolUsed -= 2
		end
	end
	clearPool(poolUsed + 1)
	stats.dynTris = #tris / 3
end

local function refreshMovingList()
	local cp = camPos()
	local range = Settings.RenderDistance
	local cand = {}
	for p in dynamicSet do
		if p.Parent then
			local d = (p.Position - cp).Magnitude
			if d < range then cand[#cand + 1] = { p, d } end
		else
			unindexPart(p)
		end
	end
	table.sort(cand, function(a, b) return a[2] < b[2] end)
	local list = {}
	for k = 1, math.min(#cand, Settings.MaxMoving) do list[k] = cand[k][1] end
	movingList = list
end

--// Movement checker: map parts that start moving get live shadows,
--// live parts that stay still for 2 seconds get baked back into the map.
local checkList, checkIdx = {}, 1
local function rebuildCheckList()
	checkList, checkIdx = {}, 1
	for _, ch in chunks do
		if ch.built then
			for p in ch.parts do checkList[#checkList + 1] = p end
		end
	end
end

local function checkStatic(n)
	for _ = 1, n do
		local p = checkList[checkIdx]
		if not p then
			rebuildCheckList()
			return
		end
		checkIdx += 1
		local i = info[p]
		if i and not i.dyn then
			if not p.Parent then
				unindexPart(p)
			elseif moved(i.cf, p.CFrame) then
				toDynamic(p, i)
			end
		end
	end
end

local function checkDynamic()
	local now = os.clock()
	for p in dynamicSet do
		local i = info[p]
		if not i or not p.Parent then
			unindexPart(p)
		elseif moved(i.cf, p.CFrame) then
			i.cf = p.CFrame
			i.still = now
		elseif now - i.still > 2 then
			toStatic(p, i)
		end
	end
end

--// Apply / restore Roblox shadow hiding over everything known
local function applyHide()
	if Settings.Enabled and Settings.HideRobloxShadows then
		task.spawn(function()
			local budget = makeBudget()
			local n = 0
			for p in info do
				hideCast(p)
				n += 1
				if n % 500 == 0 then budget() end
			end
			for m in charModels do
				for _, p in getCharacterParts(m) do hideCast(p) end
			end
		end)
	else
		restoreAllCast()
	end
end

--// EditableMesh support test
do
	local ok = pcall(function()
		local em = AssetService:CreateEditableMesh()
		local a = em:AddVertex(Vector3.new(0, 0, 0))
		local b = em:AddVertex(Vector3.new(1, 0, 0))
		local c = em:AddVertex(Vector3.new(0, 0, 1))
		em:AddTriangle(a, b, c)
		local mp = AssetService:CreateMeshPartAsync(Content.fromObject(em))
		assert(mp)
		mp:Destroy()
		em:Destroy()
	end)
	useEditable = ok
end

--==================================================================
--// GUI
--==================================================================
local THEME = {
	bg = Color3.fromRGB(22, 22, 26),
	panel = Color3.fromRGB(32, 32, 38),
	bar = Color3.fromRGB(50, 50, 58),
	accent = Color3.fromRGB(225, 75, 50),
	on = Color3.fromRGB(55, 160, 85),
	off = Color3.fromRGB(70, 70, 80),
	danger = Color3.fromRGB(160, 55, 55),
	text = Color3.fromRGB(235, 235, 240),
	dim = Color3.fromRGB(155, 155, 168),
}

local gui = Instance.new("ScreenGui")
gui.Name = "StencilShadowsGui"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.DisplayOrder = 999
pcall(function()
	if gethui then
		gui.Parent = gethui()
	elseif syn and syn.protect_gui then
		syn.protect_gui(gui)
		gui.Parent = CoreGui
	else
		gui.Parent = CoreGui
	end
end)
if not gui.Parent then gui.Parent = LocalPlayer:WaitForChild("PlayerGui") end

local function connect(sig, fn)
	local c = sig:Connect(fn)
	connections[#connections + 1] = c
	return c
end

local function corner(obj, r)
	local c = Instance.new("UICorner")
	c.CornerRadius = UDim.new(0, r or 6)
	c.Parent = obj
end

local function label(parent, text, size, color)
	local l = Instance.new("TextLabel")
	l.BackgroundTransparency = 1
	l.Font = Enum.Font.GothamMedium
	l.TextSize = size or 13
	l.TextColor3 = color or THEME.text
	l.TextXAlignment = Enum.TextXAlignment.Left
	l.Text = text
	l.Parent = parent
	return l
end

local WIDTH, HEIGHT = 290, 420
do -- fit phone screens (landscape phones are only ~360px tall)
	local cam = workspace.CurrentCamera
	local vh = cam and cam.ViewportSize.Y or 600
	HEIGHT = math.clamp(vh - 60, 200, 420)
	if UserInputService.TouchEnabled then WIDTH = 260 end
end

local Main = Instance.new("Frame")
Main.Name = "Main"
Main.Size = UDim2.fromOffset(WIDTH, HEIGHT)
Main.Position = UDim2.new(0, 20, 0.5, -HEIGHT / 2)
Main.BackgroundColor3 = THEME.bg
Main.BorderSizePixel = 0
Main.Active = true
Main.ClipsDescendants = true
Main.Parent = gui
corner(Main, 10)
local stroke = Instance.new("UIStroke")
stroke.Color = THEME.accent
stroke.Thickness = 1.5
stroke.Transparency = 0.35
stroke.Parent = Main

local Title = Instance.new("TextButton")
Title.Size = UDim2.new(1, 0, 0, 34)
Title.BackgroundColor3 = THEME.panel
Title.BorderSizePixel = 0
Title.AutoButtonColor = false
Title.Text = ""
Title.Parent = Main
local titleText = label(Title, "Stencil Shadows", 15)
titleText.Font = Enum.Font.GothamBold
titleText.Position = UDim2.fromOffset(12, 0)
titleText.Size = UDim2.new(1, -90, 1, 0)

local function titleButton(text, x, color)
	local b = Instance.new("TextButton")
	b.Size = UDim2.fromOffset(28, 24)
	b.Position = UDim2.new(1, x, 0, 5)
	b.BackgroundColor3 = color
	b.Text = text
	b.TextColor3 = THEME.text
	b.Font = Enum.Font.GothamBold
	b.TextSize = 14
	b.Parent = Title
	corner(b, 6)
	return b
end
local MinBtn = titleButton("-", -66, THEME.bar)
local CloseBtn = titleButton("X", -34, THEME.danger)

local Body = Instance.new("ScrollingFrame")
Body.Position = UDim2.fromOffset(0, 38)
Body.Size = UDim2.new(1, 0, 1, -38)
Body.BackgroundTransparency = 1
Body.BorderSizePixel = 0
Body.ScrollBarThickness = 4
Body.ScrollBarImageColor3 = THEME.accent
Body.AutomaticCanvasSize = Enum.AutomaticSize.Y
Body.CanvasSize = UDim2.new()
Body.Parent = Main
local pad = Instance.new("UIPadding")
pad.PaddingLeft = UDim.new(0, 12)
pad.PaddingRight = UDim.new(0, 14)
pad.PaddingTop = UDim.new(0, 4)
pad.PaddingBottom = UDim.new(0, 12)
pad.Parent = Body
local layout = Instance.new("UIListLayout")
layout.Padding = UDim.new(0, 6)
layout.SortOrder = Enum.SortOrder.LayoutOrder
layout.Parent = Body

local order = 0
local function nextOrder()
	order += 1
	return order
end

local function isPress(input)
	return input.UserInputType == Enum.UserInputType.MouseButton1
		or input.UserInputType == Enum.UserInputType.Touch
end
local function isMove(input)
	return input.UserInputType == Enum.UserInputType.MouseMovement
		or input.UserInputType == Enum.UserInputType.Touch
end

-- window dragging
do
	local dragging, startPos, startInput
	connect(Title.InputBegan, function(input)
		if isPress(input) then
			dragging = true
			startPos = Main.Position
			startInput = input.Position
		end
	end)
	connect(UserInputService.InputChanged, function(input)
		if dragging and isMove(input) then
			local d = input.Position - startInput
			Main.Position = UDim2.new(startPos.X.Scale, startPos.X.Offset + d.X, startPos.Y.Scale, startPos.Y.Offset + d.Y)
		end
	end)
	connect(UserInputService.InputEnded, function(input)
		if isPress(input) then dragging = false end
	end)
end

local function makeButton(text, color, callback)
	local b = Instance.new("TextButton")
	b.Size = UDim2.new(1, 0, 0, 30)
	b.BackgroundColor3 = color
	b.Text = text
	b.TextColor3 = THEME.text
	b.Font = Enum.Font.GothamBold
	b.TextSize = 13
	b.AutoButtonColor = true
	b.LayoutOrder = nextOrder()
	b.Parent = Body
	corner(b, 6)
	connect(b.MouseButton1Click, function() callback(b) end)
	return b
end

-- toggle row: label on the left, switch on the right
local function makeToggle(text, key, onChange)
	local row = Instance.new("TextButton")
	row.Size = UDim2.new(1, 0, 0, 28)
	row.BackgroundColor3 = THEME.panel
	row.AutoButtonColor = false
	row.Text = ""
	row.LayoutOrder = nextOrder()
	row.Parent = Body
	corner(row, 6)
	local l = label(row, text, 13)
	l.Position = UDim2.fromOffset(10, 0)
	l.Size = UDim2.new(1, -60, 1, 0)

	local track = Instance.new("Frame")
	track.Size = UDim2.fromOffset(36, 18)
	track.Position = UDim2.new(1, -44, 0.5, -9)
	track.BorderSizePixel = 0
	track.Parent = row
	corner(track, 9)
	local dot = Instance.new("Frame")
	dot.Size = UDim2.fromOffset(14, 14)
	dot.BackgroundColor3 = THEME.text
	dot.BorderSizePixel = 0
	dot.Parent = track
	corner(dot, 7)

	local function refresh()
		local on = Settings[key]
		track.BackgroundColor3 = on and THEME.on or THEME.off
		dot.Position = on and UDim2.fromOffset(20, 2) or UDim2.fromOffset(2, 2)
	end
	connect(row.MouseButton1Click, function()
		Settings[key] = not Settings[key]
		refresh()
		if onChange then onChange(Settings[key]) end
	end)
	refresh()
	return row, refresh
end

local function makeSlider(text, key, min, max, step, onChange)
	local row = Instance.new("Frame")
	row.Size = UDim2.new(1, 0, 0, 40)
	row.BackgroundTransparency = 1
	row.LayoutOrder = nextOrder()
	row.Parent = Body

	local l = label(row, text, 12, THEME.dim)
	l.Size = UDim2.new(1, -50, 0, 16)
	local val = label(row, "", 12, THEME.text)
	val.Size = UDim2.new(0, 50, 0, 16)
	val.Position = UDim2.new(1, -50, 0, 0)
	val.TextXAlignment = Enum.TextXAlignment.Right

	local hit = Instance.new("TextButton")
	hit.Size = UDim2.new(1, 0, 0, 20)
	hit.Position = UDim2.fromOffset(0, 18)
	hit.BackgroundTransparency = 1
	hit.Text = ""
	hit.AutoButtonColor = false
	hit.Parent = row

	local bar = Instance.new("Frame")
	bar.Size = UDim2.new(1, 0, 0, 6)
	bar.Position = UDim2.new(0, 0, 0.5, -3)
	bar.BackgroundColor3 = THEME.bar
	bar.BorderSizePixel = 0
	bar.Parent = hit
	corner(bar, 3)

	local fill = Instance.new("Frame")
	fill.BackgroundColor3 = THEME.accent
	fill.BorderSizePixel = 0
	fill.Parent = bar
	corner(fill, 3)

	local knob = Instance.new("Frame")
	knob.Size = UDim2.fromOffset(14, 14)
	knob.AnchorPoint = Vector2.new(0.5, 0.5)
	knob.BackgroundColor3 = THEME.text
	knob.Parent = bar
	corner(knob, 7)

	local fmt = step < 1 and "%.2f" or "%d"
	local function refresh()
		local v = Settings[key]
		local rel = (v - min) / (max - min)
		fill.Size = UDim2.new(rel, 0, 1, 0)
		knob.Position = UDim2.new(rel, 0, 0.5, 0)
		val.Text = string.format(fmt, v)
	end

	local function setFromX(x)
		local rel = math.clamp((x - bar.AbsolutePosition.X) / bar.AbsoluteSize.X, 0, 1)
		local v = min + (max - min) * rel
		v = math.clamp(math.floor(v / step + 0.5) * step, min, max)
		if v ~= Settings[key] then
			Settings[key] = v
			refresh()
			if onChange then onChange(v) end
		end
	end

	local dragging = false
	connect(hit.InputBegan, function(input)
		if isPress(input) then
			dragging = true
			setFromX(input.Position.X)
		end
	end)
	connect(UserInputService.InputChanged, function(input)
		if dragging and isMove(input) then setFromX(input.Position.X) end
	end)
	connect(UserInputService.InputEnded, function(input)
		if isPress(input) then dragging = false end
	end)
	refresh()
end

local function header(text)
	local l = label(Body, text, 11, THEME.accent)
	l.Font = Enum.Font.GothamBold
	l.Size = UDim2.new(1, 0, 0, 18)
	l.TextYAlignment = Enum.TextYAlignment.Bottom
	l.LayoutOrder = nextOrder()
end

-- main switch (replaces the old "9" key)
local function setEnabled(on)
	Settings.Enabled = on
	Root.Parent = (on and currentLight) and workspace or nil
	applyHide()
end
makeToggle("Shadows enabled", "Enabled", setEnabled)

local Status = label(Body, "Loading...", 11, THEME.dim)
Status.Size = UDim2.new(1, 0, 0, 58)
Status.TextWrapped = true
Status.TextYAlignment = Enum.TextYAlignment.Top
Status.LayoutOrder = nextOrder()

header("LOOK")
makeSlider("Darkness", "Darkness", 0.1, 0.95, 0.05, applyVisuals)
makeToggle("Merge overlaps (stencil)", "MergeOverlaps", markAllDirty)
makeToggle("Hide Roblox shadows", "HideRobloxShadows", applyHide)
makeToggle("Moon shadows at night", "MoonShadows")

header("WHAT CASTS SHADOWS")
makeToggle("Players / NPCs", "CharacterShadows")
makeToggle("Loose / moving parts", "MovingShadows")
makeToggle("Transparent parts", "TransparentShadows", markAllDirty)

header("PERFORMANCE")
makeSlider("Render distance", "RenderDistance", 100, 800, 25)
makeSlider("Quality", "Quality", 1, 3, 1, markAllDirty)
makeSlider("Live updates / sec", "MovingRate", 5, 30, 1)
makeSlider("Max moving parts", "MaxMoving", 0, 100, 5)
makeSlider("Frame budget (ms)", "FrameBudget", 1, 6, 1)
makeSlider("Re-bake after sun moves (deg)", "SunThreshold", 0.5, 10, 0.5)

header("ACTIONS")
makeButton("Rebuild all shadows", THEME.bar, function()
	staticReg = {}
	for _, ch in chunks do unloadChunk(ch) end
end)

local minimized = false
connect(MinBtn.MouseButton1Click, function()
	minimized = not minimized
	Body.Visible = not minimized
	Main.Size = minimized and UDim2.fromOffset(WIDTH, 34) or UDim2.fromOffset(WIDTH, HEIGHT)
	MinBtn.Text = minimized and "+" or "-"
end)

--==================================================================
--// Unload
--==================================================================
local function Unload()
	if not running then return end
	running = false
	for _, c in connections do pcall(function() c:Disconnect() end) end
	for _, ch in chunks do destroyMeshes(ch.meshes) end
	restoreAllCast()
	pcall(function() Root:Destroy() end)
	pcall(function() gui:Destroy() end)
	G.__StencilShadows = nil
end
G.__StencilShadows = { Unload = Unload, Settings = Settings }
connect(CloseBtn.MouseButton1Click, Unload)
makeButton("Unload script", THEME.danger, Unload)

--==================================================================
--// Startup
--==================================================================
connect(workspace.DescendantAdded, function(d)
	if d:IsA("BasePart") then indexPart(d) end
end)
connect(workspace.DescendantRemoving, function(d)
	if d:IsA("BasePart") then unindexPart(d) end
end)

-- index the map in budgeted batches
task.spawn(function()
	local budget = makeBudget()
	local all = workspace:GetDescendants()
	for k, d in all do
		if not running then return end
		if d:IsA("BasePart") then indexPart(d) end
		if k % 200 == 0 then budget() end
	end
	indexDone = true
end)

-- light tracking
task.spawn(function()
	while running do
		local L, name = getLight()
		currentLight, lightName = L, name
		if Settings.Enabled then
			Root.Parent = L and workspace or nil
		end
		if L then
			if not bakedLight then
				bakedLight = L
			else
				local ang = math.deg(math.acos(math.clamp(bakedLight:Dot(L), -1, 1)))
				if ang > Settings.SunThreshold then
					bakedLight = L
					markAllDirty()
				end
			end
		end
		task.wait(0.5)
	end
end)

-- chunk baker: nearest dirty chunk first, unload far chunks
task.spawn(function()
	while running do
		local did = false
		if indexDone and Settings.Enabled and currentLight and bakedLight then
			local cp = camPos()
			local range = Settings.RenderDistance
			local best, bestD
			for _, ch in chunks do
				local d = chunkDistance(ch, cp)
				if d > range + CHUNK_SIZE then
					if ch.built then unloadChunk(ch) end
				elseif ch.count <= 0 then
					if ch.built then unloadChunk(ch) end
				elseif d <= range and ch.dirty and not ch.building then
					if not bestD or d < bestD then best, bestD = ch, d end
				end
			end
			if best then
				local ok, err = pcall(buildChunk, best, bakedLight)
				if not ok then
					best.building = false
					warn("[StencilShadows] chunk build failed: " .. tostring(err))
				end
				did = true
			end
		end
		if did then RunService.Heartbeat:Wait() else task.wait(0.25) end
	end
end)

-- live shadows, movement checker, status
local lastDyn, lastList, lastStatus, lastWarn = 0, 0, 0, 0
local function step()
	local now = os.clock()
	if Settings.Enabled and currentLight then
		if now - lastList > 0.5 then
			lastList = now
			checkDynamic()
			refreshMovingList()
		end
		checkStatic(400)
		if now - lastDyn >= 1 / Settings.MovingRate then
			lastDyn = now
			updateDynamic(currentLight)
		end
	elseif #pool > 0 and pool[1].Parent then
		poolUsed = 0
		clearPool(1)
	end

	if now - lastStatus > 0.5 then
		lastStatus = now
		local built, total, tris = 0, 0, 0
		for _, ch in chunks do
			if ch.count > 0 then
				total += 1
				if ch.built then
					built += 1
					tris += ch.tris
				end
			end
		end
		Status.Text = string.format(
			"%sLight: %s  |  %s\nMap chunks: %d / %d  (%d tris)\nLive: %d chars, %d parts, %d tris",
			indexDone and "" or "Scanning map...\n",
			lightName,
			useEditable and "EditableMesh" or "Part triangles",
			built, total, tris,
			(function() local n = 0 for _ in charModels do n += 1 end return n end)(),
			#movingList, stats.dynTris
		)
	end
end

connect(RunService.Heartbeat, function()
	if not running then return end
	local ok, err = pcall(step)
	if not ok and os.clock() - lastWarn > 5 then
		lastWarn = os.clock()
		warn("[StencilShadows] " .. tostring(err))
	end
end)

print("[StencilShadows] v3 loaded (" .. (useEditable and "EditableMesh" or "part triangles") .. ")")
