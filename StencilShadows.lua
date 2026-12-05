--[[
	Real-Time Stencil Shadows (GUI edition)
	------------------------------------------------------------
	A client-side recreation of the old Roblox stencil-shadow look:
	hard, flat, uniformly dark shadows cast by the sun (or moon) onto
	the map, players and loose parts.

	How it works
	  * Every part is sampled (corners / edges / curve rings).
	  * Each sample point is raycast away from the light to find where
	    its shadow lands.
	  * Hits are grouped per receiving surface, projected onto that
	    surface's plane, wrapped in a convex hull, clipped to the
	    receiving face and triangulated.
	  * Static parts are grouped in map chunks and baked into
	    EditableMeshes (falls back to wedge triangles when
	    EditableMesh is not available).
	  * Moving parts and characters use a pool of wedge triangles that
	    is refreshed many times per second.
	  * One Highlight over the whole shadow model merges overlapping
	    shadows into one even darkness, like a stencil buffer did.
	    A Humanoid inside the model keeps the Highlight drawing on the
	    near-invisible shadow parts.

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
	Darkness = 0.55,          -- 0..1, how dark shadows are
	RenderDistance = 450,     -- studs around the camera
	Quality = 2,              -- 1..4, sample density
	MovingRate = 20,          -- moving / character shadow updates per second
	SunThreshold = 1.5,       -- degrees the light must move before re-baking
	FrameBudget = 4,          -- ms of work per frame for baking
	MaxMoving = 60,           -- max loose/moving parts with live shadows
	HighlightMode = true,     -- stencil-style merge (no double-dark overlaps)
	MoonShadows = true,
	CharacterShadows = true,
	MovingShadows = true,
	TransparentShadows = false,
	HideRobloxShadows = true,
}

--// Constants
local CHUNK_SIZE = 96
local SURFACE_OFFSET = 0.04
local WEDGE_THICKNESS = 0.02
local MAX_RAY = 512
local MAX_TRIS_PER_MESH = 8000
local HL_PART_TRANSPARENCY = 0.98

--// State
local running = true
local connections = {}
local originalGlobalShadows = Lighting.GlobalShadows

local info = {}          -- part -> {cf, chunk, dyn, still}
local chunks = {}        -- key -> chunk
local dynamicSet = {}    -- part -> true (loose / moving parts)
local charModels = {}    -- model -> true (players and NPCs)
local movingList = {}
local currentLight, lightName = nil, "None"
local bakedLight = nil
local useEditable = false
local stats = { tris = 0, dynTris = 0 }
local indexDone = false

--// Shadow container
local Root = Instance.new("Model")
Root.Name = "StencilShadows"
local FakeHumanoid = Instance.new("Humanoid")
FakeHumanoid.DisplayDistanceType = Enum.HumanoidDisplayDistanceType.None
FakeHumanoid.HealthDisplayType = Enum.HumanoidHealthDisplayType.AlwaysOff
FakeHumanoid.Parent = Root
local StaticFolder = Instance.new("Folder")
StaticFolder.Name = "Static"
StaticFolder.Parent = Root
local DynFolder = Instance.new("Folder")
DynFolder.Name = "Moving"
DynFolder.Parent = Root
local HL = Instance.new("Highlight")
HL.Name = "StencilMerge"
HL.Adornee = Root
HL.FillColor = Color3.new(0, 0, 0)
HL.OutlineTransparency = 1
HL.DepthMode = Enum.HighlightDepthMode.Occluded
HL.Parent = Root
Root.Parent = workspace

local function shadowTransparency()
	return Settings.HighlightMode and HL_PART_TRANSPARENCY or (1 - Settings.Darkness)
end

local function styleShadowPart(p)
	p.Anchored = true
	p.CanCollide = false
	p.CanTouch = false
	p.CanQuery = false
	p.CastShadow = false
	p.Massless = true
	p.Material = Enum.Material.SmoothPlastic
	p.Color = Color3.new(0, 0, 0)
	p.Transparency = shadowTransparency()
end

local function applyVisuals()
	HL.Enabled = Settings.HighlightMode
	HL.FillTransparency = 1 - Settings.Darkness
	local t = shadowTransparency()
	for _, d in Root:GetDescendants() do
		if d:IsA("BasePart") then d.Transparency = t end
	end
end

local function applyLighting()
	if Settings.Enabled and Settings.HideRobloxShadows then
		Lighting.GlobalShadows = false
	else
		Lighting.GlobalShadows = originalGlobalShadows
	end
end

--// Budget helpers
local function makeBudget()
	local start = os.clock()
	return function()
		if os.clock() - start > Settings.FrameBudget / 1000 then
			RunService.Heartbeat:Wait()
			start = os.clock()
		end
	end
end

--// Geometry helpers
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
		while #lower >= 2 and cross(lower[#lower - 1], lower[#lower], p) <= 1e-7 do
			lower[#lower] = nil
		end
		lower[#lower + 1] = p
	end
	for i = #pts, 1, -1 do
		local p = pts[i]
		while #upper >= 2 and cross(upper[#upper - 1], upper[#upper], p) <= 1e-7 do
			upper[#upper] = nil
		end
		upper[#upper + 1] = p
	end
	lower[#lower] = nil
	upper[#upper] = nil
	for i = 1, #upper do lower[#lower + 1] = upper[i] end
	return lower
end

-- keep the side where (p - c):Dot(e) <= h
local function clipPoly(poly, c, e, h)
	local out = {}
	local n = #poly
	for i = 1, n do
		local A, B = poly[i], poly[i % n + 1]
		local da = (A - c):Dot(e) - h
		local db = (B - c):Dot(e) - h
		if da <= 0 then out[#out + 1] = A end
		if (da <= 0) ~= (db <= 0) then
			out[#out + 1] = A + (B - A) * (da / (da - db))
		end
	end
	return out
end

-- If the receiver is a block and the hit is on one of its faces,
-- return that face so the shadow can be clipped to it.
local AXES = { Vector3.xAxis, Vector3.yAxis, Vector3.zAxis }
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
	local face = {
		key = best * sign,
		n = n,
		c = cf.Position + n * halves[best],
		clips = {},
	}
	for i = 1, 3 do
		if i ~= best then
			face.clips[#face.clips + 1] = { cf:VectorToWorldSpace(AXES[i]), halves[i] }
		end
	end
	return face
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
				ok = false
			elseif not allowDynamic then
				local i = info[inst]
				if not i or i.dyn then ok = false end
			end
		end
		if ok then return r end
		local travelled = (r.Position - origin).Magnitude + 0.02
		remaining -= travelled
		if remaining <= 0 then return nil end
		origin = r.Position + dirU * 0.02
	end
	return nil
end

--// Shadow triangles for one caster, appended to `out` (flat list of Vector3s)
local function casterTris(part, L, params, allowDynamic, out)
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
			local byInst = index[inst]
			if not byInst then
				byInst = {}
				index[inst] = byInst
			end
			local face, key
			if inst == Terrain then
				key = 0
			else
				face = blockFace(inst, r.Normal)
				key = face and face.key or normalKey(r.Normal)
			end
			local g = byInst[key]
			if not g then
				g = { inst = inst, face = face, sumP = Vector3.zero, sumN = Vector3.zero, c = 0 }
				byInst[key] = g
				groups[#groups + 1] = g
			end
			g.sumP += r.Position
			g.sumN += r.Normal
			g.c += 1
		end
	end

	for _, g in groups do
		local n, p0
		if g.face then
			n, p0 = g.face.n, g.face.c
		else
			if g.inst ~= Terrain and g.c < 2 and g.inst.Size.Magnitude < 30 then
				continue -- a single hit on a small curved receiver; skip to avoid floating shadows
			end
			n = g.sumN.Magnitude > 1e-4 and g.sumN.Unit or Vector3.yAxis
			p0 = g.sumP / g.c
		end
		local denom = dirU:Dot(n)
		if denom < -0.05 then
			local u, v = perpBasis(n)
			local proj = {}
			for _, o in origins do
				local t = (p0 - o):Dot(n) / denom
				if t > -0.05 and t < MAX_RAY then
					local q = o + dirU * t
					proj[#proj + 1] = { q:Dot(u), q:Dot(v), q }
				end
			end
			if #proj >= 3 then
				local h = hull2D(proj)
				if #h >= 3 then
					local poly = table.create(#h)
					for i, hp in h do poly[i] = hp[3] end
					if g.face then
						for _, cl in g.face.clips do
							poly = clipPoly(poly, g.face.c, cl[1], cl[2])
							if #poly < 3 then break end
							poly = clipPoly(poly, g.face.c, -cl[1], cl[2])
							if #poly < 3 then break end
						end
					end
					if #poly >= 3 then
						local off = n * SURFACE_OFFSET
						local a = poly[1] + off
						for k = 2, #poly - 1 do
							out[#out + 1] = a
							out[#out + 1] = poly[k] + off
							out[#out + 1] = poly[k + 1] + off
						end
					end
				end
			end
		end
	end
end

--// Wedge triangles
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

--// EditableMesh baking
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
		if not ok or not em then
			-- out of EditableMesh memory: use wedges for this batch
			for _, w in bakeWedges(table.move(tris, i, j, 1, {}), parent, budget) do list[#list + 1] = w end
		else
			for k = i, j, 3 do
				local a = em:AddVertex(tris[k] - center)
				local b = em:AddVertex(tris[k + 1] - center)
				local c = em:AddVertex(tris[k + 2] - center)
				em:AddTriangle(a, b, c)
				em:AddTriangle(a, c, b) -- double sided
				if budget and (k % 600 == 1) then budget() end
			end
			-- two tiny anchor triangles so the bounds never collapse to zero thickness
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
			else
				pcall(function() em:Destroy() end)
				for _, w in bakeWedges(table.move(tris, i, j, 1, {}), parent, budget) do list[#list + 1] = w end
			end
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

--// Part classification
local function getCharModel(p)
	local m = p.Parent
	while m and m ~= workspace and m ~= game do
		if m:IsA("Model") and m:FindFirstChildOfClass("Humanoid") then return m end
		m = m.Parent
	end
	return nil
end

local function canCast(p)
	if not p.CastShadow then return false end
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
	if info[p] or not p:IsA("BasePart") or p == Terrain then return end
	if p:IsDescendantOf(Root) then return end
	local cm = getCharModel(p)
	if cm then
		charModels[cm] = true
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
	for _, ch in chunks do ch.dirty = true end
end

local function camPos()
	local cam = workspace.CurrentCamera
	return cam and cam.CFrame.Position or Vector3.zero
end

local function chunkDistance(ch, cp)
	local dx, dz = ch.center.X - cp.X, ch.center.Z - cp.Z
	return math.max(0, math.sqrt(dx * dx + dz * dz) - CHUNK_SIZE * 0.71)
end

--// Static chunk baker
local function buildChunk(ch, L)
	ch.dirty = false
	ch.building = true
	refreshStaticFilter()
	local budget = makeBudget()
	local list = {}
	for p in ch.parts do list[#list + 1] = p end
	local tris = {}
	for _, p in list do
		if not running then return end
		if p.Parent and ch.parts[p] and canCast(p) then
			local i = info[p]
			if i then i.cf = p.CFrame end
			casterTris(p, L, staticParams, false, tris)
			budget()
		end
	end
	if not running then return end
	local newMeshes = bake(tris, StaticFolder, budget)
	destroyMeshes(ch.meshes)
	ch.meshes = newMeshes
	ch.tris = #tris / 3
	ch.built = true
	ch.building = false
end

local function unloadChunk(ch)
	destroyMeshes(ch.meshes)
	ch.meshes = {}
	ch.tris = 0
	ch.built = false
	ch.dirty = true
end

--// Moving / character shadows (pooled wedges)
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

local function updateDynamic(L)
	poolUsed = 0
	local tris = {}
	local cp = camPos()
	local range = Settings.RenderDistance

	if Settings.CharacterShadows then
		for m in charModels do
			if not m.Parent then
				charModels[m] = nil
				continue
			end
			local pivot = m.PrimaryPart or m:FindFirstChild("HumanoidRootPart") or m:FindFirstChildWhichIsA("BasePart")
			if pivot and (pivot.Position - cp).Magnitude < range then
				dynParams.FilterDescendantsInstances = { Root, m }
				for _, p in m:GetChildren() do
					if p:IsA("BasePart") and p.Name ~= "HumanoidRootPart"
						and p.LocalTransparencyModifier < 0.9 and canCast(p) then
						casterTris(p, L, dynParams, true, tris)
					end
				end
			end
		end
	end

	if Settings.MovingShadows then
		for _, p in movingList do
			if p.Parent and canCast(p) then
				dynParams.FilterDescendantsInstances = { Root, p }
				casterTris(p, L, dynParams, true, tris)
			end
		end
	end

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

--// Movement checker: static parts that start moving become live,
--// live parts that stop for 2 seconds get baked back into the map.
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
	bg = Color3.fromRGB(24, 24, 28),
	panel = Color3.fromRGB(34, 34, 40),
	bar = Color3.fromRGB(52, 52, 60),
	accent = Color3.fromRGB(230, 70, 50),
	on = Color3.fromRGB(60, 170, 90),
	off = Color3.fromRGB(150, 55, 55),
	text = Color3.fromRGB(235, 235, 240),
	dim = Color3.fromRGB(160, 160, 170),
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

local Main = Instance.new("Frame")
Main.Name = "Main"
Main.Size = UDim2.fromOffset(280, 400)
Main.Position = UDim2.new(0, 20, 0.5, -200)
Main.BackgroundColor3 = THEME.bg
Main.BorderSizePixel = 0
Main.Active = true
Main.Parent = gui
corner(Main, 8)
local stroke = Instance.new("UIStroke")
stroke.Color = THEME.accent
stroke.Thickness = 1
stroke.Transparency = 0.4
stroke.Parent = Main

local Title = Instance.new("TextButton")
Title.Size = UDim2.new(1, 0, 0, 30)
Title.BackgroundColor3 = THEME.panel
Title.BorderSizePixel = 0
Title.AutoButtonColor = false
Title.Text = ""
Title.Parent = Main
corner(Title, 8)
local titleText = label(Title, "  Stencil Shadows", 14)
titleText.Font = Enum.Font.GothamBold
titleText.Size = UDim2.new(1, -70, 1, 0)

local function titleButton(text, x, color)
	local b = Instance.new("TextButton")
	b.Size = UDim2.fromOffset(26, 22)
	b.Position = UDim2.new(1, x, 0, 4)
	b.BackgroundColor3 = color
	b.Text = text
	b.TextColor3 = THEME.text
	b.Font = Enum.Font.GothamBold
	b.TextSize = 14
	b.Parent = Title
	corner(b, 5)
	return b
end
local MinBtn = titleButton("-", -60, THEME.bar)
local CloseBtn = titleButton("X", -30, THEME.off)

local Body = Instance.new("ScrollingFrame")
Body.Position = UDim2.fromOffset(0, 34)
Body.Size = UDim2.new(1, 0, 1, -34)
Body.BackgroundTransparency = 1
Body.BorderSizePixel = 0
Body.ScrollBarThickness = 4
Body.ScrollBarImageColor3 = THEME.accent
Body.AutomaticCanvasSize = Enum.AutomaticSize.Y
Body.CanvasSize = UDim2.new()
Body.Parent = Main
local pad = Instance.new("UIPadding")
pad.PaddingLeft = UDim.new(0, 10)
pad.PaddingRight = UDim.new(0, 12)
pad.PaddingTop = UDim.new(0, 4)
pad.PaddingBottom = UDim.new(0, 10)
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

local function connect(sig, fn)
	local c = sig:Connect(fn)
	connections[#connections + 1] = c
	return c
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
	b.LayoutOrder = nextOrder()
	b.Parent = Body
	corner(b, 6)
	connect(b.MouseButton1Click, function() callback(b) end)
	return b
end

local function makeToggle(text, key, onChange)
	local b
	local function refresh()
		b.Text = text .. ": " .. (Settings[key] and "ON" or "OFF")
		b.BackgroundColor3 = Settings[key] and THEME.on or THEME.off
	end
	b = makeButton(text, THEME.bar, function()
		Settings[key] = not Settings[key]
		refresh()
		if onChange then onChange(Settings[key]) end
	end)
	b.Size = UDim2.new(1, 0, 0, 26)
	b.Font = Enum.Font.GothamMedium
	refresh()
	return b, refresh
end

local function makeSlider(text, key, min, max, step, onChange)
	local row = Instance.new("Frame")
	row.Size = UDim2.new(1, 0, 0, 38)
	row.BackgroundTransparency = 1
	row.LayoutOrder = nextOrder()
	row.Parent = Body

	local l = label(row, "", 12, THEME.dim)
	l.Size = UDim2.new(1, 0, 0, 16)

	local hit = Instance.new("TextButton")
	hit.Size = UDim2.new(1, 0, 0, 18)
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
	knob.Size = UDim2.fromOffset(12, 12)
	knob.AnchorPoint = Vector2.new(0.5, 0.5)
	knob.BackgroundColor3 = THEME.text
	knob.Parent = bar
	corner(knob, 6)

	local fmt = step < 1 and "%.2f" or "%d"
	local function refresh()
		local v = Settings[key]
		local rel = (v - min) / (max - min)
		fill.Size = UDim2.new(rel, 0, 1, 0)
		knob.Position = UDim2.new(rel, 0, 0.5, 0)
		l.Text = text .. ":  " .. string.format(fmt, v)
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
	local l = label(Body, text, 12, THEME.accent)
	l.Font = Enum.Font.GothamBold
	l.Size = UDim2.new(1, 0, 0, 16)
	l.LayoutOrder = nextOrder()
end

-- Main toggle (replaces the old "9" key)
local function setEnabled(on)
	Settings.Enabled = on
	Root.Parent = (on and currentLight) and workspace or nil
	applyLighting()
end

local _, refreshMain = makeToggle("Shadows", "Enabled", setEnabled)

local Status = label(Body, "Loading...", 11, THEME.dim)
Status.Size = UDim2.new(1, 0, 0, 58)
Status.TextWrapped = true
Status.TextYAlignment = Enum.TextYAlignment.Top
Status.LayoutOrder = nextOrder()

header("LOOK")
makeSlider("Darkness", "Darkness", 0.1, 0.95, 0.05, applyVisuals)
makeToggle("Stencil merge (no overlap)", "HighlightMode", applyVisuals)
makeToggle("Hide Roblox shadows", "HideRobloxShadows", applyLighting)
makeToggle("Moon shadows at night", "MoonShadows")

header("WHAT CASTS SHADOWS")
makeToggle("Characters", "CharacterShadows")
makeToggle("Loose / moving parts", "MovingShadows")
makeToggle("Transparent parts", "TransparentShadows", markAllDirty)

header("PERFORMANCE")
makeSlider("Render distance", "RenderDistance", 100, 1500, 25)
makeSlider("Quality", "Quality", 1, 4, 1, markAllDirty)
makeSlider("Moving updates / sec", "MovingRate", 5, 60, 1)
makeSlider("Max moving parts", "MaxMoving", 0, 300, 10)
makeSlider("Frame budget (ms)", "FrameBudget", 1, 12, 1)
makeSlider("Re-bake after sun moves (deg)", "SunThreshold", 0.5, 10, 0.5)

header("ACTIONS")
makeButton("Rebuild all shadows", THEME.bar, function()
	for _, ch in chunks do unloadChunk(ch) end
end)

-- minimise
local minimized = false
connect(MinBtn.MouseButton1Click, function()
	minimized = not minimized
	Body.Visible = not minimized
	Main.Size = minimized and UDim2.fromOffset(280, 30) or UDim2.fromOffset(280, 400)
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
	Lighting.GlobalShadows = originalGlobalShadows
	pcall(function() Root:Destroy() end)
	pcall(function() gui:Destroy() end)
	G.__StencilShadows = nil
end
G.__StencilShadows = { Unload = Unload, Settings = Settings }
connect(CloseBtn.MouseButton1Click, Unload)
makeButton("Unload script", THEME.off, Unload)

--==================================================================
--// Startup
--==================================================================
applyVisuals()
applyLighting()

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
				elseif d <= range and ch.dirty and not ch.building and ch.count > 0 then
					if not bestD or d < bestD then best, bestD = ch, d end
				elseif ch.count <= 0 and ch.built then
					unloadChunk(ch)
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
		if not did then task.wait(0.25) else RunService.Heartbeat:Wait() end
	end
end)

-- moving shadows, movement checker, status
local lastDyn, lastList, lastCheck, lastStatus = 0, 0, 0, 0
connect(RunService.Heartbeat, function()
	if not running then return end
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
			local ok, err = pcall(updateDynamic, currentLight)
			if not ok then warn("[StencilShadows] " .. tostring(err)) end
		end
	elseif poolUsed > 0 or (pool[1] and pool[1].Parent) then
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
			(indexDone and "" or "Indexing map...\n") .. "Light: %s   Mode: %s\nChunks: %d / %d   Map tris: %d\nLive: %d parts, %d tris",
			lightName,
			useEditable and "EditableMesh" or "Wedge parts",
			built, total, tris, #movingList, stats.dynTris
		)
	end
end)

print("[StencilShadows] loaded (" .. (useEditable and "EditableMesh" or "wedge fallback") .. ")")
