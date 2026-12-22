module
import all RamseyC9.DegreePeeling
import all RamseyC9.LongCycleSaturation

namespace RamseyC9

def Graph.SimplePath.vertexList {G : Graph n} {a b : Fin n} (path : G.SimplePath d a b) :
    List (Fin n) :=
  (List.finRange (d + 1)).map path.vertex

theorem Graph.SimplePath.vertexList_nodup {G : Graph n} {a b : Fin n}
    (path : G.SimplePath d a b) : path.vertexList.Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp fun hn h => hn (path.injective h))

private theorem Graph.SimplePath.order_le {G : Graph n} {a b : Fin n} (path : G.SimplePath d a b) :
    d + 1 ≤ n := by
  have sub : path.vertexList ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  simpa [Graph.SimplePath.vertexList] using path.vertexList_nodup.length_le_of_subset sub

theorem Graph.SimplePath.mem_vertexList {G : Graph n} {a b : Fin n}
    (path : G.SimplePath d a b) (x : Fin n) :
    x ∈ path.vertexList ↔ ∃ i, path.vertex i = x := by
  simp [Graph.SimplePath.vertexList, List.mem_finRange]

private theorem Graph.SimplePath.mem_segment_iff {G : Graph n} {a b z : Fin n}
    (P : G.SimplePath d a b) (u v : Fin (d + 1)) (h : u.val ≤ v.val) :
    z ∈ (P.segment u v h).vertexList ↔
      ∃ t : Fin (d + 1), u.val ≤ t.val ∧ t.val ≤ v.val ∧ P.vertex t = z := by
  rw [Graph.SimplePath.mem_vertexList]
  constructor
  · rintro ⟨i, hi⟩
    have hs := i.isLt
    have hv := v.isLt
    have hidx : u.val + i.val < d + 1 := by omega
    refine ⟨⟨u.val + i.val, hidx⟩, ?_, ?_, hi⟩
    · change u.val ≤ u.val + i.val
      omega
    · change u.val + i.val ≤ v.val
      omega
  · rintro ⟨t, hlow, hhi, hvertex⟩
    refine ⟨⟨t.val - u.val, by omega⟩, ?_⟩
    have idx : (⟨u.val + (t.val - u.val), by have := t.isLt; omega⟩ : Fin (d + 1)) = t :=
      Fin.ext (by change u.val + (t.val - u.val) = t.val; omega)
    change P.vertex ⟨u.val + (t.val - u.val), _⟩ = z
    rw [idx]
    exact hvertex

private theorem Graph.SimplePath.mem_join_iff {G : Graph n} {a b c z : Fin n}
    (P : G.SimplePath d a b) (Q : G.SimplePath e b c)
    (h : ∀ i j, P.vertex i = Q.vertex j → P.vertex i = b) :
    z ∈ (P.join Q h).vertexList ↔ z ∈ P.vertexList ∨ z ∈ Q.vertexList := by
  simp only [Graph.SimplePath.mem_vertexList]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hp : i.val < d
    · rw [P.join_vertex_left Q h i hp] at hi
      exact Or.inl ⟨_, hi⟩
    · rw [P.join_vertex_right Q h i (by omega)] at hi
      exact Or.inr ⟨_, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · have hbound := i.isLt
      by_cases ht : i.val < d
      · let j : Fin (d + e + 1) := ⟨i.val, by omega⟩
        exact ⟨j, (P.join_vertex_left Q h j ht).trans hi⟩
      · have hil : i = Fin.last d := Fin.ext (by change i.val = d; omega)
        have hz : b = z := P.last.symm.trans (hil ▸ hi)
        let j : Fin (d + e + 1) := ⟨d, by omega⟩
        refine ⟨j, (P.join_vertex_right Q h j (Nat.le_refl _)).trans ?_⟩
        have hj : (⟨d - d, by omega⟩ : Fin (e + 1)) = ⟨0, Nat.succ_pos e⟩ :=
          Fin.ext (Nat.sub_self d)
        rw [hj, Q.first, hz]
    · have hbound := i.isLt
      let j : Fin (d + e + 1) := ⟨d + i.val, by omega⟩
      refine ⟨j, (P.join_vertex_right Q h j (by change d ≤ d + i.val; omega)).trans ?_⟩
      have hj : (⟨d + i.val - d, by omega⟩ : Fin (e + 1)) = i :=
        Fin.ext (by change d + i.val - d = i.val; omega)
      change Q.vertex ⟨d + i.val - d, _⟩ = z
      exact (congrArg Q.vertex hj).trans hi

private theorem Graph.SimplePath.mem_reverse_iff {G : Graph n} {a b z : Fin n}
    (P : G.SimplePath d a b) : z ∈ P.reverse.vertexList ↔ z ∈ P.vertexList := by
  simp only [Graph.SimplePath.mem_vertexList]
  exact ⟨fun ⟨i, h⟩ => ⟨i.rev, h⟩, fun ⟨i, h⟩ =>
    ⟨i.rev, by simpa only [Graph.SimplePath.reverse, Fin.rev_rev] using h⟩⟩

def Graph.SimplePath.reframe {G : Graph n} {a b a' b' : Fin n}
    (P : G.SimplePath d a b) (ha : a = a') (hb : b = b') : G.SimplePath d a' b' :=
  ⟨P.vertex, P.injective, P.first.trans ha, P.last.trans hb, P.consecutive⟩

private theorem exists_last_index {d : Nat} (p : Fin (d + 1) → Prop)
    (h : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → j.val ≤ i.val := by
  let property (j : Nat) := ∃ i, p i ∧ j = i.val
  obtain ⟨b, hb⟩ := h
  obtain ⟨_, ⟨i, hi, rfl⟩, hmax⟩ := exists_maximal_nat_of_bound property d
    ⟨b.val, b, hb, rfl⟩ (by
      intro k hk
      obtain ⟨i, _, rfl⟩ := hk
      have := i.isLt
      omega)
  exact ⟨i, hi, fun j hj => hmax j.val ⟨j, hj, rfl⟩⟩

private theorem exists_first_index {d : Nat} (p : Fin (d + 1) → Prop)
    (h : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → i.val ≤ j.val := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨i, hi, hmax⟩ := exists_last_index (fun i => p i.rev)
    ⟨u.rev, by simpa only [Fin.rev_rev] using hu⟩
  refine ⟨i.rev, hi, fun j hj => ?_⟩
  have h := hmax j.rev (by simpa only [Fin.rev_rev] using hj)
  rw [Fin.val_rev] at h ⊢
  omega

/-- A detour between two positions that meets the original path only at
its ends. -/
private structure Graph.SimplePath.Bridge {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (a b : Fin (d + 1)) where
  ordered : a.val < b.val
  length : Nat
  path : G.SimplePath length (P.vertex a) (P.vertex b)
  meets : ∀ t, P.vertex t ∈ path.vertexList → t = a ∨ t = b

private theorem Graph.SimplePath.bridge_across {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (hconn : G.IsTwoConnected)
    (cut : Fin (d + 1)) (hlo : 0 < cut.val) (hhi : cut.val < d) :
    ∃ a b, a.val < cut.val ∧ cut.val < b.val ∧ Nonempty (P.Bridge a b) := by
  classical
  have hx : x ≠ P.vertex cut := fun h => by
    have h₀ := congrArg Fin.val (P.injective (P.first.trans h))
    change 0 = cut.val at h₀
    omega
  have hy : y ≠ P.vertex cut := fun h => by
    have hd := congrArg Fin.val (P.injective (P.last.trans h))
    change d = cut.val at hd
    omega
  obtain ⟨m, Q, hQ⟩ := hconn.2 (P.vertex cut) x y hx hy
  let before (i : Fin (m + 1)) := ∃ a : Fin (d + 1), a.val < cut.val ∧ Q.vertex i = P.vertex a
  let after (i : Fin (m + 1)) := ∃ b : Fin (d + 1), cut.val < b.val ∧ Q.vertex i = P.vertex b
  obtain ⟨j, ⟨b, hb, hjb⟩, hfirst⟩ := exists_first_index after
    ⟨Fin.last m, Fin.last d, hhi, Q.last.trans P.last.symm⟩
  have hzero : (0 : Fin (m + 1)).val < j.val := by
    by_cases h : j.val = 0
    · have hj : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext h
      have hleft : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = b :=
        P.injective (P.first.trans (Q.first.symm.trans (hj ▸ hjb)))
      have hl := congrArg Fin.val hleft
      change 0 = b.val at hl
      omega
    · change 0 < j.val
      omega
  obtain ⟨i, ⟨hij, a, ha, hia⟩, hlast⟩ :=
    exists_last_index (fun i => i.val < j.val ∧ before i)
      ⟨0, hzero, ⟨0, Nat.succ_pos d⟩, hlo, Q.first.trans P.first.symm⟩
  refine ⟨a, b, ha, hb, ⟨⟨by omega, j.val - i.val, (Q.segment i j (by omega)).reframe hia hjb, ?_⟩⟩⟩
  · intro t ht
    have hseg : P.vertex t ∈ (Q.segment i j (by omega)).vertexList := ht
    obtain ⟨k, hk₁, hk₂, hkt⟩ := (Q.mem_segment_iff i j (by omega)).mp hseg
    by_cases hki : k = i
    · subst k
      exact Or.inl (P.injective (hkt.symm.trans hia))
    by_cases hkj : k = j
    · subst k
      exact Or.inr (P.injective (hkt.symm.trans hjb))
    have hne : t ≠ cut := fun h => hQ k (hkt.trans (congrArg P.vertex h))
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have hs := hlast k ⟨by omega, t, h, hkt⟩
      exact False.elim (hki (Fin.ext (by omega)))
    · have hs := hfirst k ⟨t, h, hkt⟩
      exact False.elim (hkj (Fin.ext (by omega)))

private theorem Graph.SimplePath.Bridge.splice {G : Graph n} {x y : Fin n}
    {P : G.SimplePath d x y} {a b c f : Fin (d + 1)}
    (B : P.Bridge a b) (C : P.Bridge c f) (hfar : b.val < f.val)
    {z : Fin n} (hzB : z ∈ B.path.vertexList) (hzC : z ∈ C.path.vertexList)
    (hz : ∀ t, P.vertex t ≠ z) : Nonempty (P.Bridge a f) := by
  let old := B.path
  let new := C.path
  obtain ⟨w, hw⟩ := (new.mem_vertexList z).mp hzC
  have hw₀ : 0 < w.val := by
    apply Nat.pos_of_ne_zero
    intro h
    have hfirst : w = ⟨0, Nat.succ_pos C.length⟩ := Fin.ext h
    exact hz c (new.first.symm.trans (hfirst ▸ hw))
  obtain ⟨j, hj, hjmax⟩ := exists_last_index (fun i => new.vertex i ∈ old.vertexList)
    ⟨w, hw.symm ▸ hzB⟩
  have hj₀ : 0 < j.val := Nat.lt_of_lt_of_le hw₀ (hjmax w (hw.symm ▸ hzB))
  have hjlast : j.val < C.length := by
    have hj' := j.isLt
    apply Nat.lt_of_le_of_ne (by omega)
    intro h
    have heq : j = Fin.last C.length := Fin.ext h
    have hb := B.meets f (new.last ▸ (heq ▸ hj))
    rcases hb with he | he
    · have hlt := B.ordered
      rw [← he] at hlt
      omega
    · have heq := congrArg Fin.val he
      omega
  have hoff (t : Fin (d + 1)) : P.vertex t ≠ new.vertex j := by
    intro h
    rcases C.meets t ((new.mem_vertexList _).mpr ⟨j, h.symm⟩) with he | he
    · subst t
      have hval := congrArg Fin.val (new.injective (h.symm.trans new.first.symm))
      change j.val = 0 at hval
      omega
    · subst t
      have hval := congrArg Fin.val (new.injective (h.symm.trans new.last.symm))
      change j.val = C.length at hval
      omega
  obtain ⟨i, hi⟩ := (old.mem_vertexList _).mp hj
  have hiend : i.val < B.length := by
    have hlt := i.isLt
    apply Nat.lt_of_le_of_ne (by omega)
    intro h
    have he : i = Fin.last B.length := Fin.ext h
    exact hoff b (old.last.symm.trans (he ▸ hi))
  let low := (old.segment ⟨0, Nat.succ_pos B.length⟩ i (by simp)).reframe old.first hi
  have hjle : j.val ≤ (Fin.last C.length).val := Nat.le_of_lt hjlast
  let high := (new.segment j (Fin.last C.length) hjle).reframe rfl new.last
  have hjoin u v (he : low.vertex u = high.vertex v) : low.vertex u = new.vertex j := by
    have hu : low.vertex u ∈ low.vertexList := (low.mem_vertexList _).mpr ⟨u, rfl⟩
    obtain ⟨k, _, _, hlow⟩ := (old.mem_segment_iff ⟨0, _⟩ i (by simp)).mp hu
    have hmem : high.vertex v ∈ old.vertexList := (old.mem_vertexList _).mpr ⟨k, hlow.trans he⟩
    have hv : v.val < C.length - j.val + 1 := v.isLt
    have hle := hjmax ⟨j.val + v.val, by omega⟩ hmem
    have hzv : v.val = 0 := by
      change j.val + v.val ≤ j.val at hle
      omega
    have heq : v = ⟨0, by omega⟩ := Fin.ext hzv
    exact he.trans (heq ▸ high.first)
  let joined := low.join high hjoin
  refine ⟨⟨by have := B.ordered; omega, _ , joined, ?_⟩⟩
  intro t ht
  have hm := (low.mem_join_iff high hjoin).mp ht
  rcases hm with h | h
  · obtain ⟨k, _, hk, he⟩ := (old.mem_segment_iff ⟨0, _⟩ i (by simp)).mp h
    rcases B.meets t ((old.mem_vertexList _).mpr ⟨k, he⟩) with hta | htb
    · exact Or.inl hta
    · subst t
      have hval := congrArg Fin.val (old.injective (he.trans old.last.symm))
      change k.val = B.length at hval
      omega
  · obtain ⟨k, hk, _, he⟩ := (new.mem_segment_iff j (Fin.last C.length) hjle).mp h
    rcases C.meets t ((new.mem_vertexList _).mpr ⟨k, he⟩) with htc | htf
    · subst t
      have hval := congrArg Fin.val (new.injective (he.trans new.first.symm))
      change k.val = 0 at hval
      omega
    · exact Or.inr htf

private theorem Graph.SimplePath.farthest_bridge {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (hconn : G.IsTwoConnected)
    (cut : Fin (d + 1)) (hlo : 0 < cut.val) (hhi : cut.val < d) :
    ∃ a b, a.val < cut.val ∧ cut.val < b.val ∧ Nonempty (P.Bridge a b) ∧
      ∀ u v, u.val < cut.val → P.Bridge u v → v.val ≤ b.val := by
  obtain ⟨a, b, ha, hb, B⟩ := P.bridge_across hconn cut hlo hhi
  obtain ⟨far, ⟨near, hn, hf, H⟩, hmax⟩ := exists_last_index
    (fun v => ∃ u, u.val < cut.val ∧ cut.val < v.val ∧ Nonempty (P.Bridge u v))
    ⟨b, a, ha, hb, B⟩
  refine ⟨near, far, hn, hf, H, fun u v hu V => ?_⟩
  by_cases h : cut.val < v.val
  · exact hmax v ⟨u, hu, h, ⟨V⟩⟩
  · omega

/-- Two disjoint paths along a chain of detours. The paths start at
`root` and `r`, in either order. The earlier end advances whenever the
later end is bypassed by the next detour. -/
private structure Graph.SimplePath.BridgeRails {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (root r near far : Fin (d + 1)) where
  root_lt : root.val < r.val
  reaches : r.val ≤ near.val ∧ near.val < far.val
  startNear : Fin (d + 1)
  startFar : Fin (d + 1)
  starts : (startNear = root ∧ startFar = r) ∨ (startNear = r ∧ startFar = root)
  nearLength : Nat
  farLength : Nat
  nearPath : G.SimplePath nearLength (P.vertex startNear) (P.vertex near)
  farPath : G.SimplePath farLength (P.vertex startFar) (P.vertex far)
  disjoint : ∀ w, w ∈ nearPath.vertexList → w ∉ farPath.vertexList
  spine : ∀ t, P.vertex t ∈ nearPath.vertexList ∨ P.vertex t ∈ farPath.vertexList →
    t = root ∨ (r.val ≤ t.val ∧ t.val ≤ near.val) ∨ t = far
  sources : ∀ w, (w ∈ nearPath.vertexList ∨ w ∈ farPath.vertexList) →
    (∀ t, P.vertex t ≠ w) →
    ∃ a b, a.val < near.val ∧ b.val ≤ far.val ∧ ∃ B : P.Bridge a b, w ∈ B.path.vertexList
  maxReach : ∀ a b, a.val < near.val → P.Bridge a b → b.val ≤ far.val

private theorem Graph.SimplePath.BridgeRails.initial {G : Graph n} {x y : Fin n}
    {P : G.SimplePath d x y} {a r b : Fin (d + 1)}
    (ha : a.val < r.val) (hb : r.val < b.val) (B : P.Bridge a b)
    (hmax : ∀ u v, u.val < r.val → P.Bridge u v → v.val ≤ b.val) :
    Nonempty (P.BridgeRails a r r b) := by
  refine ⟨⟨ha, ⟨Nat.le_refl _, hb⟩, r, a, Or.inr ⟨rfl, rfl⟩, 0, B.length,
    Graph.SimplePath.single G (P.vertex r), B.path, ?_, ?_, ?_, hmax⟩⟩
  · intro w hw hn
    obtain ⟨i, hi⟩ := (Graph.SimplePath.mem_vertexList _ _).mp hw
    change P.vertex r = w at hi
    rcases B.meets r (hi.symm ▸ hn) with h | h
    · have hv := congrArg Fin.val h
      omega
    · have hv := congrArg Fin.val h
      omega
  · intro t ht
    rcases ht with ht | ht
    · obtain ⟨i, hi⟩ := (Graph.SimplePath.mem_vertexList _ _).mp ht
      change P.vertex r = P.vertex t at hi
      have ht := congrArg Fin.val (P.injective hi)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rcases B.meets t ht with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · intro w hw hoff
    rcases hw with hw | hw
    · obtain ⟨_, hi⟩ := (Graph.SimplePath.mem_vertexList _ _).mp hw
      exact False.elim (hoff r hi)
    · exact ⟨a, b, ha, Nat.le_refl _, B, hw⟩

private theorem Graph.SimplePath.BridgeRails.advance {G : Graph n} {x y : Fin n}
    {P : G.SimplePath d x y} {root r near far : Fin (d + 1)}
    (S : P.BridgeRails root r near far) (hconn : G.IsTwoConnected) (hfar : far.val < d) :
    ∃ finish, far.val < finish.val ∧ Nonempty (P.BridgeRails root r far finish) := by
  classical
  have hroot := S.root_lt
  obtain ⟨hr, hnear⟩ := S.reaches
  obtain ⟨start, finish, hstart, hfinish, ⟨B⟩, hmax⟩ :=
    P.farthest_bridge hconn far (by omega) hfar
  have hstart' : near.val ≤ start.val := by
    apply Nat.le_of_not_lt
    intro h
    have hv := S.maxReach start finish h B
    omega
  let segment := P.segment near start hstart'
  have mem_near : P.vertex near ∈ S.nearPath.vertexList :=
    (S.nearPath.mem_vertexList _).mpr ⟨Fin.last _, S.nearPath.last⟩
  have segment_meets {w : Fin n}
      (hw : w ∈ S.nearPath.vertexList ∨ w ∈ S.farPath.vertexList)
      (hseg : w ∈ segment.vertexList) : w = P.vertex near := by
    obtain ⟨t, hlo, hhi, he⟩ := (P.mem_segment_iff near start hstart').mp hseg
    rcases S.spine t (he.symm ▸ hw) with ht | ⟨_, ht⟩ | ht
    · have hval := congrArg Fin.val ht
      omega
    · have hval : t = near := Fin.ext (by omega)
      exact he.symm.trans (congrArg P.vertex hval)
    · have hval := congrArg Fin.val ht
      omega
  have newBridge_meets {w : Fin n}
      (hw : w ∈ S.nearPath.vertexList ∨ w ∈ S.farPath.vertexList)
      (hb : w ∈ B.path.vertexList) : w = P.vertex start := by
    by_cases h : ∃ t, P.vertex t = w
    · obtain ⟨t, ht⟩ := h
      rcases B.meets t (ht.symm ▸ hb) with he | he
      · exact ht.symm.trans (congrArg P.vertex he)
      · subst t
        rcases S.spine finish (ht.symm ▸ hw) with h | ⟨_, h⟩ | h
        · have hval := congrArg Fin.val h
          omega
        · omega
        · have hval := congrArg Fin.val h
          omega
    · obtain ⟨a, b, ha, hb', D, hm⟩ := S.sources w hw (fun t he => h ⟨t, he⟩)
      obtain ⟨E⟩ := D.splice B (by omega) hm hb (fun t he => h ⟨t, he⟩)
      have hv := S.maxReach a finish ha E
      omega
  have hjoin₁ i j (he : S.nearPath.vertex i = segment.vertex j) :
      S.nearPath.vertex i = P.vertex near :=
    segment_meets (Or.inl ((S.nearPath.mem_vertexList _).mpr ⟨i, rfl⟩))
      ((segment.mem_vertexList _).mpr ⟨j, he.symm⟩)
  let extended := S.nearPath.join segment hjoin₁
  have mem_segment_end : P.vertex start ∈ segment.vertexList :=
    (segment.mem_vertexList _).mpr ⟨Fin.last _, segment.last⟩
  have segment_disjoint {w : Fin n} (hw : w ∈ segment.vertexList) : w ∉ S.farPath.vertexList := by
    intro hf
    have hv := segment_meets (Or.inr hf) hw
    exact S.disjoint _ mem_near (hv ▸ hf)
  have hjoin₂ i j (he : extended.vertex i = B.path.vertex j) :
      extended.vertex i = P.vertex start := by
    have hm := (S.nearPath.mem_join_iff segment hjoin₁).mp
      ((extended.mem_vertexList _).mpr ⟨i, rfl⟩)
    rcases hm with h | h
    · exact newBridge_meets (Or.inl h) ((B.path.mem_vertexList _).mpr ⟨j, he.symm⟩)
    · obtain ⟨t, _, hu, ht⟩ := (P.mem_segment_iff near start hstart').mp h
      rcases B.meets t ((B.path.mem_vertexList _).mpr ⟨j, he.symm.trans ht.symm⟩) with h | h
      · exact ht.symm.trans (congrArg P.vertex h)
      · have hval := congrArg Fin.val h
        omega
  let advanced := extended.join B.path hjoin₂
  have support {w : Fin n} (hw : w ∈ advanced.vertexList) :
      w ∈ S.nearPath.vertexList ∨ w ∈ segment.vertexList ∨ w ∈ B.path.vertexList := by
    rcases (extended.mem_join_iff B.path hjoin₂).mp hw with h | h
    · rcases (S.nearPath.mem_join_iff segment hjoin₁).mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨finish, hfinish, ⟨⟨hroot, ⟨by omega, hfinish⟩, S.startFar, S.startNear,
    S.starts.elim (fun ⟨h, h'⟩ => Or.inr ⟨h', h⟩) (fun ⟨h, h'⟩ => Or.inl ⟨h', h⟩),
    S.farLength, _, S.farPath, advanced, ?_, ?_, ?_, hmax⟩⟩⟩
  · intro w hw ha
    rcases support ha with h | h | h
    · exact S.disjoint w h hw
    · exact segment_disjoint h hw
    · have h := newBridge_meets (Or.inr hw) h
      exact segment_disjoint mem_segment_end (h ▸ hw)
  · have liftOld (t : Fin (d + 1)) (hw : P.vertex t ∈ S.nearPath.vertexList ∨
        P.vertex t ∈ S.farPath.vertexList) :
        t = root ∨ (r.val ≤ t.val ∧ t.val ≤ far.val) ∨ t = finish := by
      rcases S.spine t hw with h | ⟨h, h'⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, Nat.le_of_eq (congrArg Fin.val h)⟩)
    intro t hw
    rcases hw with h | h
    · exact liftOld t (Or.inr h)
    · rcases support h with h | h | h
      · exact liftOld t (Or.inl h)
      · obtain ⟨k, hk₁, hk₂, he⟩ := (P.mem_segment_iff near start hstart').mp h
        have hv := congrArg Fin.val (P.injective he)
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rcases B.meets t h with h | h
        · have hv := congrArg Fin.val h
          exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr h)
  · have liftOld (w : Fin n) (hw : w ∈ S.nearPath.vertexList ∨
        w ∈ S.farPath.vertexList) (hoff : ∀ t, P.vertex t ≠ w) :
        ∃ a b, a.val < far.val ∧ b.val ≤ finish.val ∧
          ∃ D : P.Bridge a b, w ∈ D.path.vertexList := by
      obtain ⟨a, b, ha, hb, D, hm⟩ := S.sources w hw hoff
      exact ⟨a, b, by omega, by omega, D, hm⟩
    intro w hw hoff
    rcases hw with h | h
    · exact liftOld w (Or.inr h) hoff
    · rcases support h with h | h | h
      · exact liftOld w (Or.inl h) hoff
      · obtain ⟨t, _, _, he⟩ := (P.mem_segment_iff near start hstart').mp h
        exact False.elim (hoff t he)
      · exact ⟨start, finish, hstart, Nat.le_refl _, B, h⟩

private theorem Graph.SimplePath.bridge_rails {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (hconn : G.IsTwoConnected)
    (r s : Fin (d + 1)) (hr : 0 < r.val) (hrs : r.val ≤ s.val) (hs : s.val < d) :
    ∃ root near far, near.val ≤ s.val ∧ s.val < far.val ∧
      Nonempty (P.BridgeRails root r near far) := by
  obtain ⟨a, b, ha, hb, ⟨B⟩, hmax⟩ := P.farthest_bridge hconn r hr (by omega)
  obtain ⟨far, ⟨root, near, hnear, ⟨R⟩⟩, hmax⟩ := exists_last_index
    (fun far => ∃ root near, near.val ≤ s.val ∧ Nonempty (P.BridgeRails root r near far))
    ⟨b, a, r, hrs, Graph.SimplePath.BridgeRails.initial ha hb B hmax⟩
  refine ⟨root, near, far, hnear, ?_, ⟨R⟩⟩
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨next, hnext, D⟩ := R.advance hconn (by omega)
  have hm := hmax next ⟨root, far, h, D⟩
  omega

private theorem Graph.SimplePath.left_cap {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (root r : Fin (d + 1))
    (hroot : root.val < r.val) (hr : G.Adj x (P.vertex r)) :
    ∃ (length : Nat) (cap : G.SimplePath length (P.vertex root) (P.vertex r)),
      x ∈ cap.vertexList ∧
      (∀ t : Fin (d + 1), t.val ≤ r.val → G.Adj x (P.vertex t) → P.vertex t ∈ cap.vertexList) ∧
      (∀ w ∈ cap.vertexList, ∃ t : Fin (d + 1), t.val ≤ r.val ∧ P.vertex t = w) := by
  obtain ⟨i, ⟨hi, ha⟩, hmin⟩ := exists_first_index
    (fun t => root.val < t.val ∧ G.Adj x (P.vertex t)) ⟨r, hroot, hr⟩
  have hir := hmin r ⟨hroot, hr⟩
  let z : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
  let back := (P.segment z root (by change 0 ≤ root.val; omega)).reverse.reframe rfl P.first
  let chord := Graph.SimplePath.one ha
  have back_support {v : Fin n} (hv : v ∈ back.vertexList) :
      ∃ t : Fin (d + 1), t.val ≤ root.val ∧ P.vertex t = v := by
    have hm := (Graph.SimplePath.mem_reverse_iff (P.segment z root (by change 0 ≤ root.val; omega))).mp hv
    obtain ⟨j, _, hj, he⟩ := (P.mem_segment_iff z root (by change 0 ≤ root.val; omega)).mp hm
    exact ⟨j, hj, he⟩
  have chord_support (j : Fin 2) : chord.vertex j = x ∨ chord.vertex j = P.vertex i := by
    change (if j.val = 0 then x else P.vertex i) = x ∨
      (if j.val = 0 then x else P.vertex i) = P.vertex i
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hjoin₁ j k (he : back.vertex j = chord.vertex k) : back.vertex j = x := by
    rcases chord_support k with h | h
    · exact he.trans h
    · obtain ⟨t, ht, hv⟩ := back_support ((back.mem_vertexList _).mpr ⟨j, rfl⟩)
      have hi' := congrArg Fin.val (P.injective (hv.trans (he.trans h)))
      omega
  let first := back.join chord hjoin₁
  let tail := P.segment i r hir
  have hjoin₂ j k (he : first.vertex j = tail.vertex k) : first.vertex j = P.vertex i := by
    obtain ⟨t, ht, _, hv⟩ := (P.mem_segment_iff i r hir).mp
      ((tail.mem_vertexList _).mpr ⟨k, he.symm⟩)
    have hm := (back.mem_join_iff chord hjoin₁).mp ((first.mem_vertexList _).mpr ⟨j, rfl⟩)
    rcases hm with h | h
    · obtain ⟨u, hu, heq⟩ := back_support h
      have hval := congrArg Fin.val (P.injective (hv.trans heq.symm))
      omega
    · obtain ⟨c, hc⟩ := (chord.mem_vertexList _).mp h
      rcases chord_support c with h | h
      · have hz := congrArg Fin.val (P.injective (hv.trans (hc.symm.trans (h.trans P.first.symm))))
        change t.val = 0 at hz
        omega
      · exact hc.symm.trans h
  let cap := first.join tail hjoin₂
  refine ⟨_, cap, ?_, ?_, ?_⟩
  · have hx : x ∈ back.vertexList := (back.mem_vertexList _).mpr ⟨Fin.last _, back.last⟩
    exact (first.mem_join_iff tail hjoin₂).mpr (Or.inl ((back.mem_join_iff chord hjoin₁).mpr (Or.inl hx)))
  · intro t htr htx
    by_cases ht : t.val ≤ root.val
    · have h : P.vertex t ∈ (P.segment z root (by change 0 ≤ root.val; omega)).vertexList :=
        (P.mem_segment_iff z root (by change 0 ≤ root.val; omega)).mpr ⟨t, by change 0 ≤ t.val; omega, ht, rfl⟩
      have hb : P.vertex t ∈ back.vertexList :=
        (Graph.SimplePath.mem_reverse_iff (P.segment z root (by change 0 ≤ root.val; omega))).mpr h
      exact (first.mem_join_iff tail hjoin₂).mpr (Or.inl ((back.mem_join_iff chord hjoin₁).mpr (Or.inl hb)))
    · have hti := hmin t ⟨by omega, htx⟩
      exact (first.mem_join_iff tail hjoin₂).mpr (Or.inr ((P.mem_segment_iff i r hir).mpr ⟨t, hti, htr, rfl⟩))
  · intro v hv
    rcases (first.mem_join_iff tail hjoin₂).mp hv with h | h
    · rcases (back.mem_join_iff chord hjoin₁).mp h with h | h
      · obtain ⟨j, hj, he⟩ := back_support h
        exact ⟨j, by omega, he⟩
      · obtain ⟨j, hj⟩ := (chord.mem_vertexList _).mp h
        rcases chord_support j with h | h
        · exact ⟨z, by change 0 ≤ r.val; omega, P.first.trans (h.symm.trans hj)⟩
        · exact ⟨i, hir, h.symm.trans hj⟩
    · obtain ⟨j, _, hj, he⟩ := (P.mem_segment_iff i r hir).mp h
      exact ⟨j, hj, he⟩

private theorem Graph.SimplePath.right_cap {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (s far : Fin (d + 1))
    (hfar : s.val < far.val) (hs : G.Adj y (P.vertex s)) :
    ∃ (length : Nat) (cap : G.SimplePath length (P.vertex s) (P.vertex far)),
      y ∈ cap.vertexList ∧
      (∀ t : Fin (d + 1), s.val ≤ t.val → G.Adj y (P.vertex t) → P.vertex t ∈ cap.vertexList) ∧
      (∀ w ∈ cap.vertexList, ∃ t : Fin (d + 1), s.val ≤ t.val ∧ P.vertex t = w) := by
  have hh : far.rev.val < s.rev.val := by
    rw [Fin.val_rev, Fin.val_rev]
    have := far.isLt
    omega
  have ha : G.Adj y (P.reverse.vertex s.rev) := by
    simpa only [Graph.SimplePath.reverse, Fin.rev_rev] using hs
  obtain ⟨l, C, hy, hcap, hsup⟩ := P.reverse.left_cap far.rev s.rev hh ha
  have ef : P.reverse.vertex far.rev = P.vertex far := by simp [Graph.SimplePath.reverse]
  have es : P.reverse.vertex s.rev = P.vertex s := by simp [Graph.SimplePath.reverse]
  let cap := C.reverse.reframe es ef
  refine ⟨l, cap, (C.mem_reverse_iff).mpr hy, ?_, ?_⟩
  · intro t ht hyt
    have hv : P.reverse.vertex t.rev = P.vertex t := by simp [Graph.SimplePath.reverse]
    have h : t.rev.val ≤ s.rev.val := by rw [Fin.val_rev, Fin.val_rev]; omega
    have hm := hcap t.rev h (hv.symm ▸ hyt)
    exact (C.mem_reverse_iff).mpr (hv ▸ hm)
  · intro w hw
    obtain ⟨t, ht, he⟩ := hsup w ((C.mem_reverse_iff).mp hw)
    refine ⟨t.rev, ?_, he⟩
    rw [Fin.val_rev] at ht ⊢
    have := s.isLt
    omega

private theorem Graph.SimplePath.degree_le_length_of_cover {G : Graph n}
    {a b c f z : Fin n} (P : G.SimplePath d a b) (C : G.SimplePath e c f)
    (hz : z ∈ C.vertexList)
    (hcover : ∀ u ∈ P.vertexList, G.Adj z u → u ∈ C.vertexList) :
    G.degreeIn P.vertexList z ≤ e := by
  classical
  have hle : G.degreeIn P.vertexList z ≤ G.degreeIn C.vertexList z := by
    unfold Graph.degreeIn
    simp only [List.countP_eq_length_filter]
    have hn : (P.vertexList.filter (fun u => decide (G.Adj z u))).Nodup :=
      P.vertexList_nodup.filter _
    apply hn.length_le_of_subset
    intro u hu
    obtain ⟨hm, ha⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨hcover u hm (of_decide_eq_true ha), ha⟩
  have h := G.degreeIn_le_pred_length hz
  simp only [Graph.SimplePath.vertexList, List.length_map, List.length_finRange,
    Nat.add_sub_cancel] at h
  exact Nat.le_trans hle h

private theorem Graph.SimplePath.length_positive {G : Graph n} {a b : Fin n}
    (P : G.SimplePath d a b) (hne : a ≠ b) : 0 < d := by
  apply Nat.pos_of_ne_zero
  intro h
  have eq : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = Fin.last d :=
    Fin.ext (by change 0 = d; omega)
  exact hne (P.first.symm.trans ((congrArg P.vertex eq).trans P.last))

private theorem Graph.SimplePath.close_bridge_rails {G : Graph n} {x y : Fin n}
    {P : G.SimplePath d x y} {root r near s far : Fin (d + 1)}
    (S : P.BridgeRails root r near far) (hnear : near.val ≤ s.val) (hfar : s.val < far.val)
    (hxr : G.Adj x (P.vertex r)) (hys : G.Adj y (P.vertex s))
    (hxmax : ∀ t, G.Adj x (P.vertex t) → t.val ≤ r.val)
    (hymin : ∀ t, G.Adj y (P.vertex t) → s.val ≤ t.val)
    (hsum : k ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y) : G.HasCycleAtLeast k := by
  have hroot := S.root_lt
  obtain ⟨hr, hrFar⟩ := S.reaches
  let spine := P.segment near s hnear
  have memNear : P.vertex near ∈ S.nearPath.vertexList :=
    (S.nearPath.mem_vertexList _).mpr ⟨Fin.last _, S.nearPath.last⟩
  have meets_spine {v : Fin n}
      (hv : v ∈ S.nearPath.vertexList ∨ v ∈ S.farPath.vertexList)
      (hm : v ∈ spine.vertexList) : v = P.vertex near := by
    obtain ⟨t, ht, hs, he⟩ := (P.mem_segment_iff near s hnear).mp hm
    rcases S.spine t (he.symm ▸ hv) with h | ⟨_, h⟩ | h
    · have hv := congrArg Fin.val h
      omega
    · exact he.symm.trans (congrArg P.vertex (Fin.ext (by omega : t.val = near.val)))
    · have hv := congrArg Fin.val h
      omega
  have hjoin₁ i j (he : S.nearPath.vertex i = spine.vertex j) :
      S.nearPath.vertex i = P.vertex near :=
    meets_spine (Or.inl ((S.nearPath.mem_vertexList _).mpr ⟨i, rfl⟩))
      ((spine.mem_vertexList _).mpr ⟨j, he.symm⟩)
  let A := S.nearPath.join spine hjoin₁
  let B := S.farPath
  have hdisjoint {w : Fin n} (ha : w ∈ A.vertexList) (hb : w ∈ B.vertexList) : False := by
    rcases (S.nearPath.mem_join_iff spine hjoin₁).mp ha with hh | hh
    · exact S.disjoint w hh hb
    · have he := meets_spine (Or.inr hb) hh
      exact S.disjoint _ memNear (he ▸ hb)
  have hpositions (t : Fin (d + 1)) (h :
      P.vertex t ∈ A.vertexList ∨ P.vertex t ∈ B.vertexList) :
      t = root ∨ (r.val ≤ t.val ∧ t.val ≤ s.val) ∨ t = far := by
    have old (h' : P.vertex t ∈ S.nearPath.vertexList ∨ P.vertex t ∈ S.farPath.vertexList) :
        t = root ∨ (r.val ≤ t.val ∧ t.val ≤ s.val) ∨ t = far := by
      rcases S.spine t h' with h | ⟨h, h'⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, by omega⟩)
      · exact Or.inr (Or.inr h)
    rcases h with h | h
    · rcases (S.nearPath.mem_join_iff spine hjoin₁).mp h with hm | hm
      · exact old (Or.inl hm)
      · obtain ⟨u, hu₁, hu₂, he⟩ := (P.mem_segment_iff near s hnear).mp hm
        have hv := congrArg Fin.val (P.injective he)
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact old (Or.inr h)
  obtain ⟨l, L, hx, lcovers, lplaces⟩ := P.left_cap root r hroot hxr
  obtain ⟨q, R, hy, rcovers, rplaces⟩ := P.right_cap s far hfar hys
  have hleftDeg := P.degree_le_length_of_cover L hx (by
    intro u hu h
    obtain ⟨j, rfl⟩ := (P.mem_vertexList u).mp hu
    exact lcovers j (hxmax j h) h)
  have hrightDeg := P.degree_le_length_of_cover R hy (by
    intro u hu h
    obtain ⟨j, rfl⟩ := (P.mem_vertexList u).mp hu
    exact rcovers j (hymin j h) h)
  obtain ⟨C, hC⟩ : ∃ C : G.SimplePath l (P.vertex S.startFar) (P.vertex S.startNear),
      ∀ w, w ∈ C.vertexList ↔ w ∈ L.vertexList := by
    rcases S.starts with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨L.reverse.reframe (congrArg P.vertex hb.symm) (congrArg P.vertex ha.symm),
        fun w => L.mem_reverse_iff⟩
    · exact ⟨L.reframe (congrArg P.vertex hb.symm) (congrArg P.vertex ha.symm),
        fun w => Iff.rfl⟩
  have startA : P.vertex S.startNear ∈ A.vertexList :=
    (A.mem_vertexList _).mpr ⟨⟨0, _⟩, A.first⟩
  have startB : P.vertex S.startFar ∈ B.vertexList :=
    (B.mem_vertexList _).mpr ⟨⟨0, _⟩, B.first⟩
  have endA : P.vertex s ∈ A.vertexList := (A.mem_vertexList _).mpr ⟨Fin.last _, A.last⟩
  have left_meets {w : Fin n} (hc : w ∈ C.vertexList)
      (hp : w ∈ A.vertexList ∨ w ∈ B.vertexList) :
      w = P.vertex S.startNear ∨ w = P.vertex S.startFar := by
    obtain ⟨t, ht, he⟩ := lplaces w ((hC w).mp hc)
    have val : t = root ∨ t = r := by
      rcases hpositions t (he.symm ▸ hp) with h | ⟨h, _⟩ | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext (by omega))
      · have hh := congrArg Fin.val h
        omega
    rcases S.starts with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases val with h | h
      · exact Or.inl (he.symm.trans (congrArg P.vertex (h.trans ha.symm)))
      · exact Or.inr (he.symm.trans (congrArg P.vertex (h.trans hb.symm)))
    · rcases val with h | h
      · exact Or.inr (he.symm.trans (congrArg P.vertex (h.trans hb.symm)))
      · exact Or.inl (he.symm.trans (congrArg P.vertex (h.trans ha.symm)))
  have left_A {w : Fin n} (hc : w ∈ C.vertexList) (ha : w ∈ A.vertexList) :
      w = P.vertex S.startNear := by
    rcases left_meets hc (Or.inl ha) with h | h
    · exact h
    · exact False.elim (hdisjoint ha (h.symm ▸ startB))
  have left_B {w : Fin n} (hc : w ∈ C.vertexList) (hb : w ∈ B.vertexList) :
      w = P.vertex S.startFar := by
    rcases left_meets hc (Or.inr hb) with h | h
    · exact False.elim (hdisjoint (h.symm ▸ startA) hb)
    · exact h
  have right_meets {w : Fin n} (hc : w ∈ R.vertexList)
      (hp : w ∈ A.vertexList ∨ w ∈ B.vertexList) :
      w = P.vertex s ∨ w = P.vertex far := by
    obtain ⟨t, ht, he⟩ := rplaces w hc
    rcases hpositions t (he.symm ▸ hp) with h | ⟨_, h⟩ | h
    · have hh := congrArg Fin.val h
      omega
    · exact Or.inl (he.symm.trans (congrArg P.vertex (Fin.ext (by omega : t.val = s.val))))
    · exact Or.inr (he.symm.trans (congrArg P.vertex h))
  have endB : P.vertex far ∈ B.vertexList := (B.mem_vertexList _).mpr ⟨Fin.last _, B.last⟩
  have right_A {w : Fin n} (hc : w ∈ R.vertexList) (ha : w ∈ A.vertexList) :
      w = P.vertex s := by
    rcases right_meets hc (Or.inl ha) with h | h
    · exact h
    · exact False.elim (hdisjoint ha (h.symm ▸ endB))
  have right_B {w : Fin n} (hc : w ∈ R.vertexList) (hb : w ∈ B.vertexList) :
      w = P.vertex far := by
    rcases right_meets hc (Or.inr hb) with h | h
    · exact False.elim (hdisjoint (h.symm ▸ endA) hb)
    · exact h
  have caps_meet {w : Fin n} (hl : w ∈ C.vertexList) (hr : w ∈ R.vertexList) :
      w = P.vertex S.startNear := by
    obtain ⟨u, hu, he⟩ := lplaces w ((hC w).mp hl)
    obtain ⟨v, hv, hf⟩ := rplaces w hr
    have idx := congrArg Fin.val (P.injective (he.trans hf.symm))
    have vs : v = s := Fin.ext (by omega)
    exact left_A hl ((vs ▸ hf) ▸ endA)
  have joinRight i j (he : A.vertex i = R.vertex j) :
      A.vertex i = P.vertex s :=
    right_A ((R.mem_vertexList _).mpr ⟨j, he.symm⟩) ((A.mem_vertexList _).mpr ⟨i, rfl⟩)
  have joinLeft i j (he : B.reverse.vertex i = C.vertex j) :
      B.reverse.vertex i = P.vertex S.startFar :=
    left_B ((C.mem_vertexList _).mpr ⟨j, he.symm⟩)
      ((B.mem_reverse_iff).mp ((B.reverse.mem_vertexList _).mpr ⟨i, rfl⟩))
  let up := A.join R joinRight
  let down := B.reverse.join C joinLeft
  have hstart : S.startNear.val < far.val := by
    rcases S.starts with ⟨ha, _⟩ | ⟨ha, _⟩
    · have hv := congrArg Fin.val ha
      omega
    · have hv := congrArg Fin.val ha
      omega
  have hne : P.vertex S.startNear ≠ P.vertex far := fun h => by
    have he := congrArg Fin.val (P.injective h)
    omega
  obtain ⟨cycle, hinj, hedge⟩ := G.cycle_of_two_paths up down
    (up.length_positive hne) (down.length_positive hne.symm) (by
      intro i j hi hj he
      have hA := (A.mem_join_iff R joinRight).mp ((up.mem_vertexList _).mpr ⟨i, he⟩)
      have hB := (B.reverse.mem_join_iff C joinLeft).mp ((down.mem_vertexList _).mpr ⟨j, rfl⟩)
      rcases hA with ha | ha <;> rcases hB with hb | hb
      · exact hdisjoint ha ((B.mem_reverse_iff).mp hb)
      · have hw := left_A hb ha
        exact (Nat.ne_of_lt hj) (congrArg Fin.val (down.injective (hw.trans down.last.symm)))
      · have hw := right_B ha ((B.mem_reverse_iff).mp hb)
        exact (Nat.ne_of_lt hi) (congrArg Fin.val (up.injective ((he.trans hw).trans up.last.symm)))
      · have hw := caps_meet hb ha
        exact (Nat.ne_of_lt hj) (congrArg Fin.val (down.injective (hw.trans down.last.symm))))
  refine ⟨(S.nearLength + (s.val - near.val) + q) + (S.farLength + l), by omega, cycle, hinj, hedge⟩

private theorem Graph.cycle_of_crossing_chords {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (left right : Fin d) (horder : right.val ≤ left.val)
    (hx : G.Adj x (P.vertex left.succ)) (hy : G.Adj y (P.vertex right.castSucc)) :
    ∃ cycle : Fin (right.val + 1 + (d - left.val)) → Fin n, Function.Injective cycle ∧
      (∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) ∧
      ∀ j, ∃ i, P.vertex i = cycle j := by
  let length := right.val + 1 + (d - left.val)
  have hleft := left.isLt
  have hright := right.isLt
  let index (i : Fin length) : Fin (d + 1) :=
    ⟨if i.val ≤ right.val then i.val else d + right.val + 1 - i.val, by
      have hi : i.val < right.val + 1 + (d - left.val) := i.isLt
      by_cases h : i.val ≤ right.val <;> simp only [h, ite_true, ite_false] <;> omega⟩
  have front (i : Fin length) (h : i.val ≤ right.val) : (index i).val = i.val :=
    ite_eq_left h
  have back (i : Fin length) (h : right.val < i.val) :
      (index i).val = d + right.val + 1 - i.val :=
    ite_eq_right (by omega)
  have hin : Function.Injective index := by
    intro i j he
    apply Fin.ext
    have hv := congrArg Fin.val he
    have hi' : i.val < right.val + 1 + (d - left.val) := i.isLt
    have hj' : j.val < right.val + 1 + (d - left.val) := j.isLt
    by_cases hi : i.val ≤ right.val
    · rw [front i hi] at hv
      by_cases hj : j.val ≤ right.val
      · rw [front j hj] at hv
        exact hv
      · rw [back j (by omega)] at hv
        omega
    · rw [back i (by omega)] at hv
      by_cases hj : j.val ≤ right.val
      · rw [front j hj] at hv
        omega
      · rw [back j (by omega)] at hv
        omega
  refine ⟨P.vertex ∘ index, P.injective.comp hin, ?_, fun j => ⟨index j, rfl⟩⟩
  intro i
  let next := cycleStep i 1
  change G.Adj (P.vertex (index i)) (P.vertex (index next))
  have hi : i.val < right.val + 1 + (d - left.val) := i.isLt
  by_cases hwrap : i.val + 1 = length
  · have hzero : next.val = 0 := by
      change (i.val + 1) % length = 0
      rw [hwrap, Nat.mod_self]
    have hw : i.val + 1 = right.val + 1 + (d - left.val) := hwrap
    have hfinish : index i = left.succ := by
      apply Fin.ext
      rw [back i (by omega)]
      change d + right.val + 1 - i.val = left.val + 1
      omega
    have hstart : index next = (⟨0, by omega⟩ : Fin (d + 1)) := by
      apply Fin.ext
      rw [front _ (by omega), hzero]
    rw [hfinish, hstart, P.first]
    exact G.symmetric hx
  · have hn : next.val = i.val + 1 := by
      change (i.val + 1) % length = i.val + 1
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    rcases Nat.lt_trichotomy i.val right.val with before | atPivot | after
    · let j : Fin d := ⟨i.val, by omega⟩
      have h₁ : index i = j.castSucc := Fin.ext (front i (by omega))
      have h₂ : index next = j.succ := Fin.ext ((front next (by omega)).trans hn)
      rw [h₁, h₂]
      exact P.consecutive j
    · have h₁ : index i = right.castSucc := Fin.ext ((front i (by omega)).trans atPivot)
      have h₂ : index next = Fin.last d := by
        apply Fin.ext
        rw [back _ (by omega), hn]
        change d + right.val + 1 - (i.val + 1) = d
        omega
      rw [h₁, h₂, P.last]
      exact G.symmetric hy
    · let j : Fin d := ⟨d + right.val - i.val, by omega⟩
      have h₁ : index i = j.succ := by
        apply Fin.ext
        rw [back _ after]
        change d + right.val + 1 - i.val = d + right.val - i.val + 1
        omega
      have h₂ : index next = j.castSucc := by
        apply Fin.ext
        rw [back _ (by omega), hn]
        change d + right.val + 1 - (i.val + 1) = d + right.val - i.val
        omega
      rw [h₁, h₂]
      exact G.symmetric (P.consecutive j)

private theorem Graph.cycleAtLeast_of_crossing_chords {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (left right : Fin d) (horder : right.val ≤ left.val)
    (hlen : k ≤ right.val + 1 + (d - left.val))
    (hx : G.Adj x (P.vertex left.succ)) (hy : G.Adj y (P.vertex right.castSucc)) :
    G.HasCycleAtLeast k := by
  obtain ⟨cycle, hinj, hadj, _⟩ := G.cycle_of_crossing_chords P left right horder hx hy
  exact ⟨_, hlen, cycle, hinj, hadj⟩

private noncomputable def Graph.SimplePath.leftProfile {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (i : Fin d) : Bool := by
  classical
  exact decide (G.Adj x (P.vertex i.succ))

private noncomputable def Graph.SimplePath.rightProfile {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (i : Fin d) : Bool := by
  classical
  exact decide (G.Adj y (P.vertex i.castSucc))

private theorem Graph.SimplePath.endpoint_degree_sum {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) :
    G.degreeIn P.vertexList x + G.degreeIn P.vertexList y =
      (List.finRange d).countP P.leftProfile + (List.finRange d).countP P.rightProfile := by
  classical
  have hL : G.degreeIn P.vertexList x = (List.finRange d).countP P.leftProfile := by
    unfold Graph.degreeIn Graph.SimplePath.vertexList
    rw [List.finRange_succ, List.map_cons, List.countP_cons, List.map_map, List.countP_map]
    have hfirst : P.vertex (0 : Fin (d + 1)) = x := P.first
    simp only [hfirst, decide_eq_true_eq, G.loopless x, ite_false, Nat.add_zero]
    rfl
  have hR : G.degreeIn P.vertexList y = (List.finRange d).countP P.rightProfile := by
    unfold Graph.degreeIn Graph.SimplePath.vertexList
    rw [List.finRange_succ_last, List.map_append, List.countP_append, List.map_map, List.countP_map]
    simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
      P.last, decide_eq_true_eq, G.loopless y, ite_false, Nat.add_zero]
    rfl
  rw [hL, hR]

private theorem countP_or_of_disjoint (xs : List α) (p q : α → Bool)
    (h : ∀ x, ¬ (p x = true ∧ q x = true)) :
    xs.countP p + xs.countP q = xs.countP (fun x => p x || q x) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hp : p x <;> cases hq : q x
    all_goals simp only [List.countP_cons, hp, hq, Bool.false_eq_true, ite_false, ite_true,
      Bool.false_or, Bool.true_or]
    all_goals first | omega | exact False.elim (h x ⟨hp, hq⟩)

/-- The left endpoint sees some position strictly after a neighbour of
the right endpoint of the path. -/
def Graph.SimplePath.HasCrossingChords {G : Graph n} {x y : Fin n} (P : G.SimplePath d x y) : Prop :=
  ∃ i j : Fin d, j.val ≤ i.val ∧ G.Adj x (P.vertex i.succ) ∧ G.Adj y (P.vertex j.castSucc)

/-- Overlapping endpoint neighbourhoods produce a cycle of length at
least nine if their degree sum is at least nine. Count the empty slots
between the closest crossing pair of shifted endpoint profiles. -/
private theorem Graph.cycleAtLeast_of_overlapping_endpoint_neighbours {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (hlen : k ≤ d + 1)
    (hd : k ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y)
    (hoverlap : P.HasCrossingChords) : G.HasCycleAtLeast k := by
  classical
  apply Classical.byContradiction
  intro hno
  let allowed (i j : Fin d) :=
    j.val ≤ i.val ∧ P.leftProfile i = true ∧ P.rightProfile j = true
  have disjoint (i : Fin d) : ¬ (P.leftProfile i = true ∧ P.rightProfile i = true) := by
    rintro ⟨hi, hj⟩
    exact hno (G.cycleAtLeast_of_crossing_chords P i i (Nat.le_refl _)
      (by have := i.isLt; omega) (of_decide_eq_true hi) (of_decide_eq_true hj))
  let len (i j : Fin d) := j.val + 1 + (d - i.val)
  let feasible (l : Nat) := ∃ i j, allowed i j ∧ l = len i j
  obtain ⟨best, ⟨i, j, ⟨hij, hi, hj⟩, rfl⟩, hmax⟩ := exists_maximal_nat_of_bound feasible (d + 1) (by
    obtain ⟨i, j, h, ha, hb⟩ := hoverlap
    exact ⟨len i j, i, j, ⟨h, decide_eq_true ha, decide_eq_true hb⟩, rfl⟩) (by
    intro l hl
    obtain ⟨i, j, hs, rfl⟩ := hl
    have := i.isLt
    have := hs.1
    dsimp [len]
    omega)
  have strict : j.val < i.val := by
    apply Nat.lt_of_le_of_ne hij
    intro heq
    have e : j = i := Fin.ext heq
    exact disjoint i ⟨hi, e ▸ hj⟩
  have noProfile (z : Fin d) (hl : j.val < z.val) (hr : z.val < i.val) :
      (P.leftProfile z || P.rightProfile z) = false := by
    have noleft : P.leftProfile z = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      have h := hmax (len z j) ⟨z, j, ⟨by omega, hz, hj⟩, rfl⟩
      have := i.isLt
      have := z.isLt
      dsimp [len] at h
      omega
    have noright : P.rightProfile z = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      have h := hmax (len i z) ⟨i, z, ⟨by omega, hi, hz⟩, rfl⟩
      dsimp [len] at h
      omega
    simp [noleft, noright]
  let hits := (List.finRange d).filter fun z => P.leftProfile z || P.rightProfile z
  let middle (z : Fin (i.val - j.val - 1)) : Fin d :=
    ⟨j.val + 1 + z.val, by have := z.isLt; have := i.isLt; omega⟩
  let gaps := (List.finRange (i.val - j.val - 1)).map middle
  have hgap : gaps.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (by
    intro u v hn he
    apply hn
    have h := congrArg Fin.val he
    change j.val + 1 + u.val = j.val + 1 + v.val at h
    exact Fin.ext (by omega)))
  have hhit : hits.Nodup := (List.nodup_finRange _).filter _
  have hnodup : (hits ++ gaps).Nodup := List.nodup_append.mpr ⟨hhit, hgap, by
    intro u hu v hv he
    subst v
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    have h := (List.mem_filter.mp hu).2
    have hz := z.isLt
    rw [noProfile (middle z) (by change j.val < j.val + 1 + z.val; omega)
      (by change j.val + 1 + z.val < i.val; omega)] at h
    contradiction⟩
  have hsub : hits ++ gaps ⊆ List.finRange d := fun _ _ => List.mem_finRange _
  have hcount := hnodup.length_le_of_subset hsub
  simp only [List.length_append, gaps, List.length_map, List.length_finRange] at hcount
  have hhits : hits.length = G.degreeIn P.vertexList x + G.degreeIn P.vertexList y := by
    rw [P.endpoint_degree_sum, countP_or_of_disjoint (List.finRange d) _ _ disjoint,
      List.countP_eq_length_filter]
  rw [hhits] at hcount
  exact hno (G.cycleAtLeast_of_crossing_chords P i j hij (by have := i.isLt; omega)
    (of_decide_eq_true hi) (of_decide_eq_true hj))

theorem Graph.longCycle_of_overlapping_endpoint_neighbours {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (h₈ : 8 ≤ d)
    (hd : 9 ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y)
    (hoverlap : P.HasCrossingChords) : G.HasLongCycle :=
  G.cycleAtLeast_of_overlapping_endpoint_neighbours P (by omega) hd hoverlap

/-- If the total endpoint degree exceeds the number of edges of the path,
the successor and predecessor incidence sets intersect. -/
theorem Graph.cycle_embedding_of_path_endpoint_degree_sum_gt {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (hd : d < G.degreeIn P.vertexList x + G.degreeIn P.vertexList y) :
    ∃ cycle : Fin (d + 1) → Fin n, Function.Injective cycle ∧
      (∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) ∧
      ∀ j, ∃ i, P.vertex i = cycle j := by
  classical
  have hp : ∃ i : Fin d, P.leftProfile i = true ∧ P.rightProfile i = true := by
    apply Classical.byContradiction
    intro hnone
    rw [P.endpoint_degree_sum, countP_or_of_disjoint (List.finRange d) _ _ (fun i h => hnone ⟨i, h⟩)] at hd
    have hcap := List.countP_le_length (l := List.finRange d)
      (p := fun i => P.leftProfile i || P.rightProfile i)
    rw [List.length_finRange] at hcap
    omega
  obtain ⟨i, hi, hj⟩ := hp
  have hlen : i.val + 1 + (d - i.val) = d + 1 := by
    have := i.isLt
    omega
  let hasEmbedding (length : Nat) := ∃ cycle : Fin length → Fin n, Function.Injective cycle ∧
    (∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) ∧ ∀ j, ∃ i, P.vertex i = cycle j
  have hc : hasEmbedding (i.val + 1 + (d - i.val)) :=
    G.cycle_of_crossing_chords P i i (Nat.le_refl _) (of_decide_eq_true hi) (of_decide_eq_true hj)
  have done : hasEmbedding (d + 1) := hlen ▸ hc
  exact done

theorem Graph.longCycle_of_path_endpoint_degree_sum_gt {G : Graph n} {x y : Fin n}
    (P : G.SimplePath d x y) (h₈ : 8 ≤ d)
    (hd : d < G.degreeIn P.vertexList x + G.degreeIn P.vertexList y) : G.HasLongCycle := by
  obtain ⟨cycle, hinj, hadj, _⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P hd
  exact ⟨_, by omega, cycle, hinj, hadj⟩

/-- The part of Kopylov's path-endpoint lemma still needed at this order.
The case of endpoint degree sum greater than the path length is proved above. -/
def KopylovPathLemmaNine (n : Nat) : Prop :=
  ∀ (G : Graph n), G.IsTwoConnected →
    ∀ {d : Nat} {x y : Fin n} (P : G.SimplePath d x y), 8 ≤ d →
      let endpointDegree := G.degreeIn P.vertexList x + G.degreeIn P.vertexList y
      9 ≤ endpointDegree → endpointDegree ≤ d → G.HasLongCycle

/-- The existing reductions can be supplied with just the separated case
of the path-endpoint lemma. Overlap is handled by the two chords. -/
theorem kopylovPathLemmaNine_of_separated
    (separated : ∀ (G : Graph n), G.IsTwoConnected →
      ∀ {d : Nat} {x y : Fin n} (P : G.SimplePath d x y), 8 ≤ d →
        9 ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y →
        ¬ P.HasCrossingChords → G.HasLongCycle) : KopylovPathLemmaNine n := by
  classical
  intro G hconn d x y P hd _ hsum _
  by_cases h : P.HasCrossingChords
  · exact G.longCycle_of_overlapping_endpoint_neighbours P hd hsum h
  · exact separated G hconn P hd hsum h

/-- When the endpoint neighbourhoods lie in order, a chain of detours
connects two disjoint paths. Each endpoint cap contains all of its
neighbours on the original path. -/
private theorem Graph.cycleAtLeast_of_separated_endpoint_neighbours {G : Graph n} {x y : Fin n}
    (hconn : G.IsTwoConnected) (P : G.SimplePath d x y) (hd : 0 < d)
    (hsum : k ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y)
    (hsep : ¬ P.HasCrossingChords) : G.HasCycleAtLeast k := by
  let first : Fin d := ⟨0, by omega⟩
  have hfirst := P.consecutive first
  change G.Adj (P.vertex ⟨0, _⟩) (P.vertex first.succ) at hfirst
  rw [P.first] at hfirst
  let pred : Fin d := ⟨d - 1, by omega⟩
  have hpred := P.consecutive pred
  have hl : pred.succ = Fin.last d := Fin.ext (by change d - 1 + 1 = d; omega)
  rw [hl, P.last] at hpred
  obtain ⟨r, hxr, hxmax⟩ := exists_last_index (fun t => G.Adj x (P.vertex t))
    ⟨first.succ, hfirst⟩
  obtain ⟨s, hys, hymin⟩ := exists_first_index (fun t => G.Adj y (P.vertex t))
    ⟨pred.castSucc, G.symmetric hpred⟩
  have hr : 0 < r.val := by
    have h := hxmax first.succ hfirst
    change 1 ≤ r.val at h
    omega
  have hs : s.val < d := by
    have h := hymin pred.castSucc (G.symmetric hpred)
    change s.val ≤ d - 1 at h
    omega
  have hrs : r.val ≤ s.val := by
    apply Nat.le_of_not_lt
    intro h
    let i : Fin d := ⟨r.val - 1, by have := r.isLt; omega⟩
    let j : Fin d := ⟨s.val, hs⟩
    have hi : i.succ = r := Fin.ext (by change r.val - 1 + 1 = r.val; omega)
    have hj : j.castSucc = s := Fin.ext rfl
    exact hsep ⟨i, j, by change s.val ≤ r.val - 1; omega, hi ▸ hxr, hj ▸ hys⟩
  obtain ⟨root, near, far, hnear, hfar, ⟨rails⟩⟩ := P.bridge_rails hconn r s hr hrs hs
  exact Graph.SimplePath.close_bridge_rails rails hnear hfar hxr hys hxmax hymin hsum

/-- A path gives a cycle up to the smaller of its order and the sum of
its endpoint degrees along the path. -/
theorem Graph.cycleAtLeast_of_path_endpoint_degrees {G : Graph n} {x y : Fin n}
    (connected : G.IsTwoConnected) (P : G.SimplePath d x y) (positive : 0 < d)
    (pathOrder : k ≤ d + 1)
    (degreeSum : k ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y) :
    G.HasCycleAtLeast k := by
  classical
  by_cases crossing : P.HasCrossingChords
  · exact G.cycleAtLeast_of_overlapping_endpoint_neighbours P pathOrder degreeSum crossing
  · exact G.cycleAtLeast_of_separated_endpoint_neighbours connected P positive degreeSum crossing

theorem Graph.longCycle_of_separated_endpoint_neighbours {G : Graph n} {x y : Fin n}
    (hconn : G.IsTwoConnected) (P : G.SimplePath d x y) (hd : 8 ≤ d)
    (hsum : 9 ≤ G.degreeIn P.vertexList x + G.degreeIn P.vertexList y)
    (hsep : ¬ P.HasCrossingChords) : G.HasLongCycle :=
  G.cycleAtLeast_of_separated_endpoint_neighbours hconn P (by omega) hsum hsep

theorem kopylovPathLemmaNine (n : Nat) : KopylovPathLemmaNine n := by
  apply kopylovPathLemmaNine_of_separated
  intro G hconn d x y P hd hsum hsep
  exact G.longCycle_of_separated_endpoint_neighbours hconn P hd hsum hsep

theorem kopylovPathLemmaNine_order_nine : KopylovPathLemmaNine 9 := by
  intro G _ d x y P h₈ hlo hhi
  have h := P.order_le
  omega

private def Graph.NonadjacentEnds (G : Graph n) (X Y : List (Fin n)) (x y : Fin n) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ x ≠ y ∧ ¬ G.Adj x y

private theorem Graph.exists_longest_nonadjacent_path {G : Graph n} {X Y : List (Fin n)}
    (hsat : G.IsLongCycleSaturated) (hne : ∃ x y, G.NonadjacentEnds X Y x y) :
    ∃ d x y, ∃ _P : G.SimplePath d x y, G.NonadjacentEnds X Y x y ∧ 8 ≤ d ∧
      ∀ l u v, G.SimplePath l u v → G.NonadjacentEnds X Y u v → l ≤ d := by
  obtain ⟨x, y, hx⟩ := hne
  obtain ⟨l, hl, ⟨P⟩⟩ := hsat x y hx.2.2.1 hx.2.2.2
  let p (s : Nat) := ∃ u v, Nonempty (G.SimplePath s u v) ∧ G.NonadjacentEnds X Y u v
  obtain ⟨d, hd, hmax⟩ := exists_maximal_nat_of_bound p n ⟨l, x, y, ⟨P⟩, hx⟩ (by
    intro s hs
    obtain ⟨u, v, ⟨Q⟩, _⟩ := hs
    exact Nat.le_trans (Nat.le_add_right _ _) Q.order_le)
  obtain ⟨a, b, ⟨Q⟩, hab⟩ := hd
  exact ⟨d, a, b, Q, hab, Nat.le_trans hl (hmax _ ⟨x, y, ⟨P⟩, hx⟩),
    fun s u v R hR => hmax s ⟨u, v, ⟨R⟩, hR⟩⟩

private theorem Graph.degree_at_end_of_longest_nonadjacent_path {G : Graph n}
    {X Y : List (Fin n)} {a b : Fin n} (P : G.SimplePath d a b)
    (h₈ : 8 ≤ d) (hn : Y.Nodup) (havoid : ¬ G.HasLongCycle)
    (ha : a ∈ X)
    (hmax : ∀ l u v, G.SimplePath l u v → G.NonadjacentEnds X Y u v → l ≤ d) :
    G.degreeIn Y b ≤ G.degreeIn P.vertexList b := by
  classical
  let neighbours := Y.filter fun z => decide (G.Adj b z)
  have hn' : neighbours.Nodup := hn.filter _
  unfold Graph.degreeIn
  simp only [List.countP_eq_length_filter]
  apply hn'.length_le_of_subset
  intro z hz
  obtain ⟨hzY, hedge⟩ := List.mem_filter.mp hz
  have hbz := of_decide_eq_true hedge
  refine List.mem_filter.mpr ⟨?_, hedge⟩
  apply Classical.byContradiction
  intro hzP
  have hfresh (i : Fin (d + 1)) : P.vertex i ≠ z := fun he =>
    hzP ((P.mem_vertexList z).mpr ⟨i, he⟩)
  let Q := P.snoc z hfresh hbz
  by_cases hza : G.Adj z a
  · exact havoid (G.longCycle_of_closed_path Q (by omega) hza)
  · have han : a ≠ z := fun h => hfresh 0 (P.first.trans h)
    have hm := hmax _ a z Q ⟨ha, hzY, han, fun h => hza (G.symmetric h)⟩
    omega

private theorem Graph.degrees_on_longest_nonadjacent_path {G : Graph n}
    {X Y : List (Fin n)} {a b : Fin n} (P : G.SimplePath d a b)
    (h₈ : 8 ≤ d) (hX : X.Nodup) (hY : Y.Nodup) (havoid : ¬ G.HasLongCycle)
    (hend : G.NonadjacentEnds X Y a b)
    (hmax : ∀ l u v, G.SimplePath l u v → G.NonadjacentEnds X Y u v → l ≤ d) :
    G.degreeIn X a + G.degreeIn Y b ≤ G.degreeIn P.vertexList a + G.degreeIn P.vertexList b := by
  have hB := G.degree_at_end_of_longest_nonadjacent_path P h₈ hY havoid hend.1 hmax
  have hA := G.degree_at_end_of_longest_nonadjacent_path P.reverse h₈ hX havoid hend.2.1
    (fun l u v R h => hmax l v u R.reverse ⟨h.2.1, h.1, h.2.2.1.symm,
      fun he => h.2.2.2 (G.symmetric he)⟩)
  have hsub : P.reverse.vertexList ⊆ P.vertexList := by
    intro v hv
    obtain ⟨i, hi⟩ := (P.reverse.mem_vertexList v).mp hv
    exact (P.mem_vertexList v).mpr ⟨i.rev, hi⟩
  exact Nat.add_le_add
    (Nat.le_trans hA (G.degreeIn_le_of_subset P.reverse.vertexList_nodup hsub a)) hB

private theorem Graph.longCycle_of_dense_nonadjacent_endpoints {G : Graph n}
    (pathLemma : KopylovPathLemmaNine n) (hconn : G.IsTwoConnected)
    (hsat : G.IsLongCycleSaturated) {X Y : List (Fin n)} (hX : X.Nodup) (hY : Y.Nodup)
    (hne : ∃ x y, G.NonadjacentEnds X Y x y)
    (hdense : ∀ x y, G.NonadjacentEnds X Y x y → 9 ≤ G.degreeIn X x + G.degreeIn Y y) :
    G.HasLongCycle := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨d, a, b, P, hend, h₈, hmax⟩ := G.exists_longest_nonadjacent_path hsat hne
  have hsum := Nat.le_trans (hdense a b hend)
    (G.degrees_on_longest_nonadjacent_path P h₈ hX hY hno hend hmax)
  by_cases h : d < G.degreeIn P.vertexList a + G.degreeIn P.vertexList b
  · exact hno (G.longCycle_of_path_endpoint_degree_sum_gt P h₈ h)
  · exact hno (pathLemma G hconn P h₈ hsum (by omega))

private theorem Graph.degreeIn_eq_length_of_adj (G : Graph n) (X : List (Fin n)) (x : Fin n)
    (h : ∀ y ∈ X, G.Adj x y) : G.degreeIn X x = X.length := by
  classical
  exact List.countP_eq_length.mpr fun y hy => decide_eq_true (h y hy)

private theorem Graph.degreeIn_clique (G : Graph n) {xs : List (Fin n)} {x : Fin n}
    (hx : x ∈ xs) (hn : xs.Nodup) (hclique : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    G.degreeIn xs x = xs.length - 1 := by
  classical
  have h := (List.perm_cons_erase hx).countP_eq (fun y => decide (G.Adj x y))
  simp only [List.countP_cons, decide_eq_true_eq, G.loopless x, ite_false] at h
  change G.degreeIn xs x = G.degreeIn (xs.erase x) x at h
  rw [h, G.degreeIn_eq_length_of_adj, List.length_erase_of_mem hx]
  intro y hy
  exact hclique x hx y (hn.mem_erase_iff.mp hy).2 (hn.mem_erase_iff.mp hy).1.symm

private theorem Graph.min_degree_two_of_twoConnected {G : Graph n} (hconn : G.IsTwoConnected) :
    ∀ x, 2 ≤ G.degreeIn (List.finRange n) x := by
  classical
  intro x
  have hn := hconn.1
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  have hab : a₀ ≠ a₁ := fun h => by
    have e : 0 = 1 := congrArg Fin.val h
    omega
  have exists_other : ∃ t : Fin n, x ≠ t := by
    by_cases h : x = a₀
    · exact ⟨a₁, h ▸ hab⟩
    · exact ⟨a₀, h⟩
  have pick (removed : Fin n) (hx : x ≠ removed) :
      ∃ z : Fin n, z ≠ removed ∧ G.Adj x z := by
    have hex : ∃ y : Fin n, y ≠ x ∧ y ≠ removed := by
      apply Classical.byContradiction
      intro h
      have subset : List.finRange n ⊆ [x, removed] := by
        intro y _
        by_cases he : y = x
        · simp [he]
        · have he' : y = removed := Classical.byContradiction (fun hr => h ⟨y, he, hr⟩)
          simp [he']
      have hsize := (List.nodup_finRange n).length_le_of_subset subset
      simp only [List.length_finRange, List.length_cons, List.length_nil] at hsize
      omega
    obtain ⟨y, hyx, hyr⟩ := hex
    obtain ⟨d, path, hpath⟩ := hconn.2 removed x y hx hyr
    cases d with
    | zero => exact False.elim (hyx (path.last.symm.trans path.first))
    | succ d =>
      let i : Fin (d + 1) := ⟨0, by omega⟩
      have hstep := path.consecutive i
      change G.Adj (path.vertex ⟨0, by omega⟩) (path.vertex i.succ) at hstep
      rw [path.first] at hstep
      exact ⟨path.vertex i.succ, hpath _, hstep⟩
  obtain ⟨t, ht⟩ := exists_other
  obtain ⟨u, _, hu⟩ := pick t ht
  obtain ⟨v, hv, he⟩ := pick u (fun h => G.loopless x (h ▸ hu))
  have hd := G.degreeIn_le_of_subset
    (show [u, v].Nodup by simp [hv.symm]) (show [u, v] ⊆ List.finRange n from fun _ _ => List.mem_finRange _) x
  simpa [Graph.degreeIn, hu, he] using hd

private theorem Graph.twoConnected_of_edge_subset {G H : Graph n}
    (h : ∀ x y, G.Adj x y → H.Adj x y) (hconn : G.IsTwoConnected) : H.IsTwoConnected := by
  refine ⟨hconn.1, ?_⟩
  intro r x y hx hy
  obtain ⟨d, P, hav⟩ := hconn.2 r x y hx hy
  exact ⟨d, ⟨P.vertex, P.injective, P.first, P.last, fun i => h _ _ (P.consecutive i)⟩, hav⟩

/-- With a nonempty 4-core, the longest-path argument leaves only a clique of
order six or seven and a deletion budget of three or two edges per vertex. -/
theorem Graph.nonempty_fourCore_bound {G : Graph n} (pathLemma : KopylovPathLemmaNine n)
    (hconn : G.IsTwoConnected) (hsat : G.IsLongCycleSaturated) (havoid : ¬ G.HasLongCycle)
    (core : G.DegreeCore 4 (List.finRange n)) (hne : core.vertices ≠ []) (hn : 9 ≤ n) :
    G.edgeCount ≤ max (3 * n - 3) (2 * n + 7) := by
  classical
  let X := core.vertices
  let r := X.length
  have hclique : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    apply Classical.byContradiction
    intro hno
    exact havoid (G.longCycle_of_dense_nonadjacent_endpoints pathLemma hconn hsat
      core.nodup core.nodup ⟨u, v, hu, hv, huv, hno⟩ (by
        intro x y h
        have hx := core.min_degree x h.1
        have hy := core.min_degree y h.2.1
        omega))
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil X hne
  have hr₆ : 6 ≤ r := by
    have hd : 4 < G.degreeIn X a := core.min_degree a ha
    have hle : G.degreeIn X a ≤ r - 1 := G.degreeIn_le_pred_length ha
    omega
  have hr₈ : r ≤ 8 := by
    apply Nat.le_of_not_lt
    intro h
    have hc := G.containsC9_of_clique_list X core.nodup (by omega)
      (fun u hu v hv he => hclique u hu v hv he)
    obtain ⟨cycle, hi, hd⟩ := hc
    exact havoid ⟨9, by decide, cycle, hi, hd⟩
  obtain ⟨smaller⟩ := G.exists_degreeCore (9 - r) (List.finRange n) (List.nodup_finRange n)
  have hX : X ⊆ smaller.vertices :=
    smaller.keeps X core.nodup core.subset (fun u hu => by
      have hd : 4 < G.degreeIn X u := core.min_degree u hu
      omega)
  have hY : smaller.vertices ⊆ X := by
    intro u hu
    apply Classical.byContradiction
    intro hnot
    have hbad : ∃ a b, G.NonadjacentEnds X smaller.vertices a b := by
      apply Classical.byContradiction
      intro hnone
      have hmin : ∀ v ∈ smaller.vertices, 4 < G.degreeIn smaller.vertices v := by
        intro v hv
        have hle : G.degreeIn X v ≤ G.degreeIn smaller.vertices v :=
          G.degreeIn_le_of_subset core.nodup hX v
        by_cases hvX : v ∈ X
        · have h : 4 < G.degreeIn X v := core.min_degree v hvX
          omega
        · have all : ∀ y ∈ X, G.Adj v y := by
            intro y hy
            apply Classical.byContradiction
            intro hyv
            exact hnone ⟨y, v, hy, hv, fun h => hvX (h ▸ hy), fun h => hyv (G.symmetric h)⟩
          have h : G.degreeIn X v = r := G.degreeIn_eq_length_of_adj X v all
          omega
      exact hnot (core.keeps _ smaller.nodup smaller.subset hmin hu)
    exact havoid (G.longCycle_of_dense_nonadjacent_endpoints pathLemma hconn hsat
      core.nodup smaller.nodup hbad (by
        intro x y h
        have hd : G.degreeIn X x = r - 1 := G.degreeIn_clique h.1 core.nodup hclique
        have hh := smaller.min_degree y h.2.1
        change 9 ≤ G.degreeIn X x + G.degreeIn smaller.vertices y
        omega))
  have hr₇ : r ≤ 7 := by
    apply Nat.le_of_not_lt
    intro eight
    have ht : 9 - r = 1 := by omega
    have hall : List.finRange n ⊆ X := by
      intro u hu
      apply hY
      apply smaller.keeps _ (List.nodup_finRange _) (fun _ h => h) _ hu
      intro v _
      rw [ht]
      exact G.min_degree_two_of_twoConnected hconn v
    have hc := (List.nodup_finRange n).length_le_of_subset hall
    simp only [List.length_finRange] at hc
    omega
  have hperm := (List.perm_ext_iff_of_nodup core.nodup smaller.nodup).mpr
    (fun u => ⟨fun h => hX h, fun h => hY h⟩)
  have hlength := hperm.length_eq.symm
  have heq := G.edgeCountIn_perm hperm.symm
  have bound := smaller.budget
  rw [G.edgeCountIn_finRange, List.length_finRange, heq, hlength] at bound
  change G.edgeCount ≤ G.edgeCountIn X + (9 - r) * (n - r) at bound
  have hcount : G.edgeCountIn X ≤ deletionBudget 7 r := by
    have all_lists (T : List (Fin n)) : T.length ≤ 8 →
        G.edgeCountIn T ≤ deletionBudget 7 T.length := by
      induction T with
      | nil => simp [Graph.edgeCountIn, deletionBudget]
      | cons a rest ih =>
        intro ht
        have h : rest.length ≤ 7 := by simpa using ht
        have hdeg : G.degreeIn rest a ≤ rest.length := by
          classical
          exact List.countP_le_length
        have hrest := ih (by omega)
        simp only [Graph.edgeCountIn, List.length_cons, deletionBudget, Nat.min_eq_right h]
        omega
    exact all_lists X hr₈
  have cases : r = 6 ∨ r = 7 := by omega
  rcases cases with h | h
  · rw [h] at hcount bound
    have hc : deletionBudget 7 6 = 15 := by decide
    rw [hc] at hcount
    exact Nat.le_trans (show G.edgeCount ≤ 3 * n - 3 by omega) (Nat.le_max_left _ _)
  · rw [h] at hcount bound
    have hc : deletionBudget 7 7 = 21 := by decide
    rw [hc] at hcount
    exact Nat.le_trans (show G.edgeCount ≤ 2 * n + 7 by omega) (Nat.le_max_right _ _)

/-- The edge bound of Kopylov for forbidden cycles of length at least nine,
reduced to the instance of the path-endpoint lemma at this length. -/
theorem Graph.kopylov_nine_of_path_lemma {G : Graph n}
    (pathLemma : KopylovPathLemmaNine n) (hn : 9 ≤ n)
    (hconn : G.IsTwoConnected) (havoid : ¬ G.HasLongCycle) :
    G.edgeCount ≤ 4 * n - 10 := by
  obtain ⟨H, hsub, hno, hsat⟩ := G.exists_longCycleSaturated_superset havoid
  have hconnH := Graph.twoConnected_of_edge_subset hsub hconn
  obtain ⟨core⟩ := H.exists_degreeCore 4 (List.finRange n) (List.nodup_finRange n)
  apply Nat.le_trans (Graph.edgeCount_le_of_edge_subset hsub)
  by_cases he : core.vertices = []
  · exact core.edgeCount_le_of_empty he (by omega)
  · apply Nat.le_trans (H.nonempty_fourCore_bound pathLemma hconnH hsat hno core he hn)
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- The stability threshold forces empty 4-core in every saturated supergraph. -/
theorem Graph.fourCore_empty_above_stability_threshold {G : Graph n}
    (pathLemma : KopylovPathLemmaNine n) (hn : 10 ≤ n)
    (hconn : G.IsTwoConnected) (havoid : ¬ G.HasLongCycle) (hsat : G.IsLongCycleSaturated)
    (hdense : 3 * n - 3 < G.edgeCount)
    (core : G.DegreeCore 4 (List.finRange n)) : core.vertices = [] := by
  apply Classical.byContradiction
  intro h
  have hbound := G.nonempty_fourCore_bound pathLemma hconn hsat havoid core h (by omega)
  have ht : max (3 * n - 3) (2 * n + 7) ≤ 3 * n - 3 := Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩
  omega

theorem Graph.kopylov_order_nine {G : Graph 9} (hconn : G.IsTwoConnected)
    (havoid : ¬ G.HasLongCycle) : G.edgeCount ≤ 26 :=
  Graph.kopylov_nine_of_path_lemma kopylovPathLemmaNine_order_nine (by decide) hconn havoid

theorem Graph.kopylov_nine {G : Graph n} (hn : 9 ≤ n)
    (hconn : G.IsTwoConnected) (havoid : ¬ G.HasLongCycle) :
    G.edgeCount ≤ 4 * n - 10 :=
  Graph.kopylov_nine_of_path_lemma (kopylovPathLemmaNine n) hn hconn havoid

theorem Graph.path_to_set_avoiding {G : Graph n} (hconn : G.IsTwoConnected)
    (S : Fin n → Prop) {x y w : Fin n} (hx : x ≠ w) (hy : y ≠ w) (hS : S y) :
    ∃ e b, ∃ Q : G.SimplePath e x b, S b ∧ (∀ i, Q.vertex i ≠ w) ∧
      ∀ i, i.val < e → ¬ S (Q.vertex i) := by
  obtain ⟨d, P, havoids⟩ := hconn.2 w x y hx hy
  obtain ⟨i, hi, hfirst⟩ := exists_first_index (fun i => S (P.vertex i))
    ⟨Fin.last d, P.last.symm ▸ hS⟩
  let Q := (P.segment 0 i (Nat.zero_le _)).reframe P.first rfl
  refine ⟨i.val, P.vertex i, Q, hi, ?_, ?_⟩
  · intro j
    simpa only [Q, Graph.SimplePath.reframe, Graph.SimplePath.segment, Fin.val_zero, Nat.zero_add]
      using havoids ⟨j.val, by have := j.isLt; omega⟩
  · intro j hj
    intro hm
    let k : Fin (d + 1) := ⟨j.val, by have := j.isLt; omega⟩
    have hmk : S (P.vertex k) := by
      simpa only [Q, Graph.SimplePath.reframe, Graph.SimplePath.segment, Fin.val_zero, Nat.zero_add]
        using hm
    have hle := hfirst k hmk
    change i.val ≤ j.val at hle
    omega

/-- The endpoint argument at minimum degree four produces an eight-cycle
when the graph has at least nine vertices and has no longer cycle. -/
theorem Graph.eightCycle_of_minDegreeFour {G : Graph n} (hn : 9 ≤ n) (hc : G.IsTwoConnected)
    (hmin : ∀ x, 4 ≤ G.degreeIn (List.finRange n) x) (hno : ¬ G.HasLongCycle) :
    ∃ c : Fin 8 → Fin n, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (cycleStep i 1)) := by
  classical
  let admits (d : Nat) := ∃ x y : Fin n, Nonempty (G.SimplePath d x y)
  let zero : Fin n := ⟨0, by omega⟩
  obtain ⟨d, ⟨x, y, ⟨P⟩⟩, hmax⟩ := exists_maximal_nat_of_bound admits n
    ⟨0, zero, zero, ⟨Graph.SimplePath.single G zero⟩⟩ (by
      rintro d ⟨u, v, ⟨R⟩⟩
      have := R.order_le
      omega)
  have hend {a b : Fin n} (Q : G.SimplePath d a b) :
      4 ≤ G.degreeIn Q.vertexList b := by
    have cover : ((List.finRange n).filter (fun z => decide (G.Adj b z))) ⊆ Q.vertexList := by
      intro z hz
      have ha := of_decide_eq_true (List.mem_filter.mp hz).2
      apply Classical.byContradiction
      intro hf
      let R := Q.snoc z (fun i hi => hf ((Q.mem_vertexList z).mpr ⟨i, hi⟩)) ha
      have h := hmax (d + 1) ⟨a, z, ⟨R⟩⟩
      omega
    have hle := G.degreeIn_le_of_subset
      (show ((List.finRange n).filter (fun z => decide (G.Adj b z))).Nodup from (List.nodup_finRange _).filter _)
      cover b
    have he : G.degreeIn ((List.finRange n).filter fun z => decide (G.Adj b z)) b =
        G.degreeIn (List.finRange n) b := by
      unfold Graph.degreeIn
      simp only [List.countP_eq_length_filter]
      congr 1
      apply List.filter_eq_self.mpr
      intro z hz
      exact (List.mem_filter.mp hz).2
    exact Nat.le_trans (hmin b) (he ▸ hle)
  have hdy := hend P
  have hdx' := hend P.reverse
  have hsub : P.reverse.vertexList ⊆ P.vertexList := fun _ hz => P.mem_reverse_iff.mp hz
  have hdx := Nat.le_trans hdx' (G.degreeIn_le_of_subset P.reverse.vertexList_nodup hsub x)
  have hd : 0 < d := by
    have hb := P.degree_le_length_of_cover P (show x ∈ P.vertexList from
      (P.mem_vertexList x).mpr ⟨0, P.first⟩) (fun u hu _ => hu)
    omega
  have hlarge : G.HasCycleAtLeast 8 := by
    by_cases hd₇ : 7 ≤ d
    · by_cases hcross : P.HasCrossingChords
      · exact G.cycleAtLeast_of_overlapping_endpoint_neighbours P (by omega) (by omega) hcross
      · exact G.cycleAtLeast_of_separated_endpoint_neighbours hc P hd (by omega) hcross
    obtain ⟨cycle, hinj, hadj, _⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P (by omega)
    let b : VertexSubset n := ⟨d + 1, cycle, hinj⟩
    obtain ⟨outside, _, hdisj⟩ := b.choose_outside (k := 1) (by change d + 1 + 1 ≤ n; omega)
    let u := outside 0
    let one : Fin (d + 1) := ⟨1, by omega⟩
    have h01 : cycle 0 ≠ cycle one := fun he => by
      have h := congrArg Fin.val (hinj he)
      change 0 = 1 at h
      omega
    let S (v : Fin n) := ∃ i, cycle i = v
    obtain ⟨e, v, Q, ⟨t, rfl⟩, _, hins⟩ := G.path_to_set_avoiding hc S
      (fun h : u = cycle one => hdisj one 0 h.symm) h01 ⟨0, rfl⟩
    have he : 0 < e := Q.length_positive (fun eq => hdisj t 0 eq.symm)
    let prev : Fin e := ⟨e - 1, by omega⟩
    let w := Q.vertex prev.castSucc
    have havoids : ¬ S w := hins prev.castSucc (by change e - 1 < e; omega)
    have ht : prev.succ = Fin.last e := Fin.ext (by change e - 1 + 1 = e; omega)
    have hedge : G.Adj w (cycle t) := by simpa only [w, ht, Q.last] using Q.consecutive prev
    let rot (i : Fin (d + 1)) := cycle (cycleStep t i.val)
    have hfirst : rot 0 = cycle t := by
      apply congrArg cycle
      exact Fin.ext (Nat.mod_eq_of_lt t.isLt)
    let L : G.SimplePath d (cycle t) (rot (Fin.last d)) :=
      ⟨rot, hinj.comp (cycleRotation_injective t), hfirst, rfl, fun i => by
        change G.Adj (cycle (cycleStep t i.val)) (cycle (cycleStep t (i.val + 1)))
        rw [← cycleStep_add]
        exact hadj _⟩
    let M := L.reverse.snoc w (fun i h => havoids ⟨cycleStep t (i.rev.val), h⟩) (G.symmetric hedge)
    have bad := hmax (d + 1) ⟨_, _, ⟨M⟩⟩
    omega
  obtain ⟨length, hlo, c, hi, he⟩ := hlarge
  have hlength : length = 8 := by
    apply Classical.byContradiction
    intro hn
    exact hno ⟨length, by omega, c, hi, he⟩
  subst length
  exact ⟨c, hi, he⟩

/-- An oriented segment of a cycle, with length smaller than the cycle. -/
def Graph.path_along_cycle {G : Graph n} (cycle : Fin m → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (a : Fin m) (hl : l < m) :
    G.SimplePath l (cycle a) (cycle (cycleStep a l)) := by
  let idx (i : Fin (l + 1)) := cycleStep a i.val
  have hi : Function.Injective idx := fun u v h =>
    Fin.ext (congrArg (fun i : Fin m => i.val) (cycleRotation_injective a
      (show cycleStep a (⟨u.val, by have := u.isLt; omega⟩ : Fin m).val =
        cycleStep a (⟨v.val, by have := v.isLt; omega⟩ : Fin m).val from h)))
  refine ⟨cycle ∘ idx, hinj.comp hi, ?_, rfl, ?_⟩
  · exact congrArg cycle (Fin.ext (Nat.mod_eq_of_lt a.isLt))
  · intro i
    change G.Adj (cycle (cycleStep a i.val)) (cycle (cycleStep a (i.val + 1)))
    rw [← cycleStep_add]
    exact edges _

/-- An ear of a longest cycle is at most as long as the oriented arc
it replaces. -/
theorem Graph.longestCycle_ear_bound {G : Graph n} (cycle : Fin m → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hmax : ¬ G.HasCycleAtLeast (m + 1)) (a : Fin m) (gap : Nat)
    (hgap : 0 < gap) (hsmall : gap < m) {l : Nat} (hl : 0 < l)
    (P : G.SimplePath l (cycle a) (cycle (cycleStep a gap)))
    (hfresh : ∀ i, 0 < i.val → i.val < l → ∀ j, P.vertex i ≠ cycle j) :
    l ≤ gap := by
  let b := cycleStep a gap
  have turn : gap + (m - gap) = m := by omega
  have hrot : cycleStep b (m - gap) = a := by
    simp only [b, cycleStep_add, turn, cycleStep_period]
  let Q := (G.path_along_cycle cycle hinj edges b (l := m - gap) (by omega)).reframe
    rfl (congrArg cycle hrot)
  have hdis (i : Fin (l + 1)) (j : Fin (m - gap + 1))
      (hi : i.val < l) (hj : j.val < m - gap) : P.vertex i ≠ Q.vertex j := by
    intro he
    by_cases hz : i.val = 0
    · have i0 : i = 0 := Fin.ext hz
      rw [i0] at he
      have he' := P.first.symm.trans he
      have ht := congrArg Fin.val (Q.injective (he'.symm.trans Q.last.symm))
      change j.val = m - gap at ht
      omega
    · exact hfresh i (by omega) hi (cycleStep b j.val) he
  obtain ⟨vertices, hvertices, hcycle⟩ := G.cycle_of_two_paths P Q hl (by omega) hdis
  apply Classical.byContradiction
  intro h
  exact hmax ⟨l + (m - gap), by omega, vertices, hvertices, hcycle⟩

/-- An ear on an eight-cycle cannot be longer than the oriented arc
between its endpoints. Joining it to the complementary arc would be long. -/
theorem Graph.eightCycle_ear_bound {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {a b : Fin 8} (hne : a ≠ b) {l : Nat} (hl : 0 < l)
    (P : G.SimplePath l (cycle a) (cycle b))
    (hfresh : ∀ i, 0 < i.val → i.val < l → ∀ j, P.vertex i ≠ cycle j) :
    l ≤ (b.val + 8 - a.val) % 8 := by
  let d := (b.val + 8 - a.val) % 8
  have table (i j : Fin 8) :
      i ≠ j → let gap := (j.val + 8 - i.val) % 8
        0 < gap ∧ gap < 8 ∧ cycleStep j (8 - gap) = i := by
    have check : ∀ i j : Fin 8, i ≠ j → let gap := (j.val + 8 - i.val) % 8
          0 < gap ∧ gap < 8 ∧ cycleStep j (8 - gap) = i := by decide
    exact check i j
  obtain ⟨hd₀, hd₈, hrot⟩ := table a b hne
  change 0 < d at hd₀
  change d < 8 at hd₈
  have hab : cycleStep a d = b := by
    have checks : ∀ i j : Fin 8, cycleStep i ((j.val + 8 - i.val) % 8) = j := by decide
    exact checks a b
  have hmax : ¬ G.HasCycleAtLeast (8 + 1) := hno
  exact G.longestCycle_ear_bound cycle hinj edges hmax a d hd₀ hd₈ hl
    (P.reframe rfl (congrArg cycle hab.symm)) hfresh

theorem Graph.attach_exterior_path {G : Graph n} (cycle : Fin m → Fin n)
    (hinj : Function.Injective cycle) {a b : Fin m} (hne : a ≠ b)
    {u v : Fin n} (P : G.SimplePath d u v) (hout : ∀ i j, P.vertex i ≠ cycle j)
    (ha : G.Adj (cycle a) u) (hb : G.Adj v (cycle b)) :
    ∃ E : G.SimplePath (d + 2) (cycle a) (cycle b),
      ∀ i, 0 < i.val → i.val < d + 2 → ∀ j, E.vertex i ≠ cycle j := by
  let Q := P.reverse.snoc (cycle a) (fun i => hout i.rev a) (G.symmetric ha)
  have hbFresh (i : Fin (d + 2)) : Q.reverse.vertex i ≠ cycle b := by
    change Q.vertex i.rev ≠ cycle b
    induction i.rev using Fin.lastCases with
    | last =>
      rw [Q.last]
      exact fun h => hne (hinj h)
    | cast j =>
      change Fin.lastCases (cycle a) P.reverse.vertex j.castSucc ≠ cycle b
      rw [Fin.lastCases_castSucc]
      exact hout j.rev b
  let E := Q.reverse.snoc (cycle b) hbFresh hb
  refine ⟨E, ?_⟩
  intro k hk₀ hkd j
  change Fin.lastCases (cycle b) Q.reverse.vertex k ≠ cycle j
  induction k using Fin.lastCases with
  | last =>
    change d + 1 + 1 < d + 2 at hkd
    omega
  | cast k =>
    rw [Fin.lastCases_castSucc]
    change Q.vertex k.rev ≠ cycle j
    have hlt : k.rev.val < d + 1 := by
      have hval := k.isLt
      change 0 < k.val at hk₀
      rw [Fin.val_rev]
      omega
    let t : Fin (d + 1) := ⟨k.rev.val, hlt⟩
    have heq : k.rev = t.castSucc := Fin.ext rfl
    rw [heq]
    change Fin.lastCases (cycle a) P.reverse.vertex t.castSucc ≠ cycle j
    rw [Fin.lastCases_castSucc]
    exact hout t.rev j

/-- Attach the two ends of an exterior path and apply the ear bound. -/
theorem Graph.eightCycle_outside_path_bound {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {a b : Fin 8} (hne : a ≠ b)
    {u v : Fin n} (P : G.SimplePath d u v) (hout : ∀ i j, P.vertex i ≠ cycle j)
    (ha : G.Adj (cycle a) u) (hb : G.Adj v (cycle b)) :
    d + 2 ≤ (b.val + 8 - a.val) % 8 := by
  obtain ⟨E, hE⟩ := G.attach_exterior_path cycle hinj hne P hout ha hb
  exact G.eightCycle_ear_bound cycle hinj edges hno hne (by omega) E hE

private def cycleGapEight (a b : Fin 8) : Nat := (b.val + 8 - a.val) % 8

private theorem Graph.eightCycle_outside_path_gaps {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {u v : Fin n}
    (P : G.SimplePath d u v) (hout : ∀ i j, P.vertex i ≠ cycle j)
    {a b : Fin 8} (hne : a ≠ b) (ha : G.Adj u (cycle a)) (hb : G.Adj v (cycle b)) :
    d + 2 ≤ cycleGapEight a b ∧ d + 2 ≤ cycleGapEight b a :=
  ⟨G.eightCycle_outside_path_bound cycle hinj edges hno hne P hout (G.symmetric ha) hb,
   G.eightCycle_outside_path_bound cycle hinj edges hno hne.symm P.reverse
     (fun i j => hout i.rev j) (G.symmetric hb) ha⟩

/-- A two-edge exterior path with two or more attachments at each end
can only touch the same antipodal pair at both ends. -/
theorem Graph.eightCycle_two_edge_attachments {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {u v : Fin n}
    (P : G.SimplePath 2 u v) (hout : ∀ i j, P.vertex i ≠ cycle j)
    (hu : 2 ≤ G.neighbourCountOn cycle u) (hv : 2 ≤ G.neighbourCountOn cycle v) :
    ∃ a : Fin 8, (∀ i, G.Adj u (cycle i) ↔ i = a ∨ i = cycleStep a 4) ∧
      (∀ i, G.Adj v (cycle i) ↔ i = a ∨ i = cycleStep a 4) := by
  have locations {i j : Fin 8} (hi : G.Adj u (cycle i)) (hj : G.Adj v (cycle j)) :
      j = i ∨ j = cycleStep i 4 := by
    by_cases he : i = j
    · exact Or.inl he.symm
    have check : ∀ a b : Fin 8, 4 ≤ cycleGapEight a b → 4 ≤ cycleGapEight b a →
        b = cycleStep a 4 := by decide
    obtain ⟨hab, hba⟩ := G.eightCycle_outside_path_gaps cycle hinj edges hno P hout he hi hj
    exact Or.inr (check i j hab hba)
  have involution : ∀ i : Fin 8, cycleStep (cycleStep i 4) 4 = i := by decide
  obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle u [] (by simp; omega)
  obtain ⟨b, hb, hbne⟩ := G.exists_neighbourOn_avoiding cycle v [a] (by simp; omega)
  have hb' := (locations ha hb).resolve_left (fun h => hbne (List.mem_singleton.mpr h))
  obtain ⟨c, hc, hcne⟩ := G.exists_neighbourOn_avoiding cycle v [b] (by simp; omega)
  have hc' := (locations ha hc).resolve_right (fun h => hcne (List.mem_singleton.mpr (h.trans hb'.symm)))
  subst c
  have huv : ∀ i, G.Adj u (cycle i) → i = a ∨ i = cycleStep a 4 := by
    intro i hi
    rcases locations hi hc with h | h
    · exact Or.inl h.symm
    · have he := congrArg (fun j => cycleStep j 4) h
      exact Or.inr (he.trans (involution i)).symm
  obtain ⟨p, hp, hpne⟩ := G.exists_neighbourOn_avoiding cycle u [a] (by simp; omega)
  have hp' := (huv p hp).resolve_left (fun h => hpne (List.mem_singleton.mpr h))
  exact ⟨a, fun i => ⟨huv i, fun hi => hi.elim
      (fun h => h.symm ▸ ha) (fun h => (h.trans hp'.symm).symm ▸ hp)⟩,
    fun i => ⟨locations ha, fun hi => hi.elim
      (fun h => h.symm ▸ hc) (fun h => (h.trans hb'.symm).symm ▸ hb)⟩⟩

/-- The endpoints of a three-edge exterior path cannot attach to
distinct vertices of an eight-cycle. -/
theorem Graph.eightCycle_three_edge_attachments {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {u v : Fin n}
    (P : G.SimplePath 3 u v) (hout : ∀ i j, P.vertex i ≠ cycle j)
    {a b : Fin 8} (ha : G.Adj u (cycle a)) (hb : G.Adj v (cycle b)) :
    a = b := by
  apply Classical.byContradiction
  intro hne
  have test : ∀ i j : Fin 8, 5 ≤ cycleGapEight i j → 5 ≤ cycleGapEight j i → False := by decide
  obtain ⟨h₁, h₂⟩ := G.eightCycle_outside_path_gaps cycle hinj edges hno P hout hne ha hb
  exact test a b h₁ h₂

/-- An edge outside an eight-cycle cannot have two attachments at one
end and three at the other. The shared admissible positions number at
most two, as checked on the eight cyclic labels. -/
theorem Graph.eightCycle_outside_edge_small_attachments {G : Graph n}
    (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle)
    {u v : Fin n} (hu : ∀ i, u ≠ cycle i) (hv : ∀ i, v ≠ cycle i)
    (huv : G.Adj u v) :
    2 ≤ G.neighbourCountOn cycle u → G.neighbourCountOn cycle v ≤ 2 := by
  classical
  intro h₂
  let B := (List.finRange 8).filter (G.neighbourProfile cycle v)
  have hb : B.length = G.neighbourCountOn cycle v := by
    simp only [B, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter]
  obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle u [] (by simp; omega)
  obtain ⟨b, hb', hab⟩ := G.exists_neighbourOn_avoiding cycle u [a] (by simp; omega)
  have hne : a ≠ b := fun h => hab (List.mem_singleton.mpr h.symm)
  let allowed (i j : Fin 8) := i = j ∨ 3 ≤ cycleGapEight i j ∧ 3 ≤ cycleGapEight j i
  have hallowed (i j : Fin 8) (ha' : G.Adj u (cycle i)) (hj : j ∈ B) : allowed i j := by
    by_cases he : i = j
    · exact Or.inl he
    have hb' : G.Adj v (cycle j) := by
      simpa [Graph.neighbourProfile] using (List.mem_filter.mp hj).2
    have fresh {x y : Fin n} (h : G.Adj x y) (hx : ∀ k, x ≠ cycle k) (hy : ∀ k, y ≠ cycle k) :
        ∀ s k, (Graph.SimplePath.one h).vertex s ≠ cycle k := by
      intro s k
      induction s using Fin.cases with
      | zero => exact hx k
      | succ s =>
        have hlast : s.succ = Fin.last 1 := Fin.ext (by have := s.isLt; change s.val + 1 = 1; omega)
        rw [hlast, Graph.SimplePath.last]
        exact hy k
    exact Or.inr (G.eightCycle_outside_path_gaps cycle hinj edges hno
      (Graph.SimplePath.one huv) (fresh huv hu hv) he ha' hb')
  have test : ∀ x y : Fin 8, x ≠ y →
      ((List.finRange 8).filter fun z => decide
        ((x = z ∨ 3 ≤ cycleGapEight x z ∧ 3 ≤ cycleGapEight z x) ∧
         (y = z ∨ 3 ≤ cycleGapEight y z ∧ 3 ≤ cycleGapEight z y))).length ≤ 2 := by decide
  have hBnodup : B.Nodup := (List.nodup_finRange 8).filter _
  have hle := hBnodup.length_le_of_subset (show B ⊆ (List.finRange 8).filter
      (fun z => decide ((a = z ∨ 3 ≤ cycleGapEight a z ∧ 3 ≤ cycleGapEight z a) ∧
        (b = z ∨ 3 ≤ cycleGapEight b z ∧ 3 ≤ cycleGapEight z b))) from fun z hz =>
        List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hallowed a z ha hz, hallowed b z hb' hz⟩⟩)
  exact hb ▸ (Nat.le_trans hle (test a b hne))

private theorem Graph.outside_degree_add_bound {G : Graph n} (cycle : Fin 8 → Fin n)
    (x : Fin n) (outside : List (Fin n))
    (cover : ∀ y, G.Adj x y → (∃ i, cycle i = y) ∨ y ∈ outside) :
    G.degreeIn (List.finRange n) x ≤ G.neighbourCountOn cycle x + outside.length := by
  classical
  let rimNeighbours := (List.finRange 8).filter (G.neighbourProfile cycle x)
  let allNeighbours := (List.finRange n).filter fun y => decide (G.Adj x y)
  have hN : allNeighbours.Nodup := (List.nodup_finRange n).filter _
  have hle := hN.length_le_of_subset (show allNeighbours ⊆ rimNeighbours.map cycle ++ outside from by
    intro y hy
    have ha : G.Adj x y := of_decide_eq_true (List.mem_filter.mp hy).2
    apply List.mem_append.mpr
    rcases cover y ha with ⟨i, rfl⟩ | h
    · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_filter.mpr
        ⟨List.mem_finRange _, by simpa [Graph.neighbourProfile] using ha⟩, rfl⟩)
    · exact Or.inr h)
  simpa only [allNeighbours, rimNeighbours, Graph.degreeIn, Graph.neighbourCountOn_eq_countP,
    List.countP_eq_length_filter, List.length_append, List.length_map] using hle

private theorem Graph.outside_length_bound (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (outside : List (Fin n)) (hn : outside.Nodup) (hf : ∀ y ∈ outside, ∀ i, cycle i ≠ y) :
    8 + outside.length ≤ n := by
  let rim := (List.finRange 8).map cycle
  have hnodup : (rim ++ outside).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_finRange 8).map _ (fun _ _ h e => h (hinj e)), hn, fun x hx y hy he => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hf y hy i he⟩
  have hle := hnodup.length_le_of_subset
    (show rim ++ outside ⊆ List.finRange n from fun _ _ => List.mem_finRange _)
  simpa only [rim, List.length_append, List.length_map, List.length_finRange] using hle

theorem Graph.partition_around (cycle : Fin k → Fin n) (hinj : Function.Injective cycle) :
    ∃ outside : List (Fin n), outside.Nodup ∧
      (∀ x ∈ outside, ∀ i, x ≠ cycle i) ∧
      (∀ x, (∀ i, x ≠ cycle i) → x ∈ outside) ∧
      (List.finRange n).Perm (outside ++ (List.finRange k).map cycle) ∧ k + outside.length = n := by
  classical
  let rim := (List.finRange k).map cycle
  let outside := (List.finRange n).filter fun x => decide (∀ i, x ≠ cycle i)
  have hR : outside.Nodup := (List.nodup_finRange _).filter _
  have hm (x : Fin n) : x ∈ rim ↔ ∃ i, cycle i = x := by simp [rim, List.mem_finRange]
  have ho (x : Fin n) : x ∈ outside ↔ ∀ i, x ≠ cycle i := by simp [outside]
  have hboth : (outside ++ rim).Nodup := List.nodup_append.mpr
    ⟨hR, (List.nodup_finRange _).map _ (fun _ _ h e => h (hinj e)), fun x hx y hy e => by
      obtain ⟨i, hi⟩ := (hm y).mp hy
      exact (ho x).mp hx i (e.trans hi.symm)⟩
  have hp := (List.perm_ext_iff_of_nodup (List.nodup_finRange n) hboth).mpr (by
    intro x
    refine ⟨fun _ => ?_, fun _ => List.mem_finRange x⟩
    apply List.mem_append.mpr
    by_cases hr : x ∈ rim
    · exact Or.inr hr
    · exact Or.inl ((ho x).mpr (fun i e => hr ((hm x).mpr ⟨i, e.symm⟩))))
  have hl := hp.length_eq
  simp only [rim, List.length_append, List.length_map, List.length_finRange] at hl
  exact ⟨outside, hR, fun x hx => (ho x).mp hx, fun x => (ho x).mpr, hp, by omega⟩

theorem Graph.cycle_degree_eq_contacts (G : Graph n) (cycle : Fin m → Fin n) (u : Fin n) :
    G.degreeIn ((List.finRange m).map cycle) u = G.neighbourCountOn cycle u := by
  classical
  rw [Graph.neighbourCountOn_eq_countP]
  unfold Graph.degreeIn
  rw [List.countP_map]
  rfl

private theorem Graph.no_consecutive_rim_contacts {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {x : Fin n} (hx : ∀ i, x ≠ cycle i) (i : Fin 8)
    (ha : G.Adj x (cycle i)) : ¬ G.Adj x (cycle (cycleStep i 1)) := by
  intro hb
  have verify : ∀ i : Fin 8, i ≠ cycleStep i 1 ∧ cycleGapEight i (cycleStep i 1) = 1 := by decide
  have gap := G.eightCycle_outside_path_bound cycle hinj edges hno (verify i).1
    (Graph.SimplePath.single G x) (fun _ => hx) (G.symmetric ha) hb
  change 2 ≤ cycleGapEight i (cycleStep i 1) at gap
  rw [(verify i).2] at gap
  omega

/-- A vertex outside a longest cycle cannot have consecutive neighbours on it.
Its neighbours and their cyclic successors give disjoint subsets of the rim. -/
theorem Graph.cycle_contacts_le_half {G : Graph n} (cycle : Fin m → Fin n) (hm : 2 ≤ m)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hmax : ¬ G.HasCycleAtLeast (m + 1)) {x : Fin n} (hx : ∀ i, x ≠ cycle i) :
    G.neighbourCountOn cycle x ≤ m / 2 := by
  classical
  let good := (List.finRange m).filter (G.neighbourProfile cycle x)
  let next (i : Fin m) := cycleStep i 1
  have turn : 1 + (m - 1) = m := by omega
  have prev (i : Fin m) : cycleStep (next i) (m - 1) = i := by
    simp only [next, cycleStep_add, turn, cycleStep_period]
  have hs : Function.Injective next := fun _ _ he =>
    (prev _).symm.trans ((congrArg (fun j => cycleStep j (m - 1)) he).trans (prev _))
  have distinct (i : Fin m) : i ≠ next i := by
    have hi : (cycleStep i 0).val = i.val := by simp [cycleStep, Nat.mod_eq_of_lt i.isLt]
    intro he
    let zero : Fin m := ⟨0, by omega⟩
    let one : Fin m := ⟨1, by omega⟩
    have hz : cycleStep i zero.val = cycleStep i one.val := (Fin.ext hi).trans he
    have hz' := congrArg Fin.val (cycleRotation_injective i hz)
    change 0 = 1 at hz'
    omega
  have noConsecutive (i : Fin m) (ha : G.Adj x (cycle i)) (hb : G.Adj x (cycle (next i))) : False := by
    obtain ⟨P, fresh⟩ := G.attach_exterior_path cycle hinj (distinct i)
      (Graph.SimplePath.single G x) (fun _ => hx) (G.symmetric ha) hb
    have bound := G.longestCycle_ear_bound cycle hinj edges hmax i 1 (by decide) (by omega)
      (by decide : 0 < 0 + 2) P fresh
    omega
  have hgood : good.Nodup := (List.nodup_finRange _).filter _
  have hn : (good ++ good.map next).Nodup := List.nodup_append.mpr
    ⟨hgood, hgood.map _ (fun _ _ h e => h (hs e)), fun i hi j hj e => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      have ha : G.Adj x (cycle k) := by simpa [Graph.neighbourProfile] using (List.mem_filter.mp hk).2
      have hb : G.Adj x (cycle i) := by simpa [Graph.neighbourProfile] using (List.mem_filter.mp hi).2
      exact noConsecutive k ha (e ▸ hb)⟩
  have hcap := hn.length_le_of_subset
    (show good ++ good.map next ⊆ List.finRange m from fun i _ => List.mem_finRange i)
  have he : good.length = G.neighbourCountOn cycle x := by
    simp only [good, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter]
  simp only [List.length_append, List.length_map, List.length_finRange, he] at hcap
  omega

private theorem Graph.cycle_contacts_le_four {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {x : Fin n} (hx : ∀ i, x ≠ cycle i) :
    G.neighbourCountOn cycle x ≤ 4 :=
  G.cycle_contacts_le_half cycle (by decide) hinj edges hno hx

/-- A three-edge path outside the rim would use every exterior vertex.
Minimum degree would force all four to attach through a single cut vertex. -/
theorem Graph.eightCycle_no_outside_path_three {G : Graph n} (hn : n ≤ 12)
    (hc : G.IsTwoConnected) (hmin : ∀ x, 4 ≤ G.degreeIn (List.finRange n) x)
    (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle)
    {x y : Fin n} (P : G.SimplePath 3 x y) (hfresh : ∀ i j, P.vertex i ≠ cycle j) : False := by
  classical
  have complete (v : Fin n) (hv : ∀ j, v ≠ cycle j) : ∃ i, P.vertex i = v := by
    apply Classical.byContradiction
    intro h
    have hn' : (v :: P.vertexList).Nodup := List.nodup_cons.mpr
      ⟨fun hm => h ((P.mem_vertexList v).mp hm), P.vertexList_nodup⟩
    have hle := Graph.outside_length_bound cycle hinj (v :: P.vertexList) hn' (by
      intro w hw j
      rcases List.mem_cons.mp hw with rfl | hm
      · exact (hv j).symm
      · obtain ⟨i, rfl⟩ := (P.mem_vertexList w).mp hm
        exact (hfresh i j).symm)
    simp only [List.length_cons, Graph.SimplePath.vertexList, List.length_map, List.length_finRange] at hle
    omega
  have outsideProfile (i : Fin 4) : ∃ a, G.Adj (P.vertex i) (cycle a) := by
    let rest := P.vertexList.erase (P.vertex i)
    have hmem : P.vertex i ∈ P.vertexList := (P.mem_vertexList _).mpr ⟨i, rfl⟩
    have hlen : rest.length = 3 := by
      rw [show rest = P.vertexList.erase (P.vertex i) from rfl, List.length_erase_of_mem hmem]
      simp [Graph.SimplePath.vertexList]
    have hle := G.outside_degree_add_bound cycle (P.vertex i) rest (by
      intro v hv
      by_cases h : ∃ j, cycle j = v
      · exact Or.inl h
      · obtain ⟨k, rfl⟩ := complete v (fun j he => h ⟨j, he.symm⟩)
        exact Or.inr (P.vertexList_nodup.mem_erase_iff.mpr
          ⟨fun he => G.loopless _ (he ▸ hv), (P.mem_vertexList _).mpr ⟨k, rfl⟩⟩))
    have hlo := hmin (P.vertex i)
    rw [hlen] at hle
    obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle (P.vertex i) [] (by simp; omega)
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := outsideProfile 0
  obtain ⟨b, hb⟩ := outsideProfile (Fin.last 3)
  change G.Adj (P.vertex ⟨0, _⟩) (cycle a) at ha
  rw [P.first] at ha
  rw [P.last] at hb
  have same x' y' (Q : G.SimplePath 3 x' y') (hQ : ∀ i j, Q.vertex i ≠ cycle j)
      (hy : G.Adj y' (cycle a)) : ∀ i, G.Adj x' (cycle i) → i = a :=
    fun i hi => G.eightCycle_three_edge_attachments cycle hinj edges hno Q hQ hi hy
  have hba := same y x P.reverse (fun i j => hfresh i.rev j) ha b hb
  subst b
  have hyonly := same y x P.reverse (fun i j => hfresh i.rev j) ha
  have hxonly := same x y P hfresh hb
  have joinAll (i : Fin 4) (ht : ∀ k, G.Adj (P.vertex i) (cycle k) → k = a) :
      ∀ j, i ≠ j → G.Adj (P.vertex i) (P.vertex j) := by
    intro j hne
    apply Classical.byContradiction
    intro he
    let rest := (P.vertexList.erase (P.vertex i)).erase (P.vertex j)
    have hi : P.vertex i ∈ P.vertexList := (P.mem_vertexList _).mpr ⟨i, rfl⟩
    have hj : P.vertex j ∈ P.vertexList.erase (P.vertex i) := P.vertexList_nodup.mem_erase_iff.mpr
      ⟨fun h => hne (P.injective h.symm), (P.mem_vertexList _).mpr ⟨j, rfl⟩⟩
    have hlen : rest.length = 2 := by
      rw [show rest = (P.vertexList.erase (P.vertex i)).erase (P.vertex j) from rfl,
        List.length_erase_of_mem hj, List.length_erase_of_mem hi]
      simp [Graph.SimplePath.vertexList]
    have hle := G.outside_degree_add_bound cycle (P.vertex i) rest (by
      intro v hv
      by_cases h : ∃ k, cycle k = v
      · exact Or.inl h
      · obtain ⟨k, rfl⟩ := complete v (fun z e => h ⟨z, e.symm⟩)
        apply Or.inr
        apply (P.vertexList_nodup.sublist List.erase_sublist).mem_erase_iff.mpr
        exact ⟨fun e => he (e ▸ hv), P.vertexList_nodup.mem_erase_iff.mpr
          ⟨fun e => G.loopless _ (e ▸ hv), (P.mem_vertexList _).mpr ⟨k, rfl⟩⟩⟩)
    have hsmall := G.neighbourCountOn_le_one cycle (P.vertex i)
      (fun k l hk hl => (ht k hk).trans (ht l hl).symm)
    have hbig := hmin (P.vertex i)
    omega
  have hx : ∀ j : Fin 4, 0 ≠ j → G.Adj x (P.vertex j) := by
    have all := joinAll 0 (fun k hk => hxonly k (P.first ▸ hk))
    intro j hj
    have h := all j hj
    change G.Adj (P.vertex ⟨0, _⟩) (P.vertex j) at h
    rwa [P.first] at h
  have hy : ∀ j : Fin 4, Fin.last 3 ≠ j → G.Adj y (P.vertex j) := by
    have all := joinAll (Fin.last 3) (fun k hk => hyonly k (P.last ▸ hk))
    intro j hj
    have h := all j hj
    rwa [P.last] at h
  have interiorContacts (swap : Bool) :
      ∀ k, G.Adj (P.vertex (if swap then 1 else 2)) (cycle k) → k = a := by
    let order (p : Bool) (i : Fin 4) : Fin 4 :=
      if i.val = 0 then (if p then 1 else 2) else if i.val = 1 then 0 else
      if i.val = 2 then (if p then 2 else 1) else Fin.last 3
    have hcheck : ∀ (p : Bool) (i j : Fin 4), order p i = order p j → i = j := by decide
    have hcheck' : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    let Q : G.SimplePath 3 (P.vertex (if swap then 1 else 2)) y :=
      ⟨P.vertex ∘ order swap, P.injective.comp (fun _ _ e => hcheck swap _ _ e), rfl, P.last, fun j => by
        have hx' (i : Fin 4) (hi : 0 ≠ i) : G.Adj (P.vertex 0) (P.vertex i) :=
          P.first.symm ▸ hx i hi
        have hy' (i : Fin 4) (hi : Fin.last 3 ≠ i) : G.Adj (P.vertex (Fin.last 3)) (P.vertex i) :=
          P.last.symm ▸ hy i hi
        cases swap <;> rcases hcheck' j with rfl | rfl | rfl
        · exact G.symmetric (hx' 2 (by decide))
        · exact hx' 1 (by decide)
        · exact G.symmetric (hy' 1 (by decide))
        · exact G.symmetric (hx' 1 (by decide))
        · exact hx' 2 (by decide)
        · exact G.symmetric (hy' 2 (by decide))⟩
    exact same _ _ Q (fun i j => hfresh (order swap i) j) hb
  have noside (i : Fin 4) (k : Fin 8) (ha' : G.Adj (P.vertex i) (cycle k)) : k = a := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = Fin.last 3 := by
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases hi with rfl | rfl | rfl | rfl
    · exact hxonly k (P.first ▸ ha')
    · exact interiorContacts true k ha'
    · exact interiorContacts false k ha'
    · exact hyonly k (P.last ▸ ha')
  obtain ⟨b, hbne⟩ : ∃ b : Fin 8, b ≠ a := ⟨cycleStep a 1, by
    have f : ∀ i : Fin 8, cycleStep i 1 ≠ i := by decide
    exact f a⟩
  let rim (z : Fin n) := ∃ i, cycle i = z
  obtain ⟨d, z, R, ⟨b', rfl⟩, havoid, hR⟩ := G.path_to_set_avoiding hc rim
    (fun h => hfresh 0 a (P.first.trans h)) (fun h => hbne (hinj h)) ⟨b, rfl⟩
  have hd : 0 < d := R.length_positive (fun h => hfresh 0 b' (P.first.trans h))
  let j : Fin d := ⟨d - 1, by omega⟩
  have noR := hR j.castSucc (by change d - 1 < d; omega)
  obtain ⟨i, hi⟩ := complete (R.vertex j.castSucc) (fun k e => noR ⟨k, e.symm⟩)
  have he := R.consecutive j
  have hj : j.succ = Fin.last d := Fin.ext (by change d - 1 + 1 = d; omega)
  rw [hj, R.last, ← hi] at he
  exact havoid (Fin.last d) (R.last.trans (congrArg cycle (noside i b' he)))

private theorem Graph.neighbourCountOn_le_of_cover {G : Graph n}
    (cycle : Fin 8 → Fin n) (x : Fin n) (labels : List (Fin 8))
    (hc : ∀ i, G.Adj x (cycle i) → i ∈ labels) :
    G.neighbourCountOn cycle x ≤ labels.length := by
  classical
  let contacts := (List.finRange 8).filter (G.neighbourProfile cycle x)
  have hnodup : contacts.Nodup := (List.nodup_finRange _).filter _
  have hle := hnodup.length_le_of_subset (show contacts ⊆ labels from fun i hi =>
    hc i (by simpa [Graph.neighbourProfile] using (List.mem_filter.mp hi).2))
  simpa only [contacts, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter] using hle

private theorem Graph.two_edge_path_with_vertices {G : Graph n} {x y z : Fin n}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    ∃ P : G.SimplePath 2 x z, ∀ i, P.vertex i ∈ [x, y, z] := by
  have hne : y ≠ z := fun e => G.loopless z (e ▸ hyz)
  let head := Graph.SimplePath.one hxy
  have casesTwo : ∀ i : Fin 2, i = 0 ∨ i = Fin.last 1 := by decide
  have fresh (i : Fin 2) : head.vertex i ≠ z := by
    rcases casesTwo i with rfl | rfl
    · exact fun e => hxz (head.first.symm.trans e)
    · exact fun e => hne (head.last.symm.trans e)
  let path := head.snoc z fresh hyz
  refine ⟨path, ?_⟩
  intro i
  have casesThree : ∀ j : Fin 3, j = 0 ∨ j = (Fin.last 1).castSucc ∨ j = Fin.last 2 := by decide
  rcases casesThree i with rfl | rfl | rfl
  · exact path.first.symm ▸ List.mem_cons_self
  · change Fin.lastCases z head.vertex (Fin.last 1).castSucc ∈ [x, y, z]
    rw [Fin.lastCases_castSucc, head.last]
    simp
  · rw [path.last]
    simp

private theorem Graph.two_edge_path_no_extra_neighbour {G : Graph n}
    (hn : n ≤ 12) (hc : G.IsTwoConnected) (hmin : ∀ x, 4 ≤ G.degreeIn (List.finRange n) x)
    (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle)
    {u v : Fin n} (P : G.SimplePath 2 u v) (hP : ∀ i j, P.vertex i ≠ cycle j)
    {w : Fin n} (hw : ∀ i, w ≠ cycle i) (he : G.Adj v w) :
    ∃ i, P.vertex i = w := by
  apply Classical.byContradiction
  intro h
  apply G.eightCycle_no_outside_path_three hn hc hmin cycle hinj edges hno
    (P.snoc w (fun i eq => h ⟨i, eq⟩) he)
  intro i j
  induction i using Fin.lastCases with
  | last => exact hw j
  | cast i =>
    change Fin.lastCases w P.vertex i.castSucc ≠ cycle j
    rw [Fin.lastCases_castSucc]
    exact hP i j

/-- The exterior of an eight-cycle is independent or consists of one
triangle and at most one isolated vertex. In the second case the
triangle sees exactly the same antipodal pair at each of its vertices. -/
theorem Graph.eightCycle_exterior_shape {G : Graph n} (hn : n ≤ 12)
    (hc : G.IsTwoConnected) (hmin : ∀ x, 4 ≤ G.degreeIn (List.finRange n) x)
    (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle) :
    let fresh (v : Fin n) := ∀ i, v ≠ cycle i
    (∀ u v, fresh u → fresh v → ¬ G.Adj u v) ∨
      ∃ x y z : Fin n, fresh x ∧ fresh y ∧ fresh z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ ∃ a : Fin 8,
          (∀ v ∈ [x, y, z], ∀ i, G.Adj v (cycle i) ↔ i = a ∨ i = cycleStep a 4) ∧
          (∀ u v, fresh u → fresh v → G.Adj u v → u ∈ [x, y, z] ∧ v ∈ [x, y, z]) := by
  classical
  intro fresh
  let admitsTwo := ∃ x y z, fresh x ∧ fresh y ∧ fresh z ∧ G.Adj x y ∧ G.Adj y z ∧ x ≠ z
  have endCover {x y z : Fin n} (fx : fresh x) (fy : fresh y) (fz : fresh z)
      (hxy : G.Adj x y) (hyz : G.Adj y z) (hne : x ≠ z) :
      ∀ w, fresh w → G.Adj z w → w ∈ [x, y, z] := by
    intro w fw hzw
    obtain ⟨P, hP⟩ := G.two_edge_path_with_vertices hxy hyz hne
    have hout (i j) : P.vertex i ≠ cycle j := by
      have hfox := hP i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfox
      rcases hfox with h | h | h
      · exact h.symm ▸ fx j
      · exact h.symm ▸ fy j
      · exact h.symm ▸ fz j
    obtain ⟨i, hi⟩ := G.two_edge_path_no_extra_neighbour hn hc hmin cycle hinj edges hno P hout fw hzw
    exact hi ▸ hP i
  have lower {u : Fin n} (outside : List (Fin n))
      (hcov : ∀ v, fresh v → G.Adj u v → v ∈ outside) :
      4 ≤ G.neighbourCountOn cycle u + outside.length := by
    apply Nat.le_trans (hmin u)
    apply G.outside_degree_add_bound cycle u outside
    intro v h
    by_cases h' : ∃ i, cycle i = v
    · exact Or.inl h'
    · exact Or.inr (hcov v (fun i e => h' ⟨i, e.symm⟩) h)
  by_cases htwo : admitsTwo
  · obtain ⟨x, y, z, fx, fy, fz, hxy, hyz, hxz⟩ := htwo
    have hxyNe : x ≠ y := fun e => G.loopless y (e ▸ hxy)
    have hyzNe : y ≠ z := fun e => G.loopless z (e ▸ hyz)
    have zcov := endCover fx fy fz hxy hyz hxz
    have xcov := endCover fz fy fx (G.symmetric hyz) (G.symmetric hxy) hxz.symm
    have xbound : 2 ≤ G.neighbourCountOn cycle x := by
      have h := lower (u := x) [y, z] (by
        intro v fv hv
        have he := xcov v fv hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with e | e | e
        · exact Or.inr e
        · exact Or.inl e
        · exact False.elim (G.loopless x (e ▸ hv)))
      simp at h
      omega
    have zbound : 2 ≤ G.neighbourCountOn cycle z := by
      have h := lower (u := z) [x, y] (by
        intro v fv hv
        have he := zcov v fv hv
        simp at he ⊢
        exact he.elim Or.inl (fun h => Or.inr (h.resolve_right (fun e => G.loopless z (e ▸ hv)))))
      simp at h
      omega
    have pair {u v w : Fin n} (fu : fresh u) (fv : fresh v) (fw : fresh w)
        (huv : G.Adj u v) (hvw : G.Adj v w) (hne : u ≠ w)
        (hcu : 2 ≤ G.neighbourCountOn cycle u) (hcw : 2 ≤ G.neighbourCountOn cycle w) :
        ∃ a : Fin 8, (∀ i, G.Adj u (cycle i) ↔ i = a ∨ i = cycleStep a 4) ∧
          (∀ i, G.Adj w (cycle i) ↔ i = a ∨ i = cycleStep a 4) := by
      obtain ⟨Q, hQ⟩ := G.two_edge_path_with_vertices huv hvw hne
      apply G.eightCycle_two_edge_attachments cycle hinj edges hno Q ?_ hcu hcw
      intro i j
      have hm := hQ i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with e | e | e
      · exact e.symm ▸ fu j
      · exact e.symm ▸ fv j
      · exact e.symm ▸ fw j
    obtain ⟨a, hxa, hza⟩ := pair fx fy fz hxy hyz hxz xbound zbound
    have xz : G.Adj x z := by
      apply Classical.byContradiction
      intro h
      have hbig := lower (u := x) [y] (by
        intro v fv hv
        have he := xcov v fv hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with e | e | e
        · exact False.elim (h (e ▸ hv))
        · exact e
        · exact False.elim (G.loopless x (e ▸ hv)))
      have hsmall := G.neighbourCountOn_le_of_cover cycle x [a, cycleStep a 4]
        (fun i hi => by simpa using (hxa i).mp hi)
      simp at hbig hsmall
      omega
    have ycov := endCover fx fz fy xz (G.symmetric hyz) hxyNe
    have ybound : 2 ≤ G.neighbourCountOn cycle y := by
      have h := lower (u := y) [x, z] (by
        intro v fv hv
        have he := ycov v fv hv
        simp at he ⊢
        exact he.elim Or.inl (fun e => Or.inr (e.resolve_right (fun r => G.loopless y (r ▸ hv)))))
      simp at h
      omega
    obtain ⟨b, hxb, hyb⟩ := pair fx fz fy xz (G.symmetric hyz) hxyNe xbound ybound
    have hya (i : Fin 8) : G.Adj y (cycle i) ↔ i = a ∨ i = cycleStep a 4 :=
      (hyb i).trans ((hxb i).symm.trans (hxa i))
    refine Or.inr ⟨x, y, z, fx, fy, fz, hxyNe, hyzNe, hxz, hxy, hyz, xz, a, ?_, ?_⟩
    · intro v hv i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hxa i
      · exact hya i
      · exact hza i
    · intro u v fu fv he
      have hfirst : u ∈ [x, y, z] := by
        by_cases h : u ∈ [x, y, z]
        · exact h
        by_cases hv : v ∈ [x, y, z]
        · exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact h (by
              have hu := xcov u fu (G.symmetric he)
              simpa [or_comm, or_left_comm, or_assoc] using hu)
          · exact h (by
              have hu := ycov u fu (G.symmetric he)
              simpa [or_comm, or_left_comm, or_assoc] using hu)
          · exact h (zcov u fu (G.symmetric he))
        · have hl := Graph.outside_length_bound cycle hinj [u, v, x, y, z] (by
              have huv : u ≠ v := fun e => G.loopless v (e ▸ he)
              have htail : [x,y,z].Nodup := by simp [hxyNe, hxz, hyzNe]
              exact List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim huv h,
                List.nodup_cons.mpr ⟨hv, htail⟩⟩) (by
              intro w hw i
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl
              · exact (fu i).symm
              · exact (fv i).symm
              · exact (fx i).symm
              · exact (fy i).symm
              · exact (fz i).symm)
          simp at hl
          omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirst
      rcases hfirst with rfl | rfl | rfl
      · exact ⟨by simp, by
          have hv := xcov v fv he
          simpa [or_comm, or_left_comm, or_assoc] using hv⟩
      · exact ⟨by simp, by
          have hv := ycov v fv he
          simpa [or_comm, or_left_comm, or_assoc] using hv⟩
      · exact ⟨by simp, zcov v fv he⟩
  · apply Or.inl
    intro u v fu fv he
    have huv : u ≠ v := fun e => G.loopless v (e ▸ he)
    have du := lower (u := u) [v] (by
      intro w fw h
      apply List.mem_singleton.mpr
      apply Classical.byContradiction
      intro hne
      exact htwo ⟨w, u, v, fw, fu, fv, G.symmetric h, he, hne⟩)
    have dv := lower (u := v) [u] (by
      intro w fw h
      apply List.mem_singleton.mpr
      apply Classical.byContradiction
      intro hne
      exact htwo ⟨w, v, u, fw, fv, fu, G.symmetric h, G.symmetric he, hne⟩)
    simp at du dv
    have h := G.eightCycle_outside_edge_small_attachments cycle hinj edges hno fu fv he (by omega)
    omega

private def crossesAntipodalArcs (a i j : Fin 8) : Bool :=
  let p := cycleGapEight a i
  let q := cycleGapEight a j
  decide ((0 < p ∧ p < 4 ∧ 4 < q) ∨ (0 < q ∧ q < 4 ∧ 4 < p))

private def rimWithChord (i j u v : Fin 8) : Bool := decide
  (cycleStep u 1 = v ∨ cycleStep v 1 = u ∨ (u = i ∧ v = j) ∨ (u = j ∧ v = i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem crossing_chord_paths : ∀ a i j : Fin 8, crossesAntipodalArcs a i j = true →
    [5, 6, 7].any (fun l => checksPath (rimWithChord i j) (cycleStep a 4) a l
      (finitePath (rimWithChord i j) (cycleStep a 4) a l)) = true := by decide +kernel

private theorem Graph.rim_edge_bound_of_antipodal_ear {G : Graph n}
    (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle)
    (a : Fin 8) (E : G.SimplePath 4 (cycle a) (cycle (cycleStep a 4)))
    (hE : ∀ i, 0 < i.val → i.val < 4 → ∀ j, E.vertex i ≠ cycle j) :
    G.edgeCountIn ((List.finRange 8).map cycle) ≤ 19 := by
  classical
  have hn (i j : Fin 8) (hcross : crossesAntipodalArcs a i j = true) :
      ¬ G.Adj (cycle i) (cycle j) := by
    intro hij
    obtain ⟨l, hl, hp⟩ := List.any_eq_true.mp (crossing_chord_paths a i j hcross)
    have hp₀ : 5 ≤ l := by simp at hl; omega
    have lifted (u v : Fin 8) (huv : rimWithChord i j u v = true) :
        G.Adj (cycle u) (cycle v) := by
      simp only [rimWithChord, decide_eq_true_eq] at huv
      rcases huv with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h ▸ edges u
      · exact h ▸ G.symmetric (edges v)
      · exact hij
      · exact G.symmetric hij
    obtain ⟨Q, hQ⟩ := lift_checked_path cycle hinj _ lifted _ _ _ _ hp
    obtain ⟨word, hword, hadj⟩ := G.cycle_of_two_paths E Q (by decide) (by omega) (by
      intro u v hu hv he
      by_cases hz : u.val = 0
      · have u0 : u = 0 := Fin.ext hz
        rw [u0] at he
        have he' := E.first.symm.trans he
        have hlast := congrArg Fin.val (Q.injective (he'.symm.trans Q.last.symm))
        change v.val = l at hlast
        omega
      · obtain ⟨k, hk⟩ := hQ v
        exact hE u (by omega) hu k (he.trans hk))
    exact hno ⟨4 + l, by omega, word, hword, hadj⟩
  let allowed (i j : Fin 8) := i != j && !crossesAntipodalArcs a i j
  let H : Graph 8 := {
    Adj := fun i j => allowed i j = true
    symmetric := by
      intro i j h
      have symm : ∀ a i j : Fin 8, (i != j && !crossesAntipodalArcs a i j) =
          (j != i && !crossesAntipodalArcs a j i) := by decide
      change (i != j && !crossesAntipodalArcs a i j) = true at h
      change (j != i && !crossesAntipodalArcs a j i) = true
      rwa [← symm a i j]
    loopless := by intro i; simp [allowed]
  }
  have subset (i j : Fin 8) (h : (G.induced cycle).Adj i j) : H.Adj i j := by
    have hne : i ≠ j := fun e => G.loopless _ (e ▸ h)
    have hnot : crossesAntipodalArcs a i j = false :=
      Bool.eq_false_iff.mpr (fun hc => hn i j hc h)
    simp [H, allowed, hne, hnot]
  have counts : ∀ a : Fin 8, (edgePairs 8).countP
      (fun w => w.1 != w.2 && !crossesAntipodalArcs a w.1 w.2) = 19 := by decide
  have he : H.edgeCount = 19 := by
    unfold Graph.edgeCount
    apply Eq.trans ?_ (counts a)
    apply List.Perm.countP_congr (List.Perm.refl _)
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp [H, allowed]
  have hcap := Graph.edgeCount_le_of_edge_subset subset
  rw [← Graph.edgeCountIn_finRange, Graph.edgeCountIn_induced] at hcap
  exact Nat.le_trans hcap (Nat.le_of_eq he)

private theorem sum_map_le_constant (xs : List α) (weight : α → Nat) (cap : Nat)
    (hcap : ∀ u ∈ xs, weight u ≤ cap) : (xs.map weight).sum ≤ cap * xs.length := by
  induction xs with
  | nil => simp
  | cons u tail ih =>
    have hu := hcap u (by simp)
    have ht := ih (fun v hv => hcap v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem Graph.rim_triangle_edge_budget {G : Graph n} (hn : n ≤ 12)
    (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle)
    {x y z : Fin n} (fx : ∀ i, x ≠ cycle i) (fy : ∀ i, y ≠ cycle i) (fz : ∀ i, z ≠ cycle i)
    (hxyNe : x ≠ y) (hyzNe : y ≠ z) (hxzNe : x ≠ z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) (a : Fin 8)
    (hcontact : ∀ v ∈ [x, y, z], ∀ i, G.Adj v (cycle i) ↔ i = a ∨ i = cycleStep a 4)
    (hshape : ∀ u v, (∀ i, u ≠ cycle i) → (∀ i, v ≠ cycle i) → G.Adj u v →
      u ∈ [x, y, z] ∧ v ∈ [x, y, z]) :
    G.edgeCount ≤ 32 ∧ (n = 11 → G.edgeCount ≤ 28) := by
  classical
  have ha : G.Adj (cycle a) x := G.symmetric ((hcontact x (by simp) a).mpr (Or.inl rfl))
  have hb : G.Adj z (cycle (cycleStep a 4)) :=
    (hcontact z (by simp) (cycleStep a 4)).mpr (Or.inr rfl)
  obtain ⟨P, hP⟩ := G.two_edge_path_with_vertices hxy hyz hxzNe
  have hf (i j) : P.vertex i ≠ cycle j := by
    have h := hP i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with he | he | he
    · exact he.symm ▸ fx j
    · exact he.symm ▸ fy j
    · exact he.symm ▸ fz j
  have one : ∀ i : Fin 8, i ≠ cycleStep i 4 := by decide
  obtain ⟨E, hE⟩ := G.attach_exterior_path cycle hinj (one a) P hf ha hb
  have hcore := G.rim_edge_bound_of_antipodal_ear cycle hinj edges hno a E hE
  obtain ⟨outside, hO, hOfresh, hOm, hpart, hlen⟩ := Graph.partition_around cycle hinj
  let rim := (List.finRange 8).map cycle
  let T := [x, y, z]
  let rest := outside.filter fun u => decide (u ∉ T)
  have hT : T.Nodup := by simp [T, hxyNe, hyzNe, hxzNe]
  have hTsub : T ⊆ outside := by
    intro u hu
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with eq | eq | eq
    · rw [eq]; exact hOm x fx
    · rw [eq]; exact hOm y fy
    · rw [eq]; exact hOm z fz
  have hr (u : Fin n) : u ∈ rest ↔ u ∈ outside ∧ u ∉ T := by simp [rest]
  have hboth : (T ++ rest).Nodup := List.nodup_append.mpr
    ⟨hT, hO.filter _, fun u hu v hv eq => (hr v).mp hv |>.2 (eq ▸ hu)⟩
  have hperm : outside.Perm (T ++ rest) :=
    (List.perm_ext_iff_of_nodup hO hboth).mpr (by
      intro u
      rw [List.mem_append, hr]
      exact ⟨fun h => by
        by_cases ht : u ∈ T
        · exact Or.inl ht
        · exact Or.inr ⟨h, ht⟩,
      fun h => h.elim (fun ht => hTsub ht) (fun h => h.1)⟩)
  have hrlen : rest.length + 11 = n := by
    have hl := hperm.length_eq
    simp only [List.length_append, T, List.length_cons, List.length_nil] at hl
    omega
  have hrest : G.edgeCountIn rest = 0 := by
    cases he : rest with
    | nil => rfl
    | cons u tail =>
      have h : tail = [] := by
        have hk := hrlen
        rw [he, List.length_cons] at hk
        apply List.length_eq_zero_iff.mp
        omega
      simp [h, Graph.edgeCountIn, Graph.degreeIn]
  have hcross (u : Fin n) (hu : u ∈ T) : G.degreeIn rest u = 0 := by
    unfold Graph.degreeIn
    apply List.countP_eq_zero.mpr
    intro v hv
    intro edge
    obtain ⟨hv₁, hv₂⟩ := (hr v).mp hv
    exact hv₂ ((hshape u v (hOfresh u (hTsub hu)) (hOfresh v hv₁) (of_decide_eq_true edge)).2)
  have htEdges : G.edgeCountIn T = 3 := by
    simp [T, Graph.edgeCountIn, Graph.degreeIn, hxy, hxz, hyz]
  have hzero := sum_map_le_constant T (G.degreeIn rest) 0 (fun u hu => Nat.le_of_eq (hcross u hu))
  have htRim := sum_map_le_constant T (G.degreeIn rim) 2 (fun u hu => by
    change G.degreeIn ((List.finRange 8).map cycle) u ≤ 2
    rw [G.cycle_degree_eq_contacts]
    exact G.neighbourCountOn_le_of_cover cycle u [a, cycleStep a 4]
      (fun i hi => by simpa using (hcontact u hu i).mp hi))
  have hrRim := sum_map_le_constant rest (G.degreeIn rim) 4 (fun u hu => by
    change G.degreeIn ((List.finRange 8).map cycle) u ≤ 4
    rw [G.cycle_degree_eq_contacts]
    exact G.cycle_contacts_le_four cycle hinj edges hno (hOfresh u ((hr u).mp hu).1))
  have hsum : G.edgeCount =
      G.edgeCountIn T + G.edgeCountIn rest + (T.map (G.degreeIn rest)).sum +
        G.edgeCountIn rim + (T.map (G.degreeIn rim)).sum + (rest.map (G.degreeIn rim)).sum := by
    rw [← G.edgeCountIn_finRange, G.edgeCountIn_perm (hpart.trans (hperm.append_right rim)),
      G.edgeCountIn_append, G.edgeCountIn_append, List.map_append, List.sum_append]
    omega
  change (T.map (G.degreeIn rim)).sum ≤ 6 at htRim
  change G.edgeCountIn rim ≤ 19 at hcore
  exact ⟨by omega, fun _ => by omega⟩

theorem Graph.eightCycle_exterior_independent {G : Graph n} (hn : n ≤ 12)
    (hc : G.IsTwoConnected) (hmin : ∀ x, 4 ≤ G.degreeIn (List.finRange n) x)
    (hdense : 3 * n - 1 ≤ G.edgeCount) (cycle : Fin 8 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hno : ¬ G.HasLongCycle) :
    ∀ u v, (∀ i, u ≠ cycle i) → (∀ i, v ≠ cycle i) → ¬ G.Adj u v := by
  rcases G.eightCycle_exterior_shape hn hc hmin cycle hinj edges hno with h | h
  · exact h
  obtain ⟨x, y, z, fx, fy, fz, hxyNe, hyzNe, hxzNe, hxy, hyz, hxz, a, ha, hlinks⟩ := h
  have hlen := Graph.outside_length_bound cycle hinj [x,y,z]
    (by simp [hxyNe, hyzNe, hxzNe]) (by
      intro v hv i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact (fx i).symm
      · exact (fy i).symm
      · exact (fz i).symm)
  have ⟨hb, h'⟩ := G.rim_triangle_edge_budget hn cycle hinj edges hno fx fy fz hxyNe hyzNe hxzNe
    hxy hyz hxz a ha hlinks
  simp only [List.length_cons, List.length_nil] at hlen
  by_cases h₁₁ : n = 11
  · have := h' h₁₁
    omega
  · omega

private theorem Graph.rim_contacts_form_parity {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {x : Fin n} (hx : ∀ i, x ≠ cycle i)
    (hfour : 4 ≤ G.neighbourCountOn cycle x) :
    ∃ p : Bool, ∀ i, G.Adj x (cycle i) ↔ i.val % 2 = p.toNat := by
  classical
  let profile := G.neighbourProfile cycle x
  let mask : Fin 256 := ⟨packMask profile, packMask_bound profile⟩
  have evaluate (i : Fin 8) : mask.val.testBit i.val = profile i := packMask_bits profile i
  have verify : ∀ m : Fin 256,
      4 ≤ (List.finRange 8).countP (fun i => m.val.testBit i.val) →
      (∀ i : Fin 8, m.val.testBit i.val = true → m.val.testBit (cycleStep i 1).val = false) →
      ∃ p : Bool, ∀ i : Fin 8, m.val.testBit i.val = decide (i.val % 2 = p.toNat) := by decide +kernel
  have hcount : 4 ≤ (List.finRange 8).countP (fun i : Fin 8 => mask.val.testBit i.val) := by
    have h : (fun i : Fin 8 => mask.val.testBit i.val) = profile := funext evaluate
    rw [h]
    exact hfour
  have hcheck (i : Fin 8) (hi : mask.val.testBit i.val = true) :
      mask.val.testBit (cycleStep i 1).val = false := by
    rw [evaluate] at hi ⊢
    have ha : G.Adj x (cycle i) := by simpa [profile, Graph.neighbourProfile] using hi
    have hb := G.no_consecutive_rim_contacts cycle hinj edges hno hx i ha
    simp [profile, Graph.neighbourProfile, hb]
  obtain ⟨p, hp⟩ := verify mask hcount hcheck
  refine ⟨p, fun i => ?_⟩
  have hv := hp i
  rw [evaluate] at hv
  change decide (G.Adj x (cycle i)) = decide (i.val % 2 = p.toNat) at hv
  constructor
  · intro h
    have ht := decide_eq_true h
    rw [hv] at ht
    exact of_decide_eq_true ht
  · intro h
    have ht := decide_eq_true h
    rw [← hv] at ht
    exact of_decide_eq_true ht

private def rimAttachmentGraph (rim : Fin 8 → Fin 8 → Bool)
    (parity : Fin k → Bool) : Fin (8 + k) → Fin (8 + k) → Bool :=
  Fin.addCases
    (fun i => Fin.addCases (rim i) (fun x => decide (i.val % 2 = (parity x).toNat)))
    (fun x => Fin.addCases (fun i => decide (i.val % 2 = (parity x).toNat)) (fun _ => false))

private def checksCycleWord (edge : Fin m → Fin m → Bool) (word : List (Fin m)) : Bool :=
  decide (9 ≤ word.length) && decide word.Nodup &&
    (List.finRange word.length).all fun i =>
      match word[i.val]?, word[(cycleStep i 1).val]? with
      | some a, some b => edge a b
      | _, _ => false

private theorem injective_addCases {left : Fin a → α} {right : Fin b → α}
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hdisj : ∀ x i, right x ≠ left i) : Function.Injective (Fin.addCases left right) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · exact congrArg (Fin.castAdd b) (hl (by simpa using h))
  · exact False.elim (hdisj _ _ (by simpa [Fin.addCases_right] using h.symm))
  · exact False.elim (hdisj _ _ (by simpa [Fin.addCases_right] using h))
  · exact congrArg (Fin.natAdd a) (hr (by simpa [Fin.addCases_right] using h))

private theorem Graph.longCycle_of_rim_model {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (outer : Fin k → Fin n) (ho : Function.Injective outer)
    (hdisj : ∀ x i, outer x ≠ cycle i) (r : Fin 8 → Fin 8 → Bool) (p : Fin k → Bool)
    (hr : ∀ i j, r i j = true → G.Adj (cycle i) (cycle j))
    (ha : ∀ x i, i.val % 2 = (p x).toNat → G.Adj (outer x) (cycle i))
    (word : List (Fin (8 + k))) (h : checksCycleWord (rimAttachmentGraph r p) word = true) :
    G.HasLongCycle := by
  let vertices : Fin (8 + k) → Fin n := Fin.addCases cycle outer
  have inject : Function.Injective vertices := injective_addCases hinj ho hdisj
  have lift (i j : Fin (8 + k)) (he : rimAttachmentGraph r p i j = true) :
      G.Adj (vertices i) (vertices j) := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simpa only [vertices, Fin.addCases_left] using hr _ _ (by simpa [rimAttachmentGraph] using he)
    · simpa only [vertices, Fin.addCases_left, Fin.addCases_right] using G.symmetric
        (ha _ _ (by simpa [rimAttachmentGraph, Fin.addCases_right] using he))
    · simpa only [vertices, Fin.addCases_left, Fin.addCases_right] using
        ha _ _ (by simpa [rimAttachmentGraph, Fin.addCases_right] using he)
    · simp [rimAttachmentGraph, Fin.addCases_right] at he
  simp only [checksCycleWord, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hw⟩, hE⟩ := h
  let idx (i : Fin word.length) := word[i.val]
  have hidx : Function.Injective idx := fun _ _ he => Fin.ext (hw.eq_of_getElem_eq _ _ he)
  refine ⟨word.length, hl, vertices ∘ idx, inject.comp hidx, fun i => lift _ _ ?_⟩
  have hp := List.all_eq_true.mp hE i (List.mem_finRange i)
  simpa only [idx, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem (cycleStep i 1).isLt] using hp

private def rimEdges (i j : Fin 8) : Bool :=
  decide (cycleStep i 1 = j ∨ cycleStep j 1 = i)

private theorem Graph.rim_edges_lift {G : Graph n} (cycle : Fin 8 → Fin n)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) :
    ∀ i j, rimEdges i j = true → G.Adj (cycle i) (cycle j) := by
  intro i j he
  simp only [rimEdges, decide_eq_true_eq] at he
  rcases he with h | h
  · exact h ▸ edges i
  · exact h ▸ G.symmetric (edges j)

private theorem Graph.rim_mixed_parities_long_cycle {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    {x y : Fin n} (hne : x ≠ y) (hx : ∀ i, x ≠ cycle i) (hy : ∀ i, y ≠ cycle i)
    (heven : ∀ i, i.val % 2 = 0 → G.Adj x (cycle i))
    (hodd : ∀ i, i.val % 2 = 1 → G.Adj y (cycle i)) : G.HasLongCycle := by
  let out (i : Fin 2) := if i = 0 then x else y
  let p (i : Fin 2) := decide (i ≠ 0)
  have inject : Function.Injective out := by
    intro i j h
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exact False.elim (hne (by simpa [out, hi, hj] using h))
    · exact False.elim (hne ((by simpa [out, hi, hj] using h) : y = x).symm)
    · have small (v : Fin 2) (hv : v ≠ 0) : v.val = 1 := by
        have h₀ : v.val ≠ 0 := fun h₀ => hv (Fin.ext h₀)
        have := v.isLt
        omega
      exact Fin.ext ((small i hi).trans (small j hj).symm)
  refine G.longCycle_of_rim_model cycle hinj out inject ?_ rimEdges p
    (G.rim_edges_lift cycle edges) ?_ [0, 8, 2, 1, 9, 3, 4, 5, 6, 7] (by decide)
  · intro i j
    by_cases h : i = 0
    · simpa [out, h] using hx j
    · simpa [out, h] using hy j
  · intro i j h
    by_cases hi : i = 0
    · simpa [out, hi] using heven j (by simpa [p, hi] using h)
    · simpa [out, hi] using hodd j (by simpa [p, hi] using h)

private def rimSingleOutsideWord (edge : Fin 9 → Fin 9 → Bool) : List (Fin 9) :=
  ((searchFinitePath edge 8 8 8 ((List.finRange 9).filter (· != 8))).getD []).take 9

set_option maxRecDepth 8192 in
private theorem rim_same_parity_chord_check : ∀ (p : Bool) (a b : Fin 8), a ≠ b →
    a.val % 2 ≠ p.toNat → b.val % 2 ≠ p.toNat →
    let edge := rimAttachmentGraph (rimWithChord a b) (fun _ : Fin 1 => p)
    checksCycleWord edge (rimSingleOutsideWord edge) = true := by decide +kernel

private theorem Graph.rim_opposite_side_independent {G : Graph n} (cycle : Fin 8 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (hno : ¬ G.HasLongCycle) {x : Fin n} (hx : ∀ i, x ≠ cycle i)
    (p : Bool) (hattach : ∀ i, i.val % 2 = p.toNat → G.Adj x (cycle i)) :
    ∀ a b : Fin 8, a.val % 2 ≠ p.toNat → b.val % 2 ≠ p.toNat → ¬ G.Adj (cycle a) (cycle b) := by
  intro a b ha hb he
  have neq : a ≠ b := fun h => G.loopless _ (h ▸ he)
  have hconst : Function.Injective (fun _ : Fin 1 => x) := by
    intro i j _
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  apply hno
  refine G.longCycle_of_rim_model cycle hinj (fun _ : Fin 1 => x) hconst (fun _ => hx)
    (rimWithChord a b) (fun _ => p) ?_ (fun _ => hattach) _
      (rim_same_parity_chord_check p a b neq ha hb)
  intro i j h
  simp only [rimWithChord, decide_eq_true_eq] at h
  rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h ▸ edges i
  · exact h ▸ G.symmetric (edges j)
  · exact he
  · exact G.symmetric he

private theorem Graph.cut45_of_independent_complement {G : Graph n}
    (a : Fin 4 → Fin n) (ha : Function.Injective a) (hdense : 3 * n - 1 ≤ G.edgeCount)
    (hstable : ∀ x y, (∀ i, x ≠ a i) → (∀ i, y ≠ a i) → ¬ G.Adj x y) :
    ∃ f : Fin 9 → Fin n, Function.Injective f ∧
      ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → G.Adj (f i) (f j) := by
  classical
  obtain ⟨out, hn, hfresh, _, hperm, hlen⟩ := Graph.partition_around a ha
  let side := (List.finRange 4).map a
  let degree := G.degreeIn side
  let complete := out.filter fun u => decide (degree u = 4)
  have hslen : side.length = 4 := by simp [side]
  have hside : G.edgeCountIn side ≤ 6 := by
    have h := (G.induced a).edge_count_le_small_bound (by decide)
    rw [← Graph.edgeCountIn_finRange, Graph.edgeCountIn_induced] at h
    exact h
  have hout : G.edgeCountIn out = 0 := by
    have none (u v : Fin n) (hu : u ∈ out) (hv : v ∈ out) : ¬ G.Adj u v :=
      hstable u v (hfresh u hu) (hfresh v hv)
    have count_zero (xs : List (Fin n)) (hsub : xs ⊆ out) : G.edgeCountIn xs = 0 := by
      induction xs with
      | nil => rfl
      | cons u tail ih =>
        have hs : tail ⊆ out := fun _ hv => hsub (List.mem_cons_of_mem _ hv)
        have hdeg : G.degreeIn tail u = 0 := by
          unfold Graph.degreeIn
          exact List.countP_eq_zero.mpr (fun v hv he => none u v (hsub (by simp)) (hs hv)
            (of_decide_eq_true he))
        simp [Graph.edgeCountIn, hdeg, ih hs]
    exact count_zero out (fun _ h => h)
  have bound (u : Fin n) : degree u ≤ 4 := by
    change G.degreeIn side u ≤ 4
    unfold Graph.degreeIn
    rw [← hslen]
    exact List.countP_le_length
  have count (xs : List (Fin n)) :
      (xs.map degree).sum ≤ 3 * xs.length + (xs.filter fun u => decide (degree u = 4)).length := by
    induction xs with
    | nil => simp
    | cons u rest ih =>
      have h := bound u
      by_cases hf : degree u = 4 <;>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons,
          decide_eq_true_eq, hf, ite_true, ite_false] <;> omega
  have hcount := count out
  change (out.map degree).sum ≤ 3 * out.length + complete.length at hcount
  have he : G.edgeCount =
      G.edgeCountIn side + (out.map degree).sum := by
    rw [← G.edgeCountIn_finRange, G.edgeCountIn_perm hperm, G.edgeCountIn_append, hout, Nat.zero_add]
  have hright : 5 ≤ complete.length := by omega
  have hnodup : complete.Nodup := hn.filter _
  let b (j : Fin 5) := complete[j.val]'(by have := j.isLt; omega)
  have hbinj : Function.Injective b := fun _ _ h => Fin.ext (hnodup.eq_of_getElem_eq _ _ h)
  have hbmem (j : Fin 5) : b j ∈ complete := List.getElem_mem _
  have hf (j : Fin 5) : ∀ i, b j ≠ a i := hfresh _ (List.mem_filter.mp (hbmem j)).1
  have hedges (i : Fin 4) (j : Fin 5) : G.Adj (a i) (b j) := by
    have h := of_decide_eq_true (List.mem_filter.mp (hbmem j)).2
    change G.degreeIn side (b j) = 4 at h
    rw [← hslen] at h
    unfold Graph.degreeIn at h
    exact G.symmetric (of_decide_eq_true (List.countP_eq_length.mp h _ (List.mem_map.mpr
      ⟨i, List.mem_finRange _, rfl⟩)))
  let f (i : Fin 9) : Fin n := Fin.addCases a b i
  refine ⟨f, injective_addCases ha hbinj hf, ?_⟩
  intro i j hi hj
  let l : Fin 4 := ⟨i.val, hi⟩
  let r : Fin 5 := ⟨j.val - 4, by have := j.isLt; omega⟩
  have h₁ : Fin.castAdd 5 l = i := Fin.ext rfl
  have h₂ : Fin.natAdd 4 r = j := Fin.ext (by change 4 + (j.val - 4) = j.val; omega)
  change G.Adj (Fin.addCases a b i) (Fin.addCases a b j)
  rw [← h₁, ← h₂, Fin.addCases_left, Fin.addCases_right]
  exact hedges l r

private theorem Graph.SimplePath.join_tails {G : Graph n} {x a b : Fin n}
    (P : G.SimplePath d x a) (Q : G.SimplePath e x b)
    (ha : ∀ i, Q.vertex i ≠ a) (hb : ∀ i, P.vertex i ≠ b) :
    ∃ i : Fin (d + 1), ∃ j : Fin (e + 1), P.vertex i = Q.vertex j ∧
      i.val < d ∧ j.val < e ∧
      ∃ R : G.SimplePath (d - i.val + (e - j.val)) a b,
        ∀ z, z ∈ R.vertexList → z ∈ P.vertexList ∨ z ∈ Q.vertexList := by
  obtain ⟨j, ⟨i, hi⟩, hmax⟩ := exists_last_index
    (fun t => ∃ s, P.vertex s = Q.vertex t) ⟨0, 0, P.first.trans Q.first.symm⟩
  have hil : i.val < d := by
    have h := i.isLt
    apply Classical.byContradiction
    intro hn
    have hi' : i = Fin.last d := Fin.ext (by change i.val = d; omega)
    exact ha j (hi.symm.trans (hi' ▸ P.last))
  have hjl : j.val < e := by
    have h := j.isLt
    apply Classical.byContradiction
    intro hn
    have hj' : j = Fin.last e := Fin.ext (by change j.val = e; omega)
    exact hb i (hi.trans (hj' ▸ Q.last))
  let A := (P.segment i (Fin.last d) (by exact Nat.le_of_lt hil)).reverse
  let B := (Q.segment j (Fin.last e) (by exact Nat.le_of_lt hjl)).reframe hi.symm rfl
  have hdis (u v) (h : A.vertex u = B.vertex v) : A.vertex u = P.vertex i := by
    have hp : A.vertex u ∈ (P.segment i (Fin.last d) (by exact Nat.le_of_lt hil)).vertexList :=
      (Graph.SimplePath.mem_reverse_iff _).mp ((A.mem_vertexList _).mpr ⟨u, rfl⟩)
    obtain ⟨t, _, _, ht⟩ := (Graph.SimplePath.mem_segment_iff _ _ _ _).mp hp
    let s : Fin (e + 1) := ⟨j.val + v.val, by have := v.isLt; omega⟩
    have hs : B.vertex v = Q.vertex s := rfl
    have hle := hmax s ⟨t, ht.trans (h.trans hs)⟩
    have hs' : s = j := Fin.ext (by
      change j.val + v.val ≤ j.val at hle
      change j.val + v.val = j.val
      omega)
    exact h.trans (hs.trans (hs'.symm ▸ hi.symm))
  refine ⟨i, j, hi, hil, hjl, (A.join B hdis).reframe P.last Q.last, ?_⟩
  intro z hz
  rcases (Graph.SimplePath.mem_join_iff A B hdis).mp hz with hleft | hright
  · obtain ⟨t, _, _, ht⟩ := (Graph.SimplePath.mem_segment_iff _ _ _ _).mp
      ((Graph.SimplePath.mem_reverse_iff _).mp hleft)
    exact Or.inl ((P.mem_vertexList z).mpr ⟨t, ht⟩)
  · obtain ⟨v, hv⟩ := (B.mem_vertexList z).mp hright
    exact Or.inr ((Q.mem_vertexList z).mpr ⟨⟨j.val + v.val, by have := v.isLt; omega⟩, hv⟩)

private theorem Graph.SimplePath.interior_avoids_set {G : Graph n} {a b : Fin n}
    (R : G.SimplePath l a b) (S : Fin n → Prop)
    (h : ∀ z ∈ R.vertexList, S z → z = a ∨ z = b) :
    ∀ i, 0 < i.val → i.val < l → ¬ S (R.vertex i) := by
  intro i hi hlast hs
  rcases h _ ((R.mem_vertexList _).mpr ⟨i, rfl⟩) hs with he | he
  · have hzero := congrArg Fin.val (R.injective (he.trans R.first.symm))
    change i.val = 0 at hzero
    omega
  · have hfin := congrArg Fin.val (R.injective (he.trans R.last.symm))
    change i.val = l at hfin
    omega

/-- An exterior edge of a set in a 2-connected graph forces an ear of
length at least three. Trim the two approaches at their last meeting. -/
private theorem Graph.long_ear_of_external_edge {G : Graph n} (hconn : G.IsTwoConnected)
    (S : Fin n → Prop) {u v a₀ b₀ : Fin n} (hu : ¬ S u) (hv : ¬ S v) (huv : G.Adj u v)
    (ha₀ : S a₀) (hb₀ : S b₀) (hab₀ : a₀ ≠ b₀) :
    ∃ l a b, ∃ R : G.SimplePath l a b, 3 ≤ l ∧ S a ∧ S b ∧ a ≠ b ∧
      ∀ i, 0 < i.val → i.val < l → ¬ S (R.vertex i) := by
  have huvne : u ≠ v := fun he => G.loopless v (he ▸ huv)
  obtain ⟨d, a, P₀, ha, havP, hinsideP⟩ := G.path_to_set_avoiding hconn S huvne
    (fun he => hv (he ▸ ha₀)) ha₀
  have h0 : 0 < d := P₀.length_positive (fun he => hu (he.symm ▸ ha))
  let E := Graph.SimplePath.one (G.symmetric huv)
  let P := E.join P₀ (fun i j he => by
    by_cases hi : i = 0
    · have he' : E.vertex i = v := by rw [hi]; exact E.first
      exact False.elim (havP j (he.symm.trans he'))
    · have hlast : i = Fin.last 1 := Fin.ext (by
        have hz : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have := i.isLt
        change i.val = 1
        omega)
      rw [hlast, E.last])
  have hP (i : Fin (1 + d + 1)) (hi : i.val < 1 + d) : ¬ S (P.vertex i) := by
    by_cases hzero : i.val < 1
    · rw [Graph.SimplePath.join_vertex_left _ _ _ _ hzero]
      have idx : (⟨i.val, by omega⟩ : Fin 2) = 0 := Fin.ext (by change i.val = 0; omega)
      rw [idx]
      exact fun h => hv (E.first ▸ h)
    · rw [Graph.SimplePath.join_vertex_right _ _ _ _ (by omega)]
      exact hinsideP _ (by change i.val - 1 < d; omega)
  have hvne : v ≠ a := fun he => hv (he.symm ▸ ha)
  obtain ⟨target, ht, hta⟩ : ∃ t, S t ∧ t ≠ a := by
    by_cases h : a₀ = a
    · exact ⟨b₀, hb₀, fun he => hab₀ (h.trans he.symm)⟩
    · exact ⟨a₀, ha₀, h⟩
  obtain ⟨e, b, Q, hb, havoids, hQ⟩ := G.path_to_set_avoiding hconn S hvne hta ht
  have hba : b ≠ a := fun he => havoids (Fin.last e) (Q.last.trans he)
  have hPb (i : Fin (1 + d + 1)) : P.vertex i ≠ b := by
    intro he
    by_cases hlt : i.val < 1 + d
    · exact hP i hlt (he.symm ▸ hb)
    · have hi : i = Fin.last (1 + d) := Fin.ext (by
        have := i.isLt
        change i.val = 1 + d
        omega)
      exact hba ((hi ▸ P.last).symm.trans he).symm
  obtain ⟨i, j, hmeet, hi, hj, R, hR⟩ := P.join_tails Q havoids hPb
  by_cases hlong : 3 ≤ 1 + d - i.val + (e - j.val)
  · refine ⟨_, a, b, R, hlong, ha, hb, hba.symm, R.interior_avoids_set S ?_⟩
    intro z hz hs
    rcases hR z hz with hp | hq
    · obtain ⟨t, ht⟩ := (P.mem_vertexList z).mp hp
      have hfin : t = Fin.last (1 + d) := Fin.ext (by
        have := t.isLt
        change t.val = 1 + d
        apply Classical.byContradiction
        intro h
        exact hP t (by omega) (ht.symm ▸ hs))
      exact Or.inl (ht.symm.trans (hfin ▸ P.last))
    · obtain ⟨t, ht⟩ := (Q.mem_vertexList z).mp hq
      have hfin : t = Fin.last e := Fin.ext (by
        have := t.isLt
        change t.val = e
        apply Classical.byContradiction
        intro h
        exact hQ t (by omega) (ht.symm ▸ hs))
      exact Or.inr (ht.symm.trans (hfin ▸ Q.last))
  · have hlastP : i.val + 1 = 1 + d := by omega
    have hlastQ : j.val + 1 = e := by omega
    let w := P.vertex i
    have hw : ¬ S w := hP i hi
    have hwv : v ≠ w := by
      intro he
      have hidx := congrArg Fin.val (P.injective (P.first.trans he))
      change 0 = i.val at hidx
      omega
    have hwa : G.Adj w a := by
      have edge := P.consecutive ⟨i.val, hi⟩
      have eq : (⟨i.val, hi⟩ : Fin (1 + d)).succ = Fin.last (1 + d) := Fin.ext hlastP
      rwa [eq, P.last] at edge
    have hwb : G.Adj w b := by
      have edge := Q.consecutive ⟨j.val, hj⟩
      have eq : (⟨j.val, hj⟩ : Fin e).succ = Fin.last e := Fin.ext hlastQ
      rw [eq, Q.last] at edge
      change G.Adj (P.vertex i) b
      change G.Adj (Q.vertex j) b at edge
      rwa [hmeet]
    obtain ⟨f, c, U, hc, hUavoid, hU⟩ := G.path_to_set_avoiding hconn S hwv
      (fun he => hw (he ▸ ha₀)) ha₀
    let V := (P.segment 0 i (Nat.zero_le _)).reframe P.first rfl
    have hV (t : Fin (i.val + 1)) : ¬ S (V.vertex t) := by
      let k : Fin (1 + d + 1) := ⟨t.val, by have := t.isLt; omega⟩
      have hk : k.val < 1 + d := by change t.val < 1 + d; have := t.isLt; omega
      simpa only [V, Graph.SimplePath.reframe, Graph.SimplePath.segment, Fin.val_zero, Nat.zero_add]
        using hP k hk
    obtain ⟨p, q, _, hp, hq, T, hT⟩ := V.join_tails U hUavoid
      (fun t he => hV t (he.symm ▸ hc))
    obtain ⟨a', ha', ha'c, ha'w⟩ : ∃ a', S a' ∧ a' ≠ c ∧ G.Adj a' w := by
      by_cases hac : a = c
      · exact ⟨b, hb, fun he => hba (he.trans hac.symm), G.symmetric hwb⟩
      · exact ⟨a, ha, hac, G.symmetric hwa⟩
    have hTset (z : Fin n) (hz : z ∈ T.vertexList) (hs : S z) : z = c := by
      rcases hT z hz with hVmem | hUmem
      · obtain ⟨t, ht⟩ := (V.mem_vertexList z).mp hVmem
        exact False.elim (hV t (ht.symm ▸ hs))
      · obtain ⟨t, ht⟩ := (U.mem_vertexList z).mp hUmem
        have hfin : t = Fin.last f := Fin.ext (by
          have := t.isLt
          change t.val = f
          apply Classical.byContradiction
          intro h
          exact hU t (by omega) (ht.symm ▸ hs))
        exact ht.symm.trans (hfin ▸ U.last)
    let E := Graph.SimplePath.one ha'w
    have hdis (t s) (he : E.vertex t = T.vertex s) : E.vertex t = w := by
      by_cases ht : t = 0
      · have he' : E.vertex t = a' := by rw [ht]; exact E.first
        have he'' : T.vertex s = a' := he.symm.trans he'
        exact False.elim (ha'c (he''.symm.trans
          (hTset _ ((T.mem_vertexList _).mpr ⟨s, rfl⟩) (he''.symm ▸ ha'))))
      · have ht' : t = Fin.last 1 := Fin.ext (by
          have hne : t.val ≠ 0 := fun hz => ht (Fin.ext hz)
          have := t.isLt
          change t.val = 1
          omega)
        exact ht' ▸ E.last
    let W := E.join T hdis
    refine ⟨_, a', c, W, by omega, ha', hc, ha'c, W.interior_avoids_set S ?_⟩
    intro z hz hSz
    rcases (Graph.SimplePath.mem_join_iff E T hdis).mp hz with hE | hTmem
    · obtain ⟨t, ht⟩ := (E.mem_vertexList z).mp hE
      by_cases ht₀ : t = 0
      · exact Or.inl (ht.symm.trans (ht₀ ▸ E.first))
      · have ht' : t = Fin.last 1 := Fin.ext (by
          have hne : t.val ≠ 0 := fun hz => ht₀ (Fin.ext hz)
          have := t.isLt
          change t.val = 1
          omega)
        exact False.elim (hw ((ht.symm.trans (ht' ▸ E.last)) ▸ hSz))
    · exact Or.inr (hTset _ hTmem hSz)

/-- The alternating paths needed to extend a complete (4-by-(5 cut. -/
private def cut45Edge (u v : Fin 9) : Bool :=
  decide (u.val < 4) != decide (v.val < 4)

private def cut45PathLength (u v : Fin 9) : Nat :=
  (if u.val < 4 then 3 else 4) + (if v.val < 4 then 3 else 4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cut45_path_check : ∀ (u v : Fin 9), u ≠ v →
    checksPath cut45Edge u v (cut45PathLength u v)
      (finitePath cut45Edge u v (cut45PathLength u v)) = true := by decide

private theorem Graph.longCycle_of_cut45_ear {G : Graph n} (core : Fin 9 → Fin n)
    (hinj : Function.Injective core) (hcross : ∀ i j, cut45Edge i j = true → G.Adj (core i) (core j))
    {i j : Fin 9} (hne : i ≠ j) {l : Nat} (P : G.SimplePath l (core i) (core j))
    (hl : 0 < l) (hlong : 9 ≤ l + cut45PathLength j i)
    (hP : ∀ k, 0 < k.val → k.val < l → ¬ ∃ t, core t = P.vertex k) : G.HasLongCycle := by
  obtain ⟨Q, hQ⟩ := lift_checked_path core hinj cut45Edge hcross _ _ _ _ (cut45_path_check j i hne.symm)
  obtain ⟨cycle, hcycle, hedges⟩ := G.cycle_of_two_paths P Q hl
    (by unfold cut45PathLength; split <;> split <;> decide) (fun t u ht hu he => by
      by_cases hz : t.val = 0
      · have hzero : t = 0 := Fin.ext hz
        rw [hzero] at he
        have he' := P.first.symm.trans he
        have hfin := congrArg Fin.val (Q.injective (he'.symm.trans Q.last.symm))
        change u.val = cut45PathLength j i at hfin
        omega
      · obtain ⟨k, hk⟩ := hQ u
        exact hP t (by omega) ht ⟨k, hk.symm.trans he.symm⟩)
  exact ⟨_, hlong, cycle, hcycle, hedges⟩

/-- In a 2-connected graph of circumference at most eight, the complement
of the four-vertex side of a complete 4-by-5 cut is independent. -/
theorem Graph.independent_complement_of_cut45 {G : Graph n} (hc : G.IsTwoConnected)
    (hno : ¬ G.HasLongCycle) (core : Fin 9 → Fin n) (hinj : Function.Injective core)
    (hcross : ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → G.Adj (core i) (core j)) :
    G.HasIndependentSet (n - 4) := by
  classical
  let S (v : Fin n) := ∃ i, core i = v
  have hcross' (i j : Fin 9) (h : cut45Edge i j = true) : G.Adj (core i) (core j) := by
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp [cut45Edge, hi, hj] at h
    · exact hcross i j hi (by omega)
    · exact G.symmetric (hcross j i hj (by omega))
    · simp [cut45Edge, hi, hj] at h
  have hlower (i j : Fin 9) : 6 ≤ cut45PathLength j i := by
    unfold cut45PathLength
    split <;> split <;> decide
  have hlarge (i j : Fin 9) (hi : 4 ≤ i.val) : 7 ≤ cut45PathLength j i := by
    unfold cut45PathLength
    simp only [ite_eq_right (show ¬ i.val < 4 by omega)]
    split <;> decide
  have houtside (u v : Fin n) (hu : ¬ S u) (hv : ¬ S v) : ¬ G.Adj u v := by
    intro huv
    obtain ⟨l, a, b, P, hl, ⟨i, hi⟩, ⟨j, hj⟩, hab, hP⟩ :=
      G.long_ear_of_external_edge hc S hu hv huv (a₀ := core 0) (b₀ := core 1)
        ⟨0, rfl⟩ ⟨1, rfl⟩ (fun h => by have := hinj h; contradiction)
    subst a
    subst b
    exact hno (G.longCycle_of_cut45_ear core hinj hcross' (fun he => hab (congrArg core he)) P
      (by omega) (by have := hlower i j; omega) hP)
  have hright (i : Fin 9) (hi : 4 ≤ i.val) (v : Fin n) (hv : ¬ S v) : ¬ G.Adj (core i) v := by
    intro h
    have hne : core 0 ≠ core i := fun he => by
      have h' := congrArg Fin.val (hinj he)
      change 0 = i.val at h'
      omega
    obtain ⟨e, b, Q, ⟨j, rfl⟩, havoid, hQ⟩ :=
      G.path_to_set_avoiding hc S (fun he => hv ⟨i, he.symm⟩) hne ⟨0, rfl⟩
    have hji : j ≠ i := fun he => havoid (Fin.last e) (Q.last.trans (congrArg core he))
    have he : 0 < e := Q.length_positive (fun he => hv ⟨j, he.symm⟩)
    let E := Graph.SimplePath.one h
    have hdis (t k) (heq : E.vertex t = Q.vertex k) : E.vertex t = v := by
      by_cases ht : t = 0
      · exact False.elim (havoid k (heq.symm.trans (ht ▸ E.first)))
      · have ht' : t = Fin.last 1 := Fin.ext (by
          have hn : t.val ≠ 0 := fun hz => ht (Fin.ext hz)
          have := t.isLt
          change t.val = 1
          omega)
        exact ht' ▸ E.last
    let P := E.join Q hdis
    apply hno
    refine G.longCycle_of_cut45_ear core hinj hcross' hji.symm P (by omega)
      (by have := hlarge i j hi; omega) ?_
    intro k hk kl
    have hk' : 1 ≤ k.val := by omega
    rw [Graph.SimplePath.join_vertex_right _ _ _ _ hk']
    exact hQ _ (by change k.val - 1 < e; omega)
  let left := (List.finRange 4).map fun i => core ⟨i.val, by have := i.isLt; omega⟩
  let keep := (List.finRange n).filter fun x => !left.contains x
  have hleft (i : Fin 9) (hi : i.val < 4) : core i ∈ left :=
    List.mem_map.mpr ⟨⟨i.val, hi⟩, List.mem_finRange _, rfl⟩
  have hkeep : n - 4 ≤ keep.length := by
    have hsub : List.finRange n ⊆ left ++ keep := by
      intro v _
      by_cases h : v ∈ left
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (by simp [keep, h]))
    have hlen := (List.nodup_finRange n).length_le_of_subset hsub
    simp only [List.length_finRange, List.length_append, left, List.length_map] at hlen
    omega
  refine G.hasIndependentSet_of_list keep ((List.nodup_finRange n).filter _) hkeep ?_
  intro u hu v hv hadj
  have hu' : u ∉ left := by simpa [keep] using hu
  have hv' : v ∉ left := by simpa [keep] using hv
  by_cases hSu : S u <;> by_cases hSv : S v
  · obtain ⟨i, rfl⟩ := hSu
    obtain ⟨j, rfl⟩ := hSv
    have hi : 4 ≤ i.val := by
      apply Classical.byContradiction
      intro h
      exact hu' (hleft i (by omega))
    have hj : 4 ≤ j.val := by
      apply Classical.byContradiction
      intro h
      exact hv' (hleft j (by omega))
    have hne : i ≠ j := fun he => G.loopless _ (he ▸ hadj)
    apply hno
    refine G.longCycle_of_cut45_ear core hinj hcross' hne (Graph.SimplePath.one hadj)
      (by decide) (by simp [cut45PathLength, show ¬ i.val < 4 by omega, show ¬ j.val < 4 by omega]) ?_
    intro t ht hl
    omega
  · obtain ⟨i, rfl⟩ := hSu
    exact hright i (by
      apply Classical.byContradiction
      intro h
      exact hu' (hleft i (by omega))) v hSv hadj
  · obtain ⟨i, rfl⟩ := hSv
    exact hright i (by
      apply Classical.byContradiction
      intro h
      exact hv' (hleft i (by omega))) u hSu (G.symmetric hadj)
  · exact houtside u v hSu hSv hadj

private theorem Graph.cut45_of_dense_order_nine {G : Graph 9}
    (hno : ¬ G.HasLongCycle) (hd : 26 ≤ G.edgeCount)
    (hdeg : ∀ x, 4 ≤ G.degreeIn (List.finRange 9) x) :
    ∃ f : Fin 9 → Fin 9, Function.Injective f ∧
      ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → G.Adj (f i) (f j) := by
  classical
  obtain ⟨H, hsub, hn, hs⟩ := G.exists_longCycleSaturated_superset hno
  let deg := H.degreeIn (List.finRange 9)
  have hmin (u : Fin 9) : 4 ≤ deg u := by
    have hdeg' : G.degreeIn (List.finRange 9) u ≤ deg u := by
      unfold deg Graph.degreeIn
      simp only [List.countP_eq_length_filter]
      have hn' : ((List.finRange 9).filter fun v => decide (G.Adj u v)).Nodup :=
        (List.nodup_finRange 9).filter _
      apply hn'.length_le_of_subset
      intro v hv
      obtain ⟨hm, ha⟩ := List.mem_filter.mp hv
      exact List.mem_filter.mpr ⟨hm, decide_eq_true (hsub _ _ (of_decide_eq_true ha))⟩
    exact Nat.le_trans (hdeg u) hdeg'
  have huniversal {u v : Fin 9} (hu : 4 < deg u) (hne : u ≠ v) : H.Adj u v := by
    apply Classical.byContradiction
    intro ha
    obtain ⟨d, h8, ⟨P⟩⟩ := hs u v hne ha
    have horder := P.order_le
    have hsubset : List.finRange 9 ⊆ P.vertexList := by
      intro z hz
      apply Classical.byContradiction
      intro h
      have hnodup := List.nodup_cons.mpr ⟨h, P.vertexList_nodup⟩
      have hle := hnodup.length_le_of_subset (show z :: P.vertexList ⊆ List.finRange 9 from fun a _ =>
        List.mem_finRange a)
      simp only [List.length_cons, Graph.SimplePath.vertexList, List.length_map, List.length_finRange] at hle
      omega
    have hdu := H.degreeIn_le_of_subset (List.nodup_finRange 9) hsubset u
    have hdv := H.degreeIn_le_of_subset (List.nodup_finRange 9) hsubset v
    change deg u ≤ _ at hdu
    change deg v ≤ _ at hdv
    have hmv := hmin v
    exact hn (H.longCycle_of_path_endpoint_degree_sum_gt P h8 (by omega))
  let high := (List.finRange 9).filter fun u => decide (4 < deg u)
  let low := (List.finRange 9).filter fun u => !decide (4 < deg u)
  have hdegree (u : Fin 9) : deg u = if 4 < deg u then 8 else 4 := by
    by_cases h : 4 < deg u
    · have d := H.degreeIn_eq_length_of_adj ((List.finRange 9).erase u) u
        (fun v hv => huniversal h (((List.nodup_finRange 9).mem_erase_iff.mp hv).1.symm))
      have deq := (List.perm_cons_erase (List.mem_finRange u)).countP_eq
        (fun v => decide (H.Adj u v))
      have hdeq : deg u = H.degreeIn ((List.finRange 9).erase u) u := by
        simpa only [deg, Graph.degreeIn, List.countP_cons, decide_eq_true_eq, H.loopless, ite_false,
          Nat.add_zero] using deq
      have he : deg u = 8 := by
        rw [hdeq, d, List.length_erase_of_mem (List.mem_finRange u), List.length_finRange]
      rw [he]
      decide
    · have h' := hmin u
      simp [h]
      omega
  have hsum (xs : List (Fin 9)) :
      (xs.map deg).sum = 4 * xs.length + 4 * (xs.filter (fun u => decide (4 < deg u))).length := by
    induction xs with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ih]
      have hu := hdegree u
      by_cases h : 4 < deg u <;> simp [h] at hu ⊢ <;> omega
  have hpairs := H.degree_sum (List.finRange 9)
  change ((List.finRange 9).map deg).sum = _ at hpairs
  rw [hsum, H.edgeCountIn_finRange, List.length_finRange] at hpairs
  change 4 * 9 + 4 * high.length = 2 * H.edgeCount at hpairs
  have hh : high.length ≤ 4 := by
    have haslow : ∃ u : Fin 9, ¬ 4 < deg u := by
      apply Classical.byContradiction
      intro h
      apply hn
      have ht : ∀ i : Fin 9, i ≠ cycleStep i 1 := by decide
      exact ⟨9, Nat.le_refl _, id, fun _ _ h => h, fun i =>
        huniversal (Classical.byContradiction fun he => h ⟨i, he⟩) (ht i)⟩
    obtain ⟨u, hu⟩ := haslow
    have hu' : deg u = 4 := by simpa [hu] using hdegree u
    have hall := H.degreeIn_eq_length_of_adj high u (fun v hv => by
      have hv' : 4 < deg v := of_decide_eq_true (List.mem_filter.mp hv).2
      exact H.symmetric (huniversal hv' (fun he => hu (he ▸ hv'))))
    calc
      high.length = H.degreeIn high u := hall.symm
      _ ≤ deg u := H.degreeIn_le_of_subset ((List.nodup_finRange 9).filter _)
        (fun _ h => (List.mem_filter.mp h).1) u
      _ = 4 := hu'
  have hcount := Graph.edgeCount_le_of_edge_subset hsub
  have hhigh : high.length = 4 := by omega
  have heq : ∀ u v, H.Adj u v → G.Adj u v := by
    intro u v h
    apply Classical.byContradiction
    intro h'
    have := Graph.edgeCount_lt_of_proper_edge_subset hsub h' h
    omega
  have hlen : (high ++ low).length = 9 := by
    have := List.length_eq_countP_add_countP (fun u => decide (4 < deg u)) (l := List.finRange 9)
    simpa only [List.length_finRange, List.countP_eq_length_filter, List.length_append,
      decide_not, Bool.decide_coe, high, low] using this.symm
  have hnodup : (high ++ low).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _, (List.nodup_finRange _).filter _, ?_⟩
    intro u hu v hv he
    subst v
    have h : 4 < deg u := of_decide_eq_true (List.mem_filter.mp hu).2
    have h' := (List.mem_filter.mp hv).2
    simp [h] at h'
  let f (i : Fin 9) := (high ++ low)[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := fun _ _ h => Fin.ext (hnodup.eq_of_getElem_eq _ _ h)
  refine ⟨f, hf, fun i j hi hj => heq _ _ (huniversal ?_ (fun h => by
    have hv := congrArg Fin.val (hf h)
    omega))⟩
  have hpos : i.val < high.length := by omega
  have hmem : f i ∈ high := by
    change (high ++ low)[i.val] ∈ high
    rw [List.getElem_append_left hpos]
    exact List.getElem_mem _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

/-- At equality, peeling to nine vertices leaves 26 edges and minimum
degree four. The saturated nine-vertex graph then has four universal vertices. -/
private theorem Graph.cut45_of_empty_core_at_edge_bound {G : Graph n}
    (hn : 9 ≤ n) (hno : ¬ G.HasLongCycle)
    (hd : 4 * n - 10 ≤ G.edgeCount)
    (core : G.DegreeCore 4 (List.finRange n)) (he : core.vertices = []) :
    ∃ f : Fin 9 → Fin n, Function.Injective f ∧
      ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → G.Adj (f i) (f j) := by
  classical
  obtain ⟨f, hf, hcount⟩ := core.exists_dense_subset he 9 hn
  let H := G.induced f
  have hdense : 26 ≤ H.edgeCount := by change G.edgeCount ≤ H.edgeCount + 4 * (n - 9) at hcount; omega
  have hnoH : ¬ H.HasLongCycle := fun h =>
    hno (Graph.longCycle_of_induced (b := ⟨9, f, hf⟩) h)
  let xs := (List.finRange 9).map f
  have hxs : xs.Nodup := (List.nodup_finRange 9).map _ (fun _ _ hn he => hn (hf he))
  have hxcount : H.edgeCount = G.edgeCountIn xs := by
    rw [← H.edgeCountIn_finRange, Graph.edgeCountIn_induced]
  have hdeg (i : Fin 9) : 4 ≤ H.degreeIn (List.finRange 9) i := by
    have hmem : f i ∈ xs := List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
    have hsplit := G.edgeCountIn_erase hmem
    have hlen : (xs.erase (f i)).length = 8 := by
      rw [List.length_erase_of_mem hmem]
      simp [xs]
    have hb := core.edgeCountIn_le_budget he (hxs.sublist List.erase_sublist)
      (xs := xs.erase (f i)) (fun _ _ => List.mem_finRange _)
    rw [hlen, deletionBudget_four (by decide : 4 ≤ 8)] at hb
    rw [Graph.degreeIn_induced]
    change 4 ≤ G.degreeIn xs (f i)
    omega
  obtain ⟨g, hg, hcross⟩ := H.cut45_of_dense_order_nine hnoH hdense hdeg
  exact ⟨f ∘ g, hf.comp hg, hcross⟩

theorem Graph.independent_set_at_kopylov_bound {G : Graph n}
    (hn : 10 ≤ n) (hc : G.IsTwoConnected) (hno : ¬ G.HasLongCycle)
    (hd : 4 * n - 10 ≤ G.edgeCount) : G.HasIndependentSet (n - 4) := by
  obtain ⟨H, hsub, havoid, hsat⟩ := G.exists_longCycleSaturated_superset hno
  have hcH := Graph.twoConnected_of_edge_subset hsub hc
  have hdH := Nat.le_trans hd (Graph.edgeCount_le_of_edge_subset hsub)
  obtain ⟨core⟩ := H.exists_degreeCore 4 (List.finRange n) (List.nodup_finRange n)
  have he := H.fourCore_empty_above_stability_threshold (kopylovPathLemmaNine n) hn
    hcH havoid hsat (by omega) core
  obtain ⟨f, hf, hcross⟩ := H.cut45_of_empty_core_at_edge_bound (by omega) havoid hdH core he
  obtain ⟨vertices, hinj, hstable⟩ := H.independent_complement_of_cut45 hcH havoid f hf hcross
  exact ⟨vertices, hinj, fun u v h => hstable u v (hsub _ _ h)⟩

private theorem Graph.degree_outside_block {G : Graph n} (D : G.BlockDecomposition)
    (b : VertexSubset n) (hb : b ∈ D.blocks) (x : Fin n) (hx : ∀ i, b.vertex i ≠ x) :
    G.degreeIn (List.finRange n) x + b.order ≤ n := by
  classical
  let inside := (List.finRange b.order).map b.vertex
  let hit := inside.filter fun y => decide (G.Adj x y)
  let miss := inside.filter fun y => !decide (G.Adj x y)
  let neighbours := (List.finRange n).filter fun y => decide (G.Adj x y)
  have hinside : inside.Nodup := (List.nodup_finRange _).map _
    (fun _ _ h he => h (b.injective he))
  have hh (u v) (hu : u ∈ hit) (hv : v ∈ hit) : u = v := by
    obtain ⟨hu', ha⟩ := List.mem_filter.mp hu
    obtain ⟨hv', hc⟩ := List.mem_filter.mp hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv'
    exact congrArg b.vertex (D.outside_attachment b hb x hx i j
      (of_decide_eq_true ha) (of_decide_eq_true hc))
  have hhit : hit.length ≤ 1 := by
    have hn : hit.Nodup := hinside.filter _
    cases he : hit with
    | nil => simp
    | cons u rest =>
      have hsub : hit ⊆ [u] := fun v hv =>
        List.mem_singleton.mpr (hh v u hv (he.symm ▸ List.mem_cons_self))
      have hle := hn.length_le_of_subset hsub
      rw [he] at hle
      exact hle
  have hcount : inside.length = hit.length + miss.length := by
    simpa only [hit, miss, List.countP_eq_length_filter, decide_not, Bool.decide_coe] using
      (List.length_eq_countP_add_countP (fun y => decide (G.Adj x y)) (l := inside))
  have hmiss : (x :: miss).Nodup := List.nodup_cons.mpr ⟨fun h => by
    obtain ⟨i, _, he⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact hx i he, hinside.filter _⟩
  have hn : (neighbours ++ x :: miss).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _, hmiss, ?_⟩
    intro u hu v hv he
    subst v
    have ha := of_decide_eq_true (List.mem_filter.mp hu).2
    rcases List.mem_cons.mp hv with h | h
    · exact G.loopless x (h ▸ ha)
    · simpa [ha] using (List.mem_filter.mp h).2
  have hle := hn.length_le_of_subset (show neighbours ++ x :: miss ⊆ List.finRange n from
    fun y _ => List.mem_finRange y)
  have he : neighbours.length = G.degreeIn (List.finRange n) x := by
    simp only [neighbours, Graph.degreeIn, List.countP_eq_length_filter]
  simp only [List.length_append, List.length_cons, List.length_finRange, he] at hle
  simp only [inside, List.length_map, List.length_finRange] at hcount
  omega

private theorem Graph.twoConnected_of_spanning_block {G : Graph n} (b : VertexSubset n)
    (hsize : b.order = n) (hc : (G.induced b.vertex).IsTwoConnected) : G.IsTwoConnected := by
  classical
  have hsurj (x : Fin n) : ∃ i, b.vertex i = x := by
    let img := (List.finRange b.order).map b.vertex
    have hnodup : img.Nodup := (List.nodup_finRange _).map _
      (fun _ _ h he => h (b.injective he))
    apply Classical.byContradiction
    intro hn
    have hlo : x ∉ img := fun hx => by
      obtain ⟨i, _, he⟩ := List.mem_map.mp hx
      exact hn ⟨i, he⟩
    have h := (List.nodup_cons.mpr ⟨hlo, hnodup⟩).length_le_of_subset
      (show x :: img ⊆ List.finRange n from fun u _ => List.mem_finRange u)
    simp [img, hsize] at h
    omega
  refine ⟨hsize ▸ hc.1, ?_⟩
  intro removed x y hx hy
  obtain ⟨r, rfl⟩ := hsurj removed
  obtain ⟨u, rfl⟩ := hsurj x
  obtain ⟨v, rfl⟩ := hsurj y
  obtain ⟨d, P, hP⟩ := hc.2 r u v (fun h => hx (congrArg b.vertex h))
    (fun h => hy (congrArg b.vertex h))
  exact ⟨d, P.liftInduced b.vertex b.injective, fun i h => hP i (b.injective h)⟩

/-- In the dense four-core, every proper block misses at least four
vertices. This makes the total block budget smaller than the density. -/
theorem Graph.twoConnected_of_dense_four_core {G : Graph n} (hn : n ≤ 12)
    (hdegree : ∀ x, 4 ≤ G.degreeIn (List.finRange n) x) (hdense : 3 * n - 1 ≤ G.edgeCount)
    (core : G.DegreeCore 4 (List.finRange n)) (hempty : core.vertices = []) :
    9 ≤ n → G.IsTwoConnected := by
  intro hnine
  apply Classical.byContradiction
  intro hno
  obtain ⟨D⟩ := G.exists_blockDecomposition
  have hblock (b : VertexSubset n) (hb : b ∈ D.blocks) : b.order ≤ 8 := by
    have hle := b.order_le
    by_cases h : b.order = n
    · have hc : (G.induced b.vertex).IsTwoConnected :=
        (D.connected b hb).resolve_left (by omega)
      exact False.elim (hno (G.twoConnected_of_spanning_block b h hc))
    · obtain ⟨outside, _, hdisj⟩ := b.choose_outside (k := 1) (by omega)
      have hcap := G.degree_outside_block D b hb (outside 0) (fun i => hdisj i 0)
      have hlo := hdegree (outside 0)
      omega
  have hedge (b : VertexSubset n) (hb : b ∈ D.blocks) :
      7 * (G.induced b.vertex).edgeCount ≤ 22 * (b.order - 1) := by
    obtain ⟨bc⟩ := (G.induced b.vertex).exists_degreeCore 4
      (List.finRange b.order) (List.nodup_finRange _)
    have he := core.induced_empty hempty b.vertex b.injective bc
    have hcap := bc.edgeCountIn_le_budget he (List.nodup_finRange _) (fun _ h => h)
    rw [Graph.edgeCountIn_finRange, List.length_finRange] at hcap
    have verify : ∀ s : Fin 9, 7 * deletionBudget 4 s.val ≤ 22 * (s.val - 1) := by decide
    have h := verify ⟨b.order, by have := hblock b hb; omega⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ hcap) h
  have hsum (bs : List (VertexSubset n)) (hsub : bs ⊆ D.blocks) :
      7 * (bs.map fun b => (G.induced b.vertex).edgeCount).sum ≤
        22 * (bs.map fun b => b.order - 1).sum := by
    induction bs with
    | nil => simp
    | cons b rest ih =>
      have h₁ := hedge b (hsub (by simp))
      have h₂ := ih (fun _ hm => hsub (List.mem_cons_of_mem _ hm))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega
  have hbudget := D.vertex_budget
  have hsum' := hsum D.blocks (fun _ h => h)
  rw [← D.edge_sum] at hsum'
  omega

theorem Graph.exists_dense_four_core {G : Graph 12} (hdense : 35 ≤ G.edgeCount)
    (core : G.DegreeCore 4 (List.finRange 12)) (hempty : core.vertices = []) :
    ∃ m, 9 ≤ m ∧ m ≤ 12 ∧ ∃ f : Fin m → Fin 12, Function.Injective f ∧
      (G.induced f).IsTwoConnected ∧ 3 * m - 1 ≤ (G.induced f).edgeCount ∧
      ∀ x, 4 ≤ (G.induced f).degreeIn (List.finRange m) x := by
  obtain ⟨high⟩ := G.exists_degreeCore 3 (List.finRange 12) (List.nodup_finRange _)
  let m := high.vertices.length
  have hm : m ≤ 12 := by
    simpa using high.nodup.length_le_of_subset high.subset
  have hbudget := high.refined_budget
  rw [G.edgeCountIn_finRange, List.length_finRange] at hbudget
  have hcap := core.edgeCountIn_le_budget hempty high.nodup high.subset
  have hlo : 9 ≤ m := by
    apply Classical.byContradiction
    intro hn
    have verify : ∀ s : Fin 9, deletionBudget 4 s.val + deletionBudget 3 12 <
        35 + deletionBudget 3 s.val := by decide
    have h := verify ⟨m, by omega⟩
    change deletionBudget 4 m + deletionBudget 3 12 < 35 + deletionBudget 3 m at h
    change G.edgeCount + deletionBudget 3 m ≤ G.edgeCountIn high.vertices + _ at hbudget
    change G.edgeCountIn high.vertices ≤ deletionBudget 4 m at hcap
    omega
  let f (i : Fin m) := high.vertices[i.val]'i.isLt
  have hf : Function.Injective f := fun _ _ h => Fin.ext (high.nodup.eq_of_getElem_eq _ _ h)
  have hmap : (List.finRange m).map f = high.vertices := by
    apply List.ext_getElem
    · simp [m]
    · intro i hi hj
      simp [f]
  let H := G.induced f
  have heq : H.edgeCount = G.edgeCountIn high.vertices := by
    rw [← Graph.edgeCountIn_finRange, Graph.edgeCountIn_induced, hmap]
  have hd : 3 * m - 1 ≤ H.edgeCount := by
    have hb := high.budget
    rw [G.edgeCountIn_finRange, List.length_finRange, ← heq] at hb
    change G.edgeCount ≤ H.edgeCount + 3 * (12 - m) at hb
    omega
  have hmin (x : Fin m) : 4 ≤ H.degreeIn (List.finRange m) x := by
    rw [Graph.degreeIn_induced, hmap]
    exact high.min_degree (f x) (List.getElem_mem x.isLt)
  obtain ⟨c⟩ := H.exists_degreeCore 4 (List.finRange m) (List.nodup_finRange _)
  exact ⟨m, hlo, hm, f, hf, H.twoConnected_of_dense_four_core hm hmin hd c
    (core.induced_empty hempty f hf c) hlo, hd, hmin⟩

/-- An order-13 block with at least 39 edges and empty core has an
induced order-12 subgraph with at least 35 edges and empty core. The
equality case (38 edges) already supplies the cut. -/
def DenseOrderTwelveCut45 : Prop :=
  ∀ G : Graph 12, ¬ G.HasLongCycle → 35 ≤ G.edgeCount → G.edgeCount < 38 →
    ∀ core : G.DegreeCore 4 (List.finRange 12), core.vertices = [] →
      ∃ f : Fin 9 → Fin 12, Function.Injective f ∧
        ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → G.Adj (f i) (f j)

/-- The remaining part of the dense-core route has at most four vertices
outside a specified eight-cycle. Order nine follows from the equality proof. -/
def DenseEightCycleCut45 : Prop :=
  ∀ (m : Nat) (G : Graph m), 10 ≤ m → m ≤ 12 → G.IsTwoConnected →
    (∀ x, 4 ≤ G.degreeIn (List.finRange m) x) →
    3 * m - 1 ≤ G.edgeCount → ¬ G.HasLongCycle →
    ∀ (cycle : Fin 8 → Fin m), Function.Injective cycle →
      (∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) →
      ∃ f : Fin 9 → Fin m, Function.Injective f ∧
        ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → G.Adj (f i) (f j)

/-- The exterior is independent and has a common parity class of neighbours
on the eight-cycle. The other parity class is independent as well, so
the edge budget forces five common neighbours of the first class. -/
theorem denseEightCycleCut45 : DenseEightCycleCut45 := by
  classical
  intro m G hlo hhi hc deg hd hno c hinj edges
  have independent := G.eightCycle_exterior_independent hhi hc deg hd c hinj edges hno
  have contactCount (u : Fin m) (hu : ∀ i, u ≠ c i) : 4 ≤ G.neighbourCountOn c u := by
    have cap := G.outside_degree_add_bound c u [] (by
      intro v hv
      apply Or.inl
      apply Classical.byContradiction
      intro hn
      exact independent u v hu (fun i e => hn ⟨i, e.symm⟩) hv)
    simpa using Nat.le_trans (deg u) cap
  obtain ⟨outer, _, fresh⟩ :=
    (show VertexSubset m from ⟨8, c, hinj⟩).choose_outside (k := 1) (by change 8 + 1 ≤ m; omega)
  let x := outer 0
  have hx (i : Fin 8) : x ≠ c i := (fresh i 0).symm
  obtain ⟨p, hp⟩ := G.rim_contacts_form_parity c hinj edges hno hx (contactCount x hx)
  have same (y : Fin m) (hy : ∀ i, y ≠ c i) :
      ∀ i, G.Adj y (c i) ↔ i.val % 2 = p.toNat := by
    by_cases hyx : y = x
    · simpa [hyx] using hp
    obtain ⟨q, hq⟩ := G.rim_contacts_form_parity c hinj edges hno hy (contactCount y hy)
    by_cases he : q = p
    · simpa [he] using hq
    exfalso
    apply hno
    cases p <;> cases q
    · exact False.elim (he rfl)
    · exact G.rim_mixed_parities_long_cycle c hinj edges (Ne.symm hyx) hx hy
        (fun i => (hp i).mpr) (fun i => (hq i).mpr)
    · exact G.rim_mixed_parities_long_cycle c hinj edges hyx hy hx
        (fun i => (hq i).mpr) (fun i => (hp i).mpr)
    · exact False.elim (he rfl)
  let index (i : Fin 4) : Fin 8 :=
    ⟨2 * i.val + p.toNat, by have := i.isLt; cases p <;> simp <;> omega⟩
  let a := c ∘ index
  have ainj : Function.Injective a := by
    intro i j he
    have eq := congrArg Fin.val (hinj he)
    change 2 * i.val + p.toNat = 2 * j.val + p.toNat at eq
    exact Fin.ext (by omega)
  have low (i : Fin 8) (hi : ∀ j, c i ≠ a j) : i.val % 2 ≠ p.toNat := by
    intro h
    have cover : ∀ (q : Bool) (i : Fin 8), i.val % 2 = q.toNat →
        ∃ j : Fin 4, 2 * j.val + q.toNat = i.val := by decide
    obtain ⟨j, eq⟩ := cover p i h
    exact hi j (congrArg c (Fin.ext eq).symm)
  have opposite := G.rim_opposite_side_independent c hinj edges hno hx p (fun i => (hp i).mpr)
  apply G.cut45_of_independent_complement a ainj hd
  intro u v hu hv
  by_cases he : ∃ i, c i = u <;> by_cases hf : ∃ i, c i = v
  · obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := hf
    exact opposite i j (low i hu) (low j hv)
  · obtain ⟨i, rfl⟩ := he
    intro adj
    exact low i hu ((same v (fun j eq => hf ⟨j, eq.symm⟩) i).mp (G.symmetric adj))
  · obtain ⟨j, rfl⟩ := hf
    intro adj
    exact low j hv ((same u (fun i eq => he ⟨i, eq.symm⟩) j).mp adj)
  · exact independent u v
      (fun i eq => he ⟨i, eq.symm⟩) (fun j eq => hf ⟨j, eq.symm⟩)

theorem denseOrderTwelveCut45_of_eightCycle (hc : DenseEightCycleCut45) :
    DenseOrderTwelveCut45 := by
  intro G hno hd _ core he
  obtain ⟨m, h₉, h₁₂, f, hf, hconn, hdense, hmin⟩ := G.exists_dense_four_core hd core he
  let H := G.induced f
  have hn : ¬ H.HasLongCycle := fun h => hno (Graph.longCycle_of_induced (b := ⟨m, f, hf⟩) h)
  have cut : ∃ g : Fin 9 → Fin m, Function.Injective g ∧
      ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → H.Adj (g i) (g j) := by
    by_cases h : m = 9
    · subst m
      exact Graph.cut45_of_dense_order_nine hn hdense hmin
    · obtain ⟨cycle, hi, hedge⟩ := H.eightCycle_of_minDegreeFour h₉ hconn hmin hn
      exact hc m H (by omega) h₁₂ hconn hmin hdense hn cycle hi hedge
  obtain ⟨g, hg, hcross⟩ := cut
  exact ⟨f ∘ g, hf.comp hg, hcross⟩

theorem cycle10_ramsey13_of_dense_order_twelve_cut45 (stable : DenseOrderTwelveCut45) :
    Cycle10Ramsey13 := by
  refine cycle10_ramsey13_of_dense_block_bounds
    (fun _ hlo _ hc hn => Graph.kopylov_nine hlo hc hn) ?_ Graph.exists_blockDecomposition
  intro m G hlo hhi hc hno hd
  by_cases h : m = 12
  · subst m
    exact Graph.independent_set_at_kopylov_bound (by decide) hc hno (by omega)
  have hm : m = 13 := by omega
  subst m
  obtain ⟨H, hsub, havoid, hsat⟩ := G.exists_longCycleSaturated_superset hno
  have hcH := Graph.twoConnected_of_edge_subset hsub hc
  have hdH : 39 ≤ H.edgeCount := Nat.le_trans hd (Graph.edgeCount_le_of_edge_subset hsub)
  have hinder : H.HasIndependentSet 9 := by
    by_cases hmax : 42 ≤ H.edgeCount
    · exact Graph.independent_set_at_kopylov_bound (by decide) hcH havoid hmax
    · obtain ⟨core⟩ := H.exists_degreeCore 4 (List.finRange 13) (List.nodup_finRange 13)
      have he := H.fourCore_empty_above_stability_threshold (kopylovPathLemmaNine 13)
        (by decide) hcH havoid hsat (by omega) core
      obtain ⟨f, hf, hcount⟩ := core.exists_dense_subset he 12 (by decide)
      let J := H.induced f
      have hnoJ : ¬ J.HasLongCycle := fun h =>
        havoid (Graph.longCycle_of_induced (b := ⟨12, f, hf⟩) h)
      obtain ⟨Jcore⟩ := J.exists_degreeCore 4 (List.finRange 12) (List.nodup_finRange 12)
      have hempty := core.induced_empty he f hf Jcore
      have hcut : ∃ g : Fin 9 → Fin 12, Function.Injective g ∧
          ∀ i j : Fin 9, i.val < 4 → 4 ≤ j.val → J.Adj (g i) (g j) := by
        by_cases hlarge : 38 ≤ J.edgeCount
        · exact J.cut45_of_empty_core_at_edge_bound (by decide) hnoJ hlarge Jcore hempty
        · change H.edgeCount ≤ J.edgeCount + 4 at hcount
          exact stable J hnoJ (by omega) (by omega) Jcore hempty
      obtain ⟨g, hg, hcross⟩ := hcut
      exact H.independent_complement_of_cut45 hcH havoid (f ∘ g) (hf.comp hg) hcross
  obtain ⟨vertices, hinj, hstable⟩ := hinder
  exact ⟨vertices, hinj, fun u v h => hstable u v (hsub _ _ h)⟩

theorem denseOrderTwelveCut45 : DenseOrderTwelveCut45 :=
  denseOrderTwelveCut45_of_eightCycle denseEightCycleCut45

theorem cycle10_ramsey13 : Cycle10Ramsey13 :=
  cycle10_ramsey13_of_dense_order_twelve_cut45 denseOrderTwelveCut45

theorem no_independent_fifteen (paint : EdgeColouring 33)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ MonochromaticC9 paint)
    (red : Fin 3) : ¬ (colourGraph paint hsym red).HasIndependentSet 15 :=
  no_independent_fifteen_of_cycle10_ramsey13 cycle10_ramsey13 paint hsym havoid red

/-- The remaining stability case for the bicolour argument. The saturated
graph has empty 4-core, so the nonempty-core argument cannot classify it. -/
def EmptyCoreStability13 : Prop :=
  ∀ (m : Nat) (G : Graph m), 12 ≤ m → m ≤ 13 → G.IsTwoConnected →
    ¬ G.HasLongCycle → G.IsLongCycleSaturated → 3 * m - 3 < G.edgeCount →
    ∀ core : G.DegreeCore 4 (List.finRange m), core.vertices = [] →
      G.HasIndependentSet (m - 4)

theorem longCycleBounds13_of_path_lemma_and_empty_core
    (pathLemma : ∀ n, n ≤ 13 → KopylovPathLemmaNine n) (stable : EmptyCoreStability13) : LongCycleBounds13 := by
  constructor
  · exact fun _ h₉ hhi hconn hno => Graph.kopylov_nine_of_path_lemma (pathLemma _ hhi) h₉ hconn hno
  · intro m G hlo hhi hconn hno hd
    obtain ⟨H, hsub, havoid, hsat⟩ := G.exists_longCycleSaturated_superset hno
    have hconnH := Graph.twoConnected_of_edge_subset hsub hconn
    have hdense := Nat.lt_of_lt_of_le hd (Graph.edgeCount_le_of_edge_subset hsub)
    obtain ⟨core⟩ := H.exists_degreeCore 4 (List.finRange m) (List.nodup_finRange m)
    have he := H.fourCore_empty_above_stability_threshold (pathLemma m hhi) (by omega)
      hconnH havoid hsat hdense core
    obtain ⟨vertices, hi, hadj⟩ := stable m H hlo hhi hconnH havoid hsat hdense core he
    exact ⟨vertices, hi, fun u v h => hadj u v (hsub _ _ h)⟩

theorem cycle10_ramsey13_of_path_lemma_and_empty_core
    (pathLemma : ∀ n, n ≤ 13 → KopylovPathLemmaNine n) (stable : EmptyCoreStability13) : Cycle10Ramsey13 :=
  cycle10_ramsey13_of_kopylov_bounds (longCycleBounds13_of_path_lemma_and_empty_core pathLemma stable)

theorem no_independent_fifteen_of_path_lemma_and_empty_core
    (pathLemma : ∀ n, n ≤ 13 → KopylovPathLemmaNine n) (stable : EmptyCoreStability13)
    (paint : EdgeColouring 33) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ MonochromaticC9 paint) (red : Fin 3) :
    ¬ (colourGraph paint hsym red).HasIndependentSet 15 :=
  no_independent_fifteen_of_kopylov_bounds
    (longCycleBounds13_of_path_lemma_and_empty_core pathLemma stable) paint hsym havoid red

#print axioms Graph.longCycle_of_overlapping_endpoint_neighbours
#print axioms kopylovPathLemmaNine_of_separated
#print axioms Graph.longCycle_of_separated_endpoint_neighbours
#print axioms Graph.kopylov_nine
#print axioms Graph.longCycle_of_path_endpoint_degree_sum_gt
#print axioms Graph.kopylov_order_nine
#print axioms Graph.nonempty_fourCore_bound
#print axioms Graph.kopylov_nine_of_path_lemma
#print axioms Graph.fourCore_empty_above_stability_threshold
#print axioms Graph.independent_complement_of_cut45
#print axioms Graph.independent_set_at_kopylov_bound
#print axioms Graph.eightCycle_ear_bound
#print axioms Graph.eightCycle_outside_path_bound
#print axioms Graph.exists_dense_four_core
#print axioms Graph.eightCycle_exterior_independent
#print axioms denseEightCycleCut45
#print axioms denseOrderTwelveCut45
#print axioms cycle10_ramsey13
#print axioms no_independent_fifteen
#print axioms denseOrderTwelveCut45_of_eightCycle
#print axioms cycle10_ramsey13_of_dense_order_twelve_cut45
#print axioms cycle10_ramsey13_of_path_lemma_and_empty_core
#print axioms no_independent_fifteen_of_path_lemma_and_empty_core

end RamseyC9
