module
import all RamseyC9.ShortCircumference

namespace RamseyC9

/-- The forward shifts of the first attachment set by up to one more
than the length of an exterior path are disjoint from the other
attachment set. The first two shifts are disjoint, and each later
shift increases their union while a neighbour of the second endpoint
is still missing. -/
theorem Graph.exterior_path_contacts_bound {G : Graph n}
    (cycle : Fin m → Fin n) (hm : 3 ≤ m) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hmax : ¬ G.HasCycleAtLeast (m + 1))
    {x y : Fin n} (P : G.SimplePath d x y) (pathLength : 1 ≤ d) (short : d + 1 ≤ m)
    (outP : ∀ i j, P.vertex i ≠ cycle j)
    (posX : 1 ≤ G.neighbourCountOn cycle x) (posY : 1 ≤ G.neighbourCountOn cycle y) :
    2 * G.neighbourCountOn cycle x + G.neighbourCountOn cycle y + (d - 1) ≤ m := by
  classical
  let A := (List.finRange m).filter (G.neighbourProfile cycle x)
  let B := (List.finRange m).filter (G.neighbourProfile cycle y)
  have ndA : A.Nodup := (List.nodup_finRange _).filter _
  have ndB : B.Nodup := (List.nodup_finRange _).filter _
  have edgeA {i} : i ∈ A ↔ G.Adj x (cycle i) := by simp [A, Graph.neighbourProfile]
  have edgeB {i} : i ∈ B ↔ G.Adj y (cycle i) := by simp [B, Graph.neighbourProfile]
  have shiftInj (k : Nat) (hk : k < m) :
      Function.Injective (fun i : Fin m => cycleStep i k) := by
    have back (i : Fin m) : cycleStep (cycleStep i k) (m - k) = i := by
      rw [cycleStep_add, show k + (m - k) = m by omega, cycleStep_period]
    exact fun i j h => (back i).symm.trans ((congrArg (fun a => cycleStep a (m - k)) h).trans (back j))
  have notFixed (i : Fin m) (k : Nat) (hpos : 0 < k) (hk : k < m) : i ≠ cycleStep i k := by
    intro eq
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨k, hk⟩
    have eq' : cycleStep i a.val = cycleStep i b.val :=
      (Fin.ext (Nat.mod_eq_of_lt i.isLt)).trans eq
    have val := congrArg Fin.val (cycleRotation_injective i eq')
    change 0 = k at val
    omega
  have freshX (i : Fin m) : x ≠ cycle i := P.first ▸ outP 0 i
  have separate (i : Fin m) (hi : i ∈ A) (k : Nat) (hpos : 0 < k) (hk : k ≤ d + 1) :
      cycleStep i k ∉ B := by
    intro hb
    by_cases hkm : k < m
    · obtain ⟨E, hE⟩ := G.attach_exterior_path cycle hinj (notFixed i k hpos hkm) P outP
        (G.symmetric (edgeA.mp hi)) (edgeB.mp hb)
      have gap := G.longestCycle_ear_bound cycle hinj edges hmax i k hpos hkm
        (by omega : 0 < d + 2) E hE
      omega
    · have turn : k = m := by omega
      rw [turn, cycleStep_period] at hb
      let E := P.snoc (cycle i) (fun q => outP q i) (edgeB.mp hb)
      exact hmax ⟨d + 2, by omega, E.vertex, E.injective,
        G.cycle_embedding_of_closed_path E (G.symmetric (edgeA.mp hi))⟩
  let A₁ := A.map (fun i => cycleStep i 1)
  let A₂ := A.map (fun i => cycleStep i 2)
  have nd₁ : A₁.Nodup := ndA.map _ (fun _ _ h e => h (shiftInj 1 (by omega) e))
  have nd₂ : A₂.Nodup := ndA.map _ (fun _ _ h e => h (shiftInj 2 (by omega) e))
  have noSame (i : Fin m) (hi : i ∈ A) : cycleStep i 1 ∉ A := by
    intro hj
    obtain ⟨E,hE⟩ := G.attach_exterior_path cycle hinj (notFixed i 1 (by decide) (by omega))
      (Graph.SimplePath.single G x) (fun _ => freshX) (G.symmetric (edgeA.mp hi)) (edgeA.mp hj)
    have gap := G.longestCycle_ear_bound cycle hinj edges hmax i 1 (by decide) (by omega)
      (by decide : 0 < 0 + 2) E hE
    omega
  have both : (A₁ ++ A₂).Nodup := List.nodup_append.mpr ⟨nd₁,nd₂,by
    intro i hi j hj e
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    have eq := shiftInj 1 (by omega) (e.trans (cycleStep_add v 1 1).symm)
    exact noSame v hv (eq ▸ hu)⟩
  let enlarged (k : Nat) := (List.finRange m).filter fun j =>
    decide (∃ i ∈ A, ∃ s : Fin (k + 1), 1 ≤ s.val ∧ cycleStep i s.val = j)
  have membership (k : Nat) (j : Fin m) : j ∈ enlarged k ↔
      ∃ i ∈ A, ∃ s : Fin (k + 1), 1 ≤ s.val ∧ cycleStep i s.val = j := by
    simp only [enlarged, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  have enlargeDisjoint (k : Nat) (hk : k ≤ d + 1) {j : Fin m} (hj : j ∈ B) :
      j ∉ enlarged k := by
    intro he
    obtain ⟨i,hi,s,positive,eq⟩ := (membership k j).mp he
    have bound : s.val ≤ d + 1 := by have := s.isLt; omega
    exact separate i hi s.val positive bound (eq ▸ hj)
  have hbase : 2 * A.length ≤ (enlarged 2).length := by
    have dsub : A₁ ++ A₂ ⊆ enlarged 2 := by
      intro j hj
      apply (membership 2 j).mpr
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
        exact ⟨i,hi,1,by decide,eq⟩
      · obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
        exact ⟨i,hi,2,by decide,eq⟩
    have bound := both.length_le_of_subset dsub
    simp only [A₁,A₂,List.length_append,List.length_map] at bound
    omega
  obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle x [] (by simp; omega)
  obtain ⟨b, hb, _⟩ := G.exists_neighbourOn_avoiding cycle y [] (by simp; omega)
  have blocked (k : Nat) (hk : k ≤ d + 1) : b ∉ enlarged k :=
    enlargeDisjoint k hk (edgeB.mpr hb)
  have growth (k : Nat) (hpos : 1 ≤ k) (hk : k ≤ d + 1) :
      (enlarged k).length + 1 ≤ (enlarged (k + 1)).length := by
    have boundary : ∃ j ∈ enlarged k, cycleStep j 1 ∉ enlarged k := by
      apply Classical.byContradiction
      intro no
      have step {j : Fin m} (hj : j ∈ enlarged k) : cycleStep j 1 ∈ enlarged k :=
        Classical.byContradiction (fun he => no ⟨j,hj,he⟩)
      let start := cycleStep a 1
      have base : start ∈ enlarged k :=
        (membership k start).mpr ⟨a,edgeA.mpr ha,⟨1,by omega⟩,Nat.le_refl 1,rfl⟩
      have all (s : Nat) : cycleStep start s ∈ enlarged k := by
        induction s with
        | zero => simpa [cycleStep, Nat.mod_eq_of_lt start.isLt] using base
        | succ s ih => exact cycleStep_add start s 1 ▸ step ih
      have bIs : cycleStep start ((b.val + m - start.val) % m) = b := by
        apply Fin.ext
        change (start.val + ((b.val + m - start.val) % m)) % m = b.val
        rw [Nat.add_mod_mod, show start.val + (b.val + m - start.val) = b.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      exact blocked k hk (bIs ▸ all _)
    obtain ⟨j,hj,missing⟩ := boundary
    have nd : (enlarged k).Nodup := (List.nodup_finRange _).filter _
    have sub : cycleStep j 1 :: enlarged k ⊆ enlarged (k + 1) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · obtain ⟨i,hi,s,positive,eq⟩ := (membership k j).mp hj
        apply (membership (k + 1) (cycleStep j 1)).mpr
        refine ⟨i,hi,⟨s.val + 1,Nat.succ_lt_succ s.isLt⟩,Nat.succ_le_succ (Nat.zero_le _),?_⟩
        rw [← cycleStep_add, eq]
      · obtain ⟨i,hi,s,positive,eq⟩ := (membership k t).mp h
        exact (membership (k + 1) t).mpr ⟨i,hi,⟨s.val,Nat.lt_succ_of_lt s.isLt⟩,positive,eq⟩
    exact (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset sub
  have expanded (k : Nat) (hk : k + 2 ≤ d + 1) : 2 * A.length + k ≤ (enlarged (k + 2)).length := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := ih (by omega)
      have step := growth (k + 2) (by omega) (by omega)
      rw [show k + 2 + 1 = k + 1 + 2 by omega] at step
      omega
  have wide := expanded (d - 1) (by omega)
  rw [show d - 1 + 2 = d + 1 by omega] at wide
  have disjoint : (B ++ enlarged (d + 1)).Nodup := List.nodup_append.mpr ⟨ndB,
    (List.nodup_finRange _).filter _,fun i hi j hj eq =>
      enlargeDisjoint (d + 1) (by omega) hi (eq.symm ▸ hj)⟩
  have count := disjoint.length_le_of_subset
    (show B ++ enlarged (d + 1) ⊆ List.finRange m from fun i _ => List.mem_finRange i)
  simp only [List.length_append, List.length_finRange] at count
  have ae : A.length = G.neighbourCountOn cycle x := by
    simp only [A, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter]
  have be : B.length = G.neighbourCountOn cycle y := by
    simp only [B, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter]
  omega

theorem Graph.adjacent_exterior_contacts_bound {G : Graph n}
    (cycle : Fin m → Fin n) (hm : 3 ≤ m) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hmax : ¬ G.HasCycleAtLeast (m + 1))
    (x y : Fin n) (freshX : ∀ i, x ≠ cycle i) (freshY : ∀ i, y ≠ cycle i) (xy : G.Adj x y) :
    2 * G.neighbourCountOn cycle x + G.neighbourCountOn cycle y ≤ m := by
  by_cases hx : 1 ≤ G.neighbourCountOn cycle x
  · by_cases hy : 1 ≤ G.neighbourCountOn cycle y
    · let P := (Graph.SimplePath.single G x).snoc y (fun _ eq => G.loopless y (eq ▸ xy)) xy
      have outP (i : Fin 2) (j : Fin m) : P.vertex i ≠ cycle j := by
        have split : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        rcases split i with rfl | rfl
        · exact freshX j
        · exact freshY j
      exact G.exterior_path_contacts_bound cycle hm hinj edges hmax P (by decide) (by omega) outP hx hy
    · have h := G.cycle_contacts_le_half cycle (by omega) hinj edges hmax freshX
      omega
  · have h := G.cycle_contacts_le_half cycle (by omega) hinj edges hmax freshY
    omega

/-- If the longest cycle is too large relative to the exterior, a
low-degree vertex can be deleted outside it. -/
theorem Graph.exists_low_degree_outside_of_longest_cycle_close_to_spanning {G : Graph n}
    (cycle : Fin m → Fin n) (hm : 3 ≤ m) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hmax : ¬ G.HasCycleAtLeast (m + 1))
    (nonspanning : m < n) (close : m < 3 * ((n + 1) / 2 - (n - m - 1))) :
    ∃ v : Fin n, (∀ i, v ≠ cycle i) ∧ G.degreeIn (List.finRange n) v ≤ (n - 1) / 2 := by
  classical
  obtain ⟨outside, nd, fresh, _, perm, size⟩ := Graph.partition_around cycle hinj
  have degree (x : Fin n) : G.degreeIn (List.finRange n) x =
      G.degreeIn outside x + G.neighbourCountOn cycle x := by
    rw [← G.cycle_degree_eq_contacts, ← G.degreeIn_append]
    unfold Graph.degreeIn
    exact perm.countP_eq _
  apply Classical.byContradiction
  intro no
  have high (x : Fin n) (hx : x ∈ outside) : (n + 1) / 2 ≤ G.degreeIn (List.finRange n) x := by
    have h : (n - 1) / 2 < G.degreeIn (List.finRange n) x :=
      Nat.lt_of_not_ge fun h => no ⟨x,fresh x hx,h⟩
    omega
  have contact (x : Fin n) (hx : x ∈ outside) :
      (n + 1) / 2 - (n - m - 1) ≤ G.neighbourCountOn cycle x := by
    have h := high x hx
    have bound := G.degreeIn_le_pred_length hx
    rw [degree] at h
    omega
  obtain ⟨x, hx, _⟩ := find_outside (used := []) nd (by simp; omega)
  obtain ⟨y, hy, xy⟩ : ∃ y ∈ outside, G.Adj x y := by
    apply Classical.byContradiction
    intro noEdge
    have zero : G.degreeIn outside x = 0 := by
      unfold Graph.degreeIn
      apply List.countP_eq_zero.mpr
      intro y hy hedge
      exact noEdge ⟨y,hy,of_decide_eq_true hedge⟩
    have cap := G.cycle_contacts_le_half cycle (by omega) hinj edges hmax (fresh x hx)
    have big := high x hx
    rw [degree, zero, Nat.zero_add] at big
    omega
  have bound := G.adjacent_exterior_contacts_bound cycle hm hinj edges hmax x y (fresh x hx) (fresh y hy) xy
  have dx := contact x hx
  have dy := contact y hy
  omega

private theorem Graph.longest_path_with_endpoint_degrees (G : Graph n) (hn : 0 < n) :
    ∃ d, ∃ x y : Fin n, ∃ P : G.SimplePath d x y,
      (∀ e a b, Nonempty (G.SimplePath e a b) → e ≤ d) ∧
      G.degreeIn (List.finRange n) x ≤ G.degreeIn P.vertexList x ∧
      G.degreeIn (List.finRange n) y ≤ G.degreeIn P.vertexList y := by
  classical
  let admits (d : Nat) := ∃ x y : Fin n, Nonempty (G.SimplePath d x y)
  let zero : Fin n := ⟨0, by omega⟩
  obtain ⟨d,⟨x,y,⟨P⟩⟩,maximal⟩ := exists_maximal_nat_of_bound admits n
    ⟨0,zero,zero,⟨Graph.SimplePath.single G zero⟩⟩ (by
      rintro _ ⟨u,v,⟨Q⟩⟩
      have bound : _ + 1 ≤ n := VertexSubset.order_le ⟨_,Q.vertex,Q.injective⟩
      omega)
  have endpoint {a b : Fin n} (Q : G.SimplePath d a b) :
      G.degreeIn (List.finRange n) b ≤ G.degreeIn Q.vertexList b := by
    let adj := (List.finRange n).filter (fun v => decide (G.Adj b v))
    have nd : adj.Nodup := (List.nodup_finRange n).filter _
    have cover : adj ⊆ Q.vertexList := by
      intro v hv
      have edge : G.Adj b v := of_decide_eq_true (List.mem_filter.mp hv).2
      apply Classical.byContradiction
      intro no
      let longer := Q.snoc v (fun i eq => no ((Q.mem_vertexList v).mpr ⟨i,eq⟩)) edge
      have bound := maximal (d + 1) ⟨a,v,⟨longer⟩⟩
      omega
    have exactDegree : G.degreeIn adj b = G.degreeIn (List.finRange n) b := by
      unfold Graph.degreeIn
      simp only [List.countP_eq_length_filter]
      rw [List.filter_eq_self.mpr (fun v hv => (List.mem_filter.mp hv).2)]
    exact exactDegree ▸ G.degreeIn_le_of_subset nd cover b
  have dx := endpoint P.reverse
  have dxEq : G.degreeIn P.reverse.vertexList x = G.degreeIn P.vertexList x := by
    have same : P.reverse.vertexList.Perm P.vertexList := by
      apply (List.perm_ext_iff_of_nodup P.reverse.vertexList_nodup P.vertexList_nodup).mpr
      intro v
      rw [P.reverse.mem_vertexList, P.mem_vertexList]
      exact ⟨fun ⟨i,h⟩ => ⟨i.rev,h⟩, fun ⟨i,h⟩ => ⟨i.rev, by
        change P.vertex i.rev.rev = v
        simpa only [Fin.rev_rev] using h⟩⟩
    unfold Graph.degreeIn
    exact same.countP_eq _
  rw [dxEq] at dx
  have dy := endpoint P
  exact ⟨d, x, y, P, fun e a b h => maximal e ⟨a,b,h⟩, dx, dy⟩

/-- The endpoint-degree argument for a longest path gives Dirac's
Hamiltonicity criterion. A nonspanning cycle from that path would admit
an exterior attachment by the same minimum degree. -/
private theorem Graph.spanning_cycle_of_half_min_degree {G : Graph n} (hn : 3 ≤ n)
    (degree : ∀ v, n ≤ 2 * G.degreeIn (List.finRange n) v) :
    ∃ cycle : Fin n → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)) := by
  classical
  obtain ⟨d, x, y, P, maximal, dx, dy⟩ := G.longest_path_with_endpoint_degrees (by omega)
  have xhigh := degree x
  have yhigh := degree y
  have big : d + 1 ≤ n := VertexSubset.order_le ⟨d + 1,P.vertex,P.injective⟩
  obtain ⟨cycle,hinj,edges,_⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P (by omega)
  suffices n = d + 1 by
    subst n
    exact ⟨cycle,hinj,edges⟩
  apply Classical.byContradiction
  intro missing
  have one : d + 1 < n := by omega
  obtain ⟨outside, nd, fresh, _, perm, size⟩ := Graph.partition_around cycle hinj
  obtain ⟨z,hz,_⟩ := find_outside (used := []) nd (by simp; omega)
  have noRim (i : Fin (d + 1)) : ¬ G.Adj z (cycle i) := by
    intro edge
    have endArc : cycleStep (cycleStep i 1) d = i := by
      rw [cycleStep_add, Nat.add_comm 1 d, cycleStep_period]
    let along := (G.path_along_cycle cycle hinj edges (cycleStep i 1) (l := d) (by omega)).reframe
      rfl (congrArg cycle endArc)
    let longer := along.snoc z (fun k he => fresh z hz _ he.symm) (G.symmetric edge)
    have bound := maximal (d + 1) _ z ⟨longer⟩
    omega
  have hcut : G.degreeIn (List.finRange n) z =
      G.degreeIn outside z + G.neighbourCountOn cycle z := by
    rw [← G.cycle_degree_eq_contacts, ← G.degreeIn_append]
    unfold Graph.degreeIn
    exact perm.countP_eq _
  have zero := (G.neighbourCountOn_eq_zero cycle z).mpr noRim
  have small := G.degreeIn_le_pred_length hz
  have bound := G.degreeIn_le_pred_length ((P.mem_vertexList y).mpr ⟨Fin.last d,P.last⟩)
  have len : P.vertexList.length = d + 1 := by simp [Graph.SimplePath.vertexList]
  have zhigh := degree z
  omega

/-- Dirac's circumference bound, using the same endpoint counts as
the Hamiltonicity argument. -/
theorem Graph.circumference_ge_of_min_degree {G : Graph n} (connected : G.IsTwoConnected)
    (large : 3 ≤ k) (order : k ≤ n)
    (degree : ∀ v, k ≤ 2 * G.degreeIn (List.finRange n) v) :
    G.HasCycleAtLeast k := by
  classical
  obtain ⟨d, x, y, P, maximal, dx, dy⟩ := G.longest_path_with_endpoint_degrees (by
    have := connected.1
    omega)
  have hx := degree x
  have hy := degree y
  have cap : G.degreeIn P.vertexList y ≤ d := by
    have bound := G.degreeIn_le_pred_length ((P.mem_vertexList y).mpr ⟨Fin.last d,P.last⟩)
    simpa [Graph.SimplePath.vertexList] using bound
  by_cases enough : k ≤ d + 1
  · exact G.cycleAtLeast_of_path_endpoint_degrees connected P (by omega) enough (by omega)
  obtain ⟨cycle, hinj, edges, _⟩ :=
    G.cycle_embedding_of_path_endpoint_degree_sum_gt P (by omega)
  obtain ⟨outside, nd, fresh, _, _, size⟩ := Graph.partition_around cycle hinj
  obtain ⟨z, hz, _⟩ := find_outside (used := []) nd (by simp; omega)
  let zero : Fin (d + 1) := ⟨0, by omega⟩
  let one : Fin (d + 1) := ⟨1, by omega⟩
  let rim (v : Fin n) : Prop := ∃ i, cycle i = v
  obtain ⟨length, w, Q, ⟨i, hi⟩, _, before⟩ :=
    G.path_to_set_avoiding connected rim (w := cycle one) (fresh z hz one)
      (fun h => by have h' := congrArg Fin.val (hinj h); simp [zero, one] at h')
      (show rim (cycle zero) from ⟨zero, rfl⟩)
  have length_pos : 0 < length := by
    apply Nat.pos_of_ne_zero
    intro eqLength
    have hzero : (⟨0, by omega⟩ : Fin (length + 1)) = Fin.last length :=
      Fin.ext (by simpa using eqLength.symm)
    have wz : w = z := Q.last.symm.trans (hzero ▸ Q.first)
    exact fresh z hz i (hi.trans wz).symm
  let pred : Fin length := ⟨length - 1, by omega⟩
  let v := Q.vertex pred.castSucc
  have off : ¬ rim v := before pred.castSucc (by change length - 1 < length; omega)
  have edge := Q.consecutive pred
  have predLast : pred.succ = Fin.last length := Fin.ext (by change length - 1 + 1 = length; omega)
  rw [predLast] at edge
  have he : Q.vertex (Fin.last length) = cycle i := Q.last.trans hi.symm
  rw [he] at edge
  have endArc : cycleStep (cycleStep i 1) d = i := by
    rw [cycleStep_add, Nat.add_comm 1 d, cycleStep_period]
  let along := (G.path_along_cycle cycle hinj edges (cycleStep i 1) (l := d) (by omega)).reframe
    rfl (congrArg cycle endArc)
  have distant : ∀ j, along.vertex j ≠ v := by
    intro j eq
    exact off ⟨cycleStep (cycleStep i 1) j.val, eq⟩
  let longer := along.snoc v distant (G.symmetric edge)
  have bound := maximal (d + 1) _ v ⟨longer⟩
  omega

/-- Every exterior vertex sees a longest cycle when the exterior is no
larger than the minimum degree. -/
private theorem Graph.longest_cycle_exterior_contacts_lower {G : Graph n}
    (cycle : Fin m → Fin n) (injective : Function.Injective cycle)
    (minimum : ∀ v, required ≤ G.degreeIn (List.finRange n) v) {v : Fin n}
    (exterior : ∀ i, v ≠ cycle i) :
    required ≤ G.neighbourCountOn cycle v + (n - m - 1) := by
  obtain ⟨outside, _, _, complete, perm, size⟩ := Graph.partition_around cycle injective
  have degree : G.degreeIn (List.finRange n) v =
      G.degreeIn outside v + G.neighbourCountOn cycle v := by
    rw [← G.cycle_degree_eq_contacts, ← G.degreeIn_append]
    unfold Graph.degreeIn
    exact perm.countP_eq _
  have bound := G.degreeIn_le_pred_length (complete v exterior)
  have lower := minimum v
  omega

/-- The adjacent-exterior-vertex bound gives a degree-only criterion for
the vertices off a longest cycle to be independent. -/
theorem Graph.longest_cycle_exterior_independent_of_degree {G : Graph n}
    (cycle : Fin m → Fin n) (length : 3 ≤ m) (injective : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (longest : ¬ G.HasCycleAtLeast (m + 1))
    (minimum : ∀ v, required ≤ G.degreeIn (List.finRange n) v)
    (threshold : m < 3 * (required - (n - m - 1))) :
    ∀ x y, (∀ i, x ≠ cycle i) → (∀ i, y ≠ cycle i) → ¬ G.Adj x y := by
  intro x y outsideX outsideY edge
  have highX := G.longest_cycle_exterior_contacts_lower cycle injective minimum outsideX
  have highY := G.longest_cycle_exterior_contacts_lower cycle injective minimum outsideY
  have bound := G.adjacent_exterior_contacts_bound cycle length injective rim longest
    x y outsideX outsideY edge
  omega

/-- In the nonbipartite even-cycle case a failed parity assignment is
witnessed by a rim chord, an exterior vertex, or an exterior edge. -/
theorem Graph.even_cycle_parity_obstruction {G : Graph n} (cycle : Fin m → Fin n)
    (injective : Function.Injective cycle) (notBipartite : ¬ G.Bipartite)
    (minimum : ∀ v, required ≤ G.degreeIn (List.finRange n) v) (room : n - m ≤ required) :
    (∃ i j, i.val % 2 = j.val % 2 ∧ G.Adj (cycle i) (cycle j)) ∨
    (∃ x, (∀ a, x ≠ cycle a) ∧ ∃ i j, i.val % 2 ≠ j.val % 2 ∧
      G.Adj x (cycle i) ∧ G.Adj x (cycle j)) ∨
    (∃ x y, (∀ a, x ≠ cycle a) ∧ (∀ b, y ≠ cycle b) ∧ G.Adj x y ∧
      ∃ i j, i.val % 2 = j.val % 2 ∧ G.Adj x (cycle i) ∧ G.Adj y (cycle j)) := by
  classical
  apply Classical.byContradiction
  intro no
  have cover (x : Fin n) (hx : ∀ i, x ≠ cycle i) : ∃ i, G.Adj x (cycle i) := by
    have lower := G.longest_cycle_exterior_contacts_lower cycle injective minimum hx
    have space : m < n := by
      obtain ⟨outside, _, _, complete, _, size⟩ := Graph.partition_around cycle injective
      have positive := List.length_pos_of_mem (complete x hx)
      omega
    apply Classical.byContradiction
    intro absent
    have zero := (G.neighbourCountOn_eq_zero cycle x).mpr (fun i h => absent ⟨i,h⟩)
    omega
  let isRim (x : Fin n) := ∃ i, cycle i = x
  let contact (x : Fin n) (h : ¬ isRim x) : Fin m :=
    Classical.choose (cover x (fun i eq => h ⟨i,eq.symm⟩))
  have adjContact (x : Fin n) (h : ¬isRim x) : G.Adj x (cycle (contact x h)) :=
    Classical.choose_spec (cover x (fun i eq => h ⟨i,eq.symm⟩))
  let part (x : Fin n) : Bool :=
    if h : isRim x then decide ((Classical.choose h : Fin m).val % 2 = 0)
    else decide ((contact x h).val % 2 = 1)
  have rimPart (i : Fin m) : part (cycle i) = decide (i.val % 2 = 0) := by
    have r : isRim (cycle i) := ⟨i, rfl⟩
    have eq : Classical.choose r = i := injective (Classical.choose_spec r)
    simp [part,r,eq]
  have extPart (x : Fin n) (h : ¬isRim x) :
      part x = decide ((contact x h).val % 2 = 1) := by simp [part,h]
  apply notBipartite
  refine ⟨part, ?_⟩
  intro x y edge same
  by_cases hx : isRim x
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : isRim y
    · obtain ⟨j,rfl⟩ := hy
      rw [rimPart,rimPart] at same
      have equ := Bool.eq_iff_iff.mp same
      simp only [decide_eq_true_eq] at equ
      exact no (Or.inl ⟨i,j,by omega,edge⟩)
    · rw [rimPart,extPart y hy] at same
      have equ := Bool.eq_iff_iff.mp same
      simp only [decide_eq_true_eq] at equ
      exact no (Or.inr (Or.inl ⟨y,fun a h => hy ⟨a,h.symm⟩,
        i,contact y hy,by omega,G.symmetric edge,adjContact y hy⟩))
  · by_cases hy : isRim y
    · obtain ⟨i,rfl⟩ := hy
      rw [extPart x hx,rimPart] at same
      have equ := Bool.eq_iff_iff.mp same
      simp only [decide_eq_true_eq] at equ
      exact no (Or.inr (Or.inl ⟨x,fun a h => hx ⟨a,h.symm⟩,
        i,contact x hx,by omega,edge,adjContact x hx⟩))
    · rw [extPart x hx,extPart y hy] at same
      have equ := Bool.eq_iff_iff.mp same
      simp only [decide_eq_true_eq] at equ
      exact no (Or.inr (Or.inr ⟨x,y,fun a h => hx ⟨a,h.symm⟩,fun b h => hy ⟨b,h.symm⟩,
        edge,contact x hx,contact y hy,by omega,adjContact x hx,adjContact y hy⟩))

/-- The longest cycle of a small graph at the degree threshold is long
enough that every exterior vertex has a contact on it. -/
theorem Graph.longest_cycle_at_small_degree_threshold {G : Graph n} (lower : 17 ≤ n)
    (upper : n ≤ 22) (connected : G.IsTwoConnected)
    (degree : ∀ v, n + 2 ≤ 3 * G.degreeIn (List.finRange n) v) :
    ∃ m, ∃ cycle : Fin m → Fin n, 2 * ((n + 4) / 3) ≤ m ∧ m ≤ n ∧
      Function.Injective cycle ∧ (∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) ∧
      ¬ G.HasCycleAtLeast (m + 1) := by
  let d := (n + 4) / 3
  have long := G.circumference_ge_of_min_degree connected (k := 2 * d)
    (by dsimp [d]; omega) (by dsimp [d]; omega) (by
      intro v
      have bound := degree v
      dsimp [d]
      omega)
  let p (m : Nat) := 2 * d ≤ m ∧ ∃ cycle : Fin m → Fin n,
    Function.Injective cycle ∧ ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
  obtain ⟨m,⟨big,cycle,injective,edges⟩,maximal⟩ :=
    exists_maximal_nat_of_bound p n long (by
      intro r h
      obtain ⟨_,labels,inj,_⟩ := h
      exact VertexSubset.order_le ⟨r,labels,inj⟩)
  refine ⟨m,cycle,big,VertexSubset.order_le ⟨m,cycle,injective⟩,injective,edges,?_⟩
  rintro ⟨r,hr,labels,inj,steps⟩
  have bound := maximal r (show p r from ⟨by omega,labels,inj,steps⟩)
  omega

private theorem map_inList_finRange (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_get (by simp)
  intro i hi hj
  apply Eq.trans (List.getElem_map ..)
  rw [List.getElem_finRange]
  rfl

/-- A longest nonspanning cycle leaves an exterior vertex of degree at
most half the remaining order. If every exterior vertex had larger
degree, its induced graph would satisfy Dirac's condition. A spanning
path there would forbid too many shifted attachments to the rim. -/
theorem Graph.exists_low_degree_outside_longest_cycle {G : Graph n}
    (cycle : Fin m → Fin n) (hm : 3 ≤ m) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (hmax : ¬ G.HasCycleAtLeast (m + 1))
    (nonspanning : m < n) :
    ∃ v : Fin n, (∀ i, v ≠ cycle i) ∧ G.degreeIn (List.finRange n) v ≤ (n - 1) / 2 := by
  classical
  obtain ⟨outside, nd, fresh, _, perm, size⟩ := Graph.partition_around cycle hinj
  by_cases small : outside.length < 3
  · apply G.exists_low_degree_outside_of_longest_cycle_close_to_spanning cycle hm hinj edges hmax nonspanning
    omega
  apply Classical.byContradiction
  intro no
  let r := outside.length
  let f := inList outside
  let H := G.induced f
  have degree (x : Fin n) : G.degreeIn (List.finRange n) x =
      G.degreeIn outside x + G.neighbourCountOn cycle x := by
    rw [← G.cycle_degree_eq_contacts, ← G.degreeIn_append]
    unfold Graph.degreeIn
    exact perm.countP_eq _
  have high (x : Fin n) (hx : x ∈ outside) : (n + 1) / 2 ≤ G.degreeIn (List.finRange n) x := by
    have h : (n - 1) / 2 < G.degreeIn (List.finRange n) x :=
      Nat.lt_of_not_ge fun h => no ⟨x,fresh x hx,h⟩
    omega
  have minOut (i : Fin r) : r ≤ 2 * H.degreeIn (List.finRange r) i := by
    have hx := inList_mem outside i
    have d := high (f i) hx
    rw [degree] at d
    have cap := G.cycle_contacts_le_half cycle (by omega) hinj edges hmax (fresh (f i) hx)
    change outside.length ≤ 2 * (G.induced f).degreeIn (List.finRange outside.length) i
    rw [G.degreeIn_induced, map_inList_finRange]
    omega
  obtain ⟨other, hi, otherEdges⟩ := H.spanning_cycle_of_half_min_degree (by exact Nat.le_of_not_gt small) minOut
  have hf : Function.Injective f := inList_injective _ nd
  have order : r ≤ m := by
    apply Nat.le_of_not_gt
    intro longer
    exact hmax ⟨r,by omega,f ∘ other,hf.comp hi,otherEdges⟩
  let a : Fin r := ⟨0,by change 0 < outside.length; omega⟩
  let last := cycleStep a (r - 1)
  let P := H.path_along_cycle other hi otherEdges a (l := r - 1) (by
    change outside.length - 1 < outside.length
    omega)
  let Q : G.SimplePath (r - 1) (f (other a)) (f (other last)) :=
    ⟨f ∘ P.vertex, hf.comp P.injective, congrArg f P.first, congrArg f P.last, P.consecutive⟩
  have outQ (i j) : Q.vertex i ≠ cycle j := fresh _ (inList_mem outside (P.vertex i)) j
  let budget := (n + 1) / 2 - (r - 1)
  have lower (x : Fin n) (hx : x ∈ outside) : budget ≤ G.neighbourCountOn cycle x := by
    have h := high x hx
    have cap := G.degreeIn_le_pred_length hx
    rw [degree] at h
    change (n + 1) / 2 - (outside.length - 1) ≤ _
    omega
  have rsize : r = outside.length := rfl
  have bpositive : 1 ≤ budget := by
    dsimp only [budget]
    omega
  have lo1 := lower (f (other a)) (inList_mem outside (other a))
  have lo2 := lower (f (other last)) (inList_mem outside (other last))
  have result := G.exterior_path_contacts_bound cycle hm hinj edges hmax Q
    (by omega : 1 ≤ r - 1) (by omega : r - 1 + 1 ≤ m) outQ
    (Nat.le_trans bpositive lo1) (Nat.le_trans bpositive lo2)
  dsimp only [budget] at lo1 lo2
  omega

/-- The edge threshold survives deleting a vertex of the degree used in
Brandt's induction on the order. -/
theorem brandtThreshold_delete_le (n : Nat) (hn : n ≤ 24) :
    brandtThreshold (n - 1) + (n - 1) / 2 ≤ brandtThreshold n := by
  have table : ∀ m : Fin 25, brandtThreshold (m.val - 1) + (m.val - 1) / 2 ≤
      brandtThreshold m.val := by decide
  exact table ⟨n, by omega⟩

private noncomputable def Graph.missingCutEdges (G : Graph n) (A B : List (Fin n)) :
    List (Fin n × Fin n) := by
  classical
  exact (A.flatMap fun x => B.map fun y => (x, y)).filter fun e => decide (¬ G.Adj e.1 e.2)

private theorem Graph.mem_missingCutEdges {G : Graph n} {A B : List (Fin n)} {e : Fin n × Fin n} :
    e ∈ G.missingCutEdges A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ ¬ G.Adj e.1 e.2 := by
  classical
  rcases e with ⟨x, y⟩
  simp [Graph.missingCutEdges, List.mem_flatMap, List.mem_map, and_assoc]

private theorem Graph.missingCutEdges_nodup (G : Graph n) {A B : List (Fin n)}
    (hA : A.Nodup) (hB : B.Nodup) : (G.missingCutEdges A B).Nodup := by
  classical
  have pairs : (A.flatMap fun x => B.map fun y => (x, y)).Nodup := by
    induction A with
    | nil => simp
    | cons x rest ih =>
      rw [List.flatMap_cons]
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp hA
      refine List.nodup_append.mpr ⟨List.pairwise_map.mpr (hB.imp (fun h e => h (congrArg Prod.snd e))),
        ih hr, ?_⟩
      intro u hu v hv eq
      subst v
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨z, hz, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨w, _, he⟩ := List.mem_map.mp hv
      have eq : z = x := congrArg Prod.fst he
      exact hx (eq ▸ hz)
  exact pairs.filter _

private theorem Graph.missingCutEdges_subset (G : Graph n)
    {A B L R : List (Fin n)} (hL : L ⊆ A) (hR : R ⊆ B) :
    G.missingCutEdges L R ⊆ G.missingCutEdges A B := fun _ he =>
  let h := Graph.mem_missingCutEdges.mp he
  Graph.mem_missingCutEdges.mpr ⟨hL h.1, hR h.2.1, h.2.2⟩

private theorem Graph.missingCutEdges_add_degree_sum (G : Graph n) (A B : List (Fin n)) :
    (G.missingCutEdges A B).length + (A.map (G.degreeIn B)).sum = A.length * B.length := by
  classical
  induction A with
  | nil => simp [Graph.missingCutEdges]
  | cons x rest ih =>
    have sum := List.length_eq_countP_add_countP (fun y => decide (G.Adj x y)) (l := B)
    have hrow : ((B.map fun y => (x, y)).filter (fun e => decide (¬ G.Adj e.1 e.2))).length =
        (B.filter fun y => decide (¬ G.Adj x y)).length := by simp [List.filter_map, Function.comp_def]
    simp only [Graph.missingCutEdges, List.flatMap_cons, List.filter_append, List.length_append,
      hrow, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have dx : G.degreeIn B x = (B.filter (fun y => decide (G.Adj x y))).length := by
      simp only [Graph.degreeIn, List.countP_eq_length_filter]
    simp only [List.countP_eq_length_filter, decide_eq_true_eq] at sum
    rw [dx]
    unfold Graph.missingCutEdges at ih
    omega

/-- Retain the two given endpoints while shrinking a cut with at most
`min(|A|,|B|)-2` missing edges to a four-by-four cut with at most two holes. -/
private theorem Graph.select_small_dense_cut (G : Graph n) (A B : List (Fin n))
    (hA : A.Nodup) (hB : B.Nodup) (hLa : 4 ≤ A.length) (hLb : 4 ≤ B.length)
    (x y : Fin n) (hx : x ∈ A) (hy : y ∈ B)
    (few : (G.missingCutEdges A B).length + 2 ≤ A.length ∧
      (G.missingCutEdges A B).length + 2 ≤ B.length) :
    ∃ L R : List (Fin n), L ⊆ A ∧ R ⊆ B ∧ x ∈ L ∧ y ∈ R ∧
      L.Nodup ∧ R.Nodup ∧ L.length = 4 ∧ R.length = 4 ∧
      (G.missingCutEdges L R).length ≤ 2 := by
  classical
  let holes := G.missingCutEdges A B
  have nd := G.missingCutEdges_nodup hA hB
  by_cases hcount : holes.length ≤ 2
  · let L := x :: (A.erase x).take 3
    let R := y :: (B.erase y).take 3
    have ls : L ⊆ A := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hx)
      (fun h => List.mem_of_mem_erase (List.mem_of_mem_take h))
    have rs : R ⊆ B := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hy)
      (fun h => List.mem_of_mem_erase (List.mem_of_mem_take h))
    have ln : L.Nodup := List.nodup_cons.mpr ⟨
      fun h => (hA.mem_erase_iff.mp (List.mem_of_mem_take h)).1 rfl, (hA.erase _).take⟩
    have rn : R.Nodup := List.nodup_cons.mpr ⟨
      fun h => (hB.mem_erase_iff.mp (List.mem_of_mem_take h)).1 rfl, (hB.erase _).take⟩
    have lsz : L.length = 4 := by
      simp only [L, List.length_cons, List.length_take, List.length_erase_of_mem hx]
      omega
    have rsz : R.length = 4 := by
      simp only [R, List.length_cons, List.length_take, List.length_erase_of_mem hy]
      omega
    exact ⟨L, R, ls, rs, by simp [L], by simp [R], ln, rn, lsz, rsz,
      Nat.le_trans ((G.missingCutEdges_nodup ln rn).length_le_of_subset
        (G.missingCutEdges_subset ls rs)) hcount⟩
  change ¬ (G.missingCutEdges A B).length ≤ 2 at hcount
  have nA : 5 ≤ A.length := by omega
  have nB : 5 ≤ B.length := by omega
  obtain ⟨e, he, hne⟩ : ∃ e ∈ holes, e ≠ (x, y) := by
    apply Classical.byContradiction
    intro none
    have sub : holes ⊆ [(x,y)] := by
      intro e he
      apply List.mem_singleton.mpr
      apply Classical.byContradiction
      intro h
      exact none ⟨e, he, h⟩
    have len := nd.length_le_of_subset sub
    simp only [List.length_singleton] at len
    omega
  obtain ⟨ha, hb, _⟩ := Graph.mem_missingCutEdges.mp he
  have erase_step (u v : Fin n) (hu : u ∈ A) (hv : v ∈ B) (ux : u ≠ x) (vy : v ≠ y)
      (removed : e.1 = u ∨ e.2 = v) :
      ∃ L R : List (Fin n), L ⊆ A ∧ R ⊆ B ∧ x ∈ L ∧ y ∈ R ∧
        L.Nodup ∧ R.Nodup ∧ L.length = 4 ∧ R.length = 4 ∧
        (G.missingCutEdges L R).length ≤ 2 := by
    have lengthA := List.length_erase_of_mem hu
    have lengthB := List.length_erase_of_mem hv
    have subA : A.erase u ⊆ A := fun _ h => List.mem_of_mem_erase h
    have subB : B.erase v ⊆ B := fun _ h => List.mem_of_mem_erase h
    have nextNodup := G.missingCutEdges_nodup (hA.erase u) (hB.erase v)
    have subset : G.missingCutEdges (A.erase u) (B.erase v) ⊆ holes.erase e := by
      intro f hf
      apply nd.mem_erase_iff.mpr
      refine ⟨?_, G.missingCutEdges_subset subA subB hf⟩
      intro h
      subst f
      have fact := Graph.mem_missingCutEdges.mp hf
      exact removed.elim (fun h => (hA.mem_erase_iff.mp fact.1).1 h)
        (fun h => (hB.mem_erase_iff.mp fact.2.1).1 h)
    have newCount := nextNodup.length_le_of_subset subset
    rw [List.length_erase_of_mem he] at newCount
    change _ ≤ (G.missingCutEdges A B).length - 1 at newCount
    obtain ⟨L, R, ls, rs, hx', hy', ln, rn, lsz, rsz, hcuts⟩ :=
      G.select_small_dense_cut (A.erase u) (B.erase v)
        (hA.erase u) (hB.erase v) (by omega) (by omega) x y
        (hA.mem_erase_iff.mpr ⟨ux.symm, hx⟩) (hB.mem_erase_iff.mpr ⟨vy.symm, hy⟩)
        ⟨by omega, by omega⟩
    exact ⟨L, R, fun _ h => subA (ls h), fun _ h => subB (rs h), hx', hy', ln, rn, lsz, rsz, hcuts⟩
  by_cases ex : e.1 = x
  · have ey : e.2 ≠ y := fun h => hne (Prod.ext ex h)
    obtain ⟨u, hu, hux⟩ := find_outside (used := [x]) hA (by simp; omega)
    exact erase_step u e.2 hu hb (fun h => hux (List.mem_singleton.mpr h)) ey (Or.inr rfl)
  · obtain ⟨v, hv, hvy⟩ := find_outside (used := [y]) hB (by simp; omega)
    exact erase_step e.1 v ha hv ex (fun h => hvy (List.mem_singleton.mpr h)) (Or.inl rfl)
termination_by A.length + B.length
decreasing_by omega

private def smallCutEdge (p q : Fin 4 × Fin 4) (u v : Fin 8) : Bool :=
  Fin.addCases (m := 4) (n := 4) (motive := fun _ => Bool)
    (fun i => Fin.addCases (m := 4) (n := 4) (motive := fun _ => Bool)
      (fun _ => false) (fun j => decide ((i,j) ≠ p ∧ (i,j) ≠ q)) v)
    (fun j => Fin.addCases (m := 4) (n := 4) (motive := fun _ => Bool)
      (fun i => decide ((i,j) ≠ p ∧ (i,j) ≠ q)) (fun _ => false) v)
    u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem smallCutPath_checked (p q : Fin 4 × Fin 4) :
    checksPath (smallCutEdge p q) 0 4 7 (finitePath (smallCutEdge p q) 0 4 7) = true := by
  have check : ∀ (i j k l : Fin 4), checksPath (smallCutEdge (i,j) (k,l)) 0 4 7
      (finitePath (smallCutEdge (i,j) (k,l)) 0 4 7) = true := by decide +kernel
  exact check p.1 p.2 q.1 q.2

private theorem order_four_list_with_start {n : Nat} {L : List (Fin n)} (nd : L.Nodup)
    (length : L.length = 4) {x : Fin n} (hx : x ∈ L) :
    ∃ f : Fin 4 → Fin n, Function.Injective f ∧ f 0 = x ∧ ∀ y, y ∈ L ↔ ∃ i, f i = y := by
  let xs := x :: L.erase x
  have eq : xs.length = 4 := by simp [xs, List.length_erase_of_mem hx]; omega
  have perm : L.Perm xs := List.perm_cons_erase hx
  let f (i : Fin 4) := inList xs (i.cast eq.symm)
  refine ⟨f, fun i j e => Fin.ext (congrArg (fun k : Fin xs.length => k.val) (inList_injective xs (perm.nodup_iff.mp nd) e)), rfl, ?_⟩
  intro y
  rw [perm.mem_iff]
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := exists_inList_of_mem hy
    exact ⟨i.cast eq, hi⟩
  · rintro ⟨i, rfl⟩
    exact inList_mem _ _

/-- Any opposite pair of endpoints in a bipartite cut with at most
`min(|A|,|B|)-2` missing edges can be joined by a seven-edge path. -/
private theorem Graph.seven_path_of_almost_complete_cut {G : Graph n}
    (A B : List (Fin n)) (ndA : A.Nodup) (ndB : B.Nodup)
    (disj : ∀ u ∈ A, ∀ v ∈ B, u ≠ v)
    (lenA : 4 ≤ A.length) (lenB : 4 ≤ B.length)
    (x y : Fin n) (hx : x ∈ A) (hy : y ∈ B)
    (few : (G.missingCutEdges A B).length + 2 ≤ A.length ∧
      (G.missingCutEdges A B).length + 2 ≤ B.length) :
    ∃ path : G.SimplePath 7 x y, ∀ i, path.vertex i ∈ A ∨ path.vertex i ∈ B := by
  classical
  obtain ⟨L,R,ls,rs,hx',hy',ndL,ndR,hL,hR,holes⟩ :=
    G.select_small_dense_cut A B ndA ndB lenA lenB x y hx hy few
  obtain ⟨f,hf,hfx,rangeL⟩ := order_four_list_with_start ndL hL hx'
  obtain ⟨g,hg,hgy,rangeR⟩ := order_four_list_with_start ndR hR hy'
  let label (i : Fin 8) : Fin n := Fin.addCases (m := 4) (n := 4) (motive := fun _ => Fin n) f g i
  have fL (i) : f i ∈ L := (rangeL _).mpr ⟨i,rfl⟩
  have gR (j) : g j ∈ R := (rangeR _).mpr ⟨j,rfl⟩
  have labelInj : Function.Injective label := by
    intro i j
    change Fin (4 + 4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [label, Fin.addCases_left, Fin.addCases_right]
    · intro e
      exact congrArg _ (hf e)
    · exact fun e => False.elim (disj _ (ls (fL _)) _ (rs (gR _)) e)
    · exact fun e => False.elim (disj _ (ls (fL _)) _ (rs (gR _)) e.symm)
    · intro e
      exact congrArg _ (hg e)
  have twoHoles : ∃ p q : Fin n × Fin n, ∀ e ∈ G.missingCutEdges L R,
      e = p ∨ e = q := by
    cases he : G.missingCutEdges L R with
    | nil => exact ⟨(x,y),(x,y),by simp⟩
    | cons a rest =>
      cases rest with
      | nil => exact ⟨a,a,by simp⟩
      | cons b tail =>
        rw [he] at holes
        have empty : tail = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at holes
          omega
        exact ⟨a,b,by simp [empty]⟩
  obtain ⟨p,q,cover⟩ := twoHoles
  have encode (e : Fin n × Fin n) :
      ∃ pair : Fin 4 × Fin 4, ∀ i j, (f i, g j) = e → (i,j) = pair := by
    by_cases h : ∃ i j, (f i, g j) = e
    · obtain ⟨i,j,eq⟩ := h
      refine ⟨(i,j),fun a b he => ?_⟩
      have same := he.trans eq.symm
      exact Prod.ext (hf (congrArg Prod.fst same)) (hg (congrArg Prod.snd same))
    · exact ⟨(0,0),fun i j he => False.elim (h ⟨i,j,he⟩)⟩
  obtain ⟨p',hp⟩ := encode p
  obtain ⟨q',hq⟩ := encode q
  have cross (i j : Fin 4) (h : (i,j) ≠ p' ∧ (i,j) ≠ q') : G.Adj (f i) (g j) := by
    apply Classical.byContradiction
    intro no
    have hm : (f i,g j) ∈ G.missingCutEdges L R :=
      Graph.mem_missingCutEdges.mpr ⟨fL i,gR j,no⟩
    exact (cover _ hm).elim (fun h' => h.1 (hp _ _ h')) (fun h' => h.2 (hq _ _ h'))
  have liftEdge (i j : Fin (4 + 4)) (h : smallCutEdge p' q' i j = true) : G.Adj (label i) (label j) := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [smallCutEdge, label, Fin.addCases_left, Fin.addCases_right] at h ⊢
    · contradiction
    · exact cross _ _ (of_decide_eq_true h)
    · exact G.symmetric (cross _ _ (of_decide_eq_true h))
    · contradiction
  obtain ⟨path,mem⟩ := lift_checked_path label labelInj _ liftEdge _ 0 4 7 (smallCutPath_checked p' q')
  have left : label 0 = x := hfx
  have right : label 4 = y := hgy
  exact ⟨path.reframe left right,fun k => by
    obtain ⟨i,hi⟩ := mem k
    change path.vertex k ∈ A ∨ path.vertex k ∈ B
    rw [hi]
    change Fin (4 + 4) at i
    induction i using Fin.addCases
    · exact Or.inl (by simpa only [label, Fin.addCases_left] using ls (fL _))
    · exact Or.inr (by simpa only [label, Fin.addCases_right] using rs (gR _))⟩

private abbrev outsideVertex {n : Nat} (vertex : Fin n) : List (Fin n) :=
  (List.finRange n).erase vertex

private theorem mem_outsideVertex {n} {v w : Fin n} : w ∈ outsideVertex v ↔ w ≠ v := by
  simp [(List.nodup_finRange n).mem_erase_iff]

/-- If removing a low-degree vertex leaves a bipartite graph, the
surviving long cycle supplies four vertices in each part. Density gives
a seven-edge path between opposite neighbours of the deleted vertex. -/
theorem Graph.containsC9_of_dense_bipartite_deletion {G : Graph n} (hn : n ≤ 24)
    (v : Fin n) (nonbipartite : ¬ G.Bipartite) (cycle : Fin m → Fin n) (hm : 9 ≤ m)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (fresh : ∀ i, cycle i ≠ v)
    (dense : brandtThreshold (n - 1) < G.edgeCountIn (outsideVertex v))
    (part : Fin n → Bool)
    (cross : ∀ u w, u ≠ v → w ≠ v → G.Adj u w → part u ≠ part w) : G.ContainsC9 := by
  classical
  let rest := outsideVertex v
  let A := rest.filter part
  let B := rest.filter fun u => !part u
  have nd := (List.nodup_finRange n).erase v
  have ndA : A.Nodup := nd.filter _
  have ndB : B.Nodup := nd.filter _
  have memA {u} : u ∈ A ↔ u ≠ v ∧ part u = true := by simp [A, rest, mem_outsideVertex]
  have memB {u} : u ∈ B ↔ u ≠ v ∧ part u = false := by simp [B, rest, mem_outsideVertex]
  have disj (u) (hu : u ∈ A) (w) (hw : w ∈ B) : u ≠ w := by
    intro r
    subst w
    have a := (memA.mp hu).2
    have b := (memB.mp hw).2
    simp [a] at b
  have perm : (A ++ B).Perm rest := List.filter_append_perm part rest
  have size : A.length + B.length = n - 1 := by
    simpa only [List.length_append, rest, List.length_erase_of_mem (List.mem_finRange v),
      List.length_finRange] using perm.length_eq
  have room : 4 ≤ A.length ∧ 4 ≤ B.length := by
    let c (i : Nat) (hi : i < m) := part (cycle ⟨i,hi⟩)
    let first := c 0 (by omega)
    have alt (i : Nat) (hi : i < m) : c i hi = if i % 2 = 0 then first else !first := by
      induction i with
      | zero => rfl
      | succ i ih =>
        let j : Fin m := ⟨i, by omega⟩
        have eq : cycleStep j 1 = (⟨i + 1,hi⟩ : Fin m) := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hi
        have ep := edges j
        rw [eq] at ep
        have diff : c i (by omega) ≠ c (i + 1) hi := cross _ _ (fresh j) (fresh _) ep
        have opposite (a b : Bool) (d : a ≠ b) : b = !a := by
          cases a <;> cases b <;> simp_all
        rw [opposite _ _ diff, ih (by omega)]
        by_cases even : i % 2 = 0
        · have odd : (i + 1) % 2 ≠ 0 := by omega
          simp [even,odd]
        · have even' : (i + 1) % 2 = 0 := by omega
          simp [even,even']
    let even (i : Fin 4) : Fin m := ⟨2 * i.val, by have := i.isLt; omega⟩
    let odd (i : Fin 4) : Fin m := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    have evenInj : Function.Injective (cycle ∘ even) := by
      intro i j h
      have eq := congrArg Fin.val (hinj h)
      change 2 * i.val = 2 * j.val at eq
      exact Fin.ext (by omega)
    have oddInj : Function.Injective (cycle ∘ odd) := by
      intro i j h
      have eq := congrArg Fin.val (hinj h)
      change 2 * i.val + 1 = 2 * j.val + 1 at eq
      exact Fin.ext (by omega)
    have e (i : Fin 4) : part (cycle (even i)) = first := by
      simpa only [Nat.mul_mod_right, ite_true] using alt (2 * i.val) (even i).isLt
    have o (i : Fin 4) : part (cycle (odd i)) = !first := by
      have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simpa only [ite_eq_right h] using alt (2 * i.val + 1) (odd i).isLt
    have count (f : Fin 4 → Fin n) (hf : Function.Injective f) (L : List (Fin n))
        (sub : ∀ i, f i ∈ L) : 4 ≤ L.length := by
      have nd : ((List.finRange 4).map f).Nodup := List.pairwise_map.mpr
        ((List.nodup_finRange _).imp (fun h e => h (hf e)))
      have le := nd.length_le_of_subset (show (List.finRange 4).map f ⊆ L from fun _ hx => by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact sub i)
      simpa only [List.length_map, List.length_finRange] using le
    cases hFirst : first
    · exact ⟨count _ oddInj A (fun i => memA.mpr ⟨fresh _, by simp [o i,hFirst]⟩),
        count _ evenInj B (fun i => memB.mpr ⟨fresh _, (e i).trans hFirst⟩)⟩
    · exact ⟨count _ evenInj A (fun i => memA.mpr ⟨fresh _, (e i).trans hFirst⟩),
        count _ oddInj B (fun i => memB.mpr ⟨fresh _, by simp [o i,hFirst]⟩)⟩
  have hole_eq := G.missingCutEdges_add_degree_sum A B
  have cross_sum := G.edgeCountIn_eq_cross_sum A B
    (fun u hu w hw edge => cross u w (memA.mp hu).1 (memA.mp hw).1 edge ((memA.mp hu).2.trans (memA.mp hw).2.symm))
    (fun u hu w hw edge => cross u w (memB.mp hu).1 (memB.mp hw).1 edge ((memB.mp hu).2.trans (memB.mp hw).2.symm))
  rw [G.edgeCountIn_perm perm] at cross_sum
  rw [← cross_sum] at hole_eq
  have table : ∀ a b : Fin 25, a.val * b.val + 1 ≤ brandtThreshold (a.val + b.val) + a.val ∧
      a.val * b.val + 1 ≤ brandtThreshold (a.val + b.val) + b.val := by decide
  have thresholds := table ⟨A.length, by omega⟩ ⟨B.length, by omega⟩
  change A.length * B.length + 1 ≤ brandtThreshold (A.length + B.length) + A.length ∧
    A.length * B.length + 1 ≤ brandtThreshold (A.length + B.length) + B.length at thresholds
  rw [size] at thresholds
  have few : (G.missingCutEdges A B).length + 2 ≤ A.length ∧
      (G.missingCutEdges A B).length + 2 ≤ B.length := by
    change brandtThreshold (n - 1) < G.edgeCountIn rest at dense
    omega
  obtain ⟨x,hx,y,hy,vx,vy⟩ : ∃ x ∈ A, ∃ y ∈ B, G.Adj v x ∧ G.Adj v y := by
    apply Classical.byContradiction
    intro neither
    have extend (side : Bool) (h : ∀ u, u ≠ v → G.Adj v u → side ≠ part u) : G.Bipartite := by
      refine ⟨fun u => if u = v then side else part u, ?_⟩
      intro u w edge
      by_cases hu : u = v
      · subst u
        have hw : w ≠ v := fun e => G.loopless v (e ▸ edge)
        simpa [hw] using h w hw edge
      · by_cases hw : w = v
        · subst w
          simpa [hu] using (h u hu (G.symmetric edge)).symm
        · simpa [hu,hw] using cross _ _ hu hw edge
    apply nonbipartite
    by_cases yes : ∃ x ∈ A, G.Adj v x
    · obtain ⟨x,hx,vx⟩ := yes
      apply extend false
      intro w hw vw eq
      exact neither ⟨x,hx,w,memB.mpr ⟨hw,eq.symm⟩,vx,vw⟩
    · apply extend true
      intro w hw vw eq
      exact yes ⟨w,memA.mpr ⟨hw,eq.symm⟩,vw⟩
  obtain ⟨path,mem⟩ := G.seven_path_of_almost_complete_cut A B ndA ndB disj room.1 room.2 x y hx hy few
  exact G.containsC9_of_seven_path path v
    (fun i => (mem i).elim (fun h => (memA.mp h).1) (fun h => (memB.mp h).1)) vx (G.symmetric vy)

/-- The Hamiltonian case of the density threshold, specialized to length nine. -/
def BrandtNineHamiltonianThrough (limit : Nat) : Prop :=
  ∀ (n : Nat) (G : Graph n), 10 ≤ n → n ≤ limit → ¬ G.Bipartite →
    brandtThreshold n < G.edgeCount →
    (∃ cycle : Fin n → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) → G.ContainsC9

private theorem spanning_surjective (f : Fin n → Fin n) (hf : Function.Injective f) :
    ∀ v, ∃ i, f i = v := by
  intro v
  apply Classical.byContradiction
  intro no
  have sub : v :: (List.finRange n).map f ⊆ List.finRange n := fun u _ => List.mem_finRange u
  have nd : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map _ (fun _ _ h e => h (hf e))
  have absent : v ∉ (List.finRange n).map f := by
    intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact no ⟨i,e⟩
  have count := (List.nodup_cons.mpr ⟨absent,nd⟩).length_le_of_subset sub
  simp at count
  omega

private theorem spanning_labels_perm (f : Fin n → Fin n) (inj : Function.Injective f) :
    ((List.finRange n).map f).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange n).map _ (fun _ _ h e => h (inj e))) (List.nodup_finRange n)).mpr
  intro v
  simp only [List.mem_finRange, iff_true]
  obtain ⟨i,e⟩ := spanning_surjective f inj v
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩

private theorem Graph.edgeCount_of_spanning_labels (G : Graph n) (f : Fin n → Fin n)
    (hf : Function.Injective f) : (G.induced f).edgeCount = G.edgeCount := by
  rw [← (G.induced f).edgeCountIn_finRange, G.edgeCountIn_induced f,
    G.edgeCountIn_perm (spanning_labels_perm f hf), G.edgeCountIn_finRange]

/-- In an even Hamiltonian cycle, a nonbipartite graph has a same-parity
chord. With a cyclic shift its shorter arc starts at zero. -/
private theorem Graph.normalized_hamiltonian_cycle {G : Graph n} (hn : 10 ≤ n) (even : n % 2 = 0)
    (nonbipartite : ¬ G.Bipartite) (cycle : Fin n → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) :
    ∃ labels : Fin n → Fin n, Function.Injective labels ∧
      (∀ i, G.Adj (labels i) (labels (cycleStep i 1))) ∧
      ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
        G.Adj (labels ⟨0,by omega⟩) (labels jump) := by
  classical
  obtain ⟨x,y,edge,same⟩ : ∃ x y : Fin n, G.Adj (cycle x) (cycle y) ∧ x.val % 2 = y.val % 2 := by
    apply Classical.byContradiction
    intro no
    have covers := spanning_surjective cycle hinj
    let label (v : Fin n) := Classical.choose (covers v)
    have label_spec (v : Fin n) : cycle (label v) = v := Classical.choose_spec (covers v)
    apply nonbipartite
    refine ⟨fun v => decide ((label v).val % 2 = 0),?_⟩
    intro u v h eq
    have hpar : (label u).val % 2 = (label v).val % 2 := by
      have equiv := Bool.eq_iff_iff.mp eq
      simp only [decide_eq_true_eq] at equiv
      omega
    apply no
    refine ⟨label u,label v,?_,hpar⟩
    rwa [label_spec,label_spec]
  have distinct : x ≠ y := fun eq => G.loopless (cycle x) (eq ▸ edge)
  obtain ⟨a,b,ab,par,h⟩ : ∃ a b : Fin n, a.val < b.val ∧ a.val % 2 = b.val % 2 ∧ G.Adj (cycle a) (cycle b) := by
    by_cases less : x.val < y.val
    · exact ⟨x,y,less,same,edge⟩
    · have gt : y.val < x.val := by
        have ne := fun e : x.val = y.val => distinct (Fin.ext e)
        omega
      exact ⟨y,x,gt,same.symm,G.symmetric edge⟩
  let d := b.val - a.val
  have da : a.val + d = b.val := by dsimp [d]; omega
  have parity : d % 2 = 0 := by dsimp [d]; omega
  have rotate (u v : Fin n) (gap : Nat) (small : gap ≤ n / 2) (large : 2 ≤ gap)
      (evenGap : gap % 2 = 0) (destination : cycleStep u gap = v)
      (adjacent : G.Adj (cycle u) (cycle v)) :
      ∃ labels : Fin n → Fin n, Function.Injective labels ∧
        (∀ i, G.Adj (labels i) (labels (cycleStep i 1))) ∧
        ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
          G.Adj (labels ⟨0,by omega⟩) (labels jump) := by
    let labels := cycle ∘ fun j : Fin n => cycleStep u j.val
    refine ⟨labels,hinj.comp (cycleRotation_injective u),?_,⟨gap,by omega⟩,large,small,evenGap,?_⟩
    · intro j
      change G.Adj (cycle (cycleStep u j.val)) (cycle (cycleStep u ((j.val + 1) % n)))
      have eq : cycleStep u ((j.val + 1) % n) = cycleStep (cycleStep u j.val) 1 := by
        apply Fin.ext
        change (u.val + (j.val + 1) % n) % n = ((u.val + j.val) % n + 1) % n
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [eq]
      exact edges _
    · change G.Adj (cycle (cycleStep u 0)) (cycle (cycleStep u gap))
      have zero : cycleStep u 0 = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
      rwa [zero,destination]
  by_cases hshort : d ≤ n / 2
  · have destination : cycleStep a d = b := by
      apply Fin.ext
      change (a.val + d) % n = b.val
      rw [da,Nat.mod_eq_of_lt b.isLt]
    exact rotate a b d hshort (by dsimp [d] at *; omega) parity destination h
  · have destination : cycleStep b (n - d) = a := by
      apply Fin.ext
      change (b.val + (n - d)) % n = a.val
      rw [show b.val + (n - d) = a.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    exact rotate b a (n - d) (by omega) (by have := b.isLt; omega)
      (by omega) destination (G.symmetric h)

private def orderedEdge (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u,v) else (v,u)

private def rimEdge (e : Fin n × Fin n) : Bool :=
  decide (cycleStep e.1 1 = e.2 ∨ cycleStep e.2 1 = e.1)

private def eightJump (e : Fin n × Fin n) : Bool :=
  decide (cycleStep e.1 8 = e.2 ∨ cycleStep e.2 8 = e.1)

private def chordPairs (n : Nat) :=
  (edgePairs n).filter fun e => !rimEdge e && !eightJump e

private theorem Graph.no_eight_jump {G : Graph n} (hn : 10 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9) (i : Fin n) :
    ¬ G.Adj i (cycleStep i 8) := by
  intro h
  let P := G.path_along_cycle id (fun _ _ h => h) rim i (l := 8) (by omega)
  exact avoid (G.containsC9_of_eight_path P (G.symmetric h))

private theorem Graph.present_on_rim {G : Graph n} (rim : ∀ i, G.Adj i (cycleStep i 1))
    {e : Fin n × Fin n} (h : rimEdge e = true) : G.Adj e.1 e.2 := by
  rcases of_decide_eq_true h with direct | reverse
  · exact direct ▸ rim e.1
  · exact G.symmetric (reverse ▸ rim e.2)

private theorem Graph.absent_jump {G : Graph n} (hn : 10 ≤ n) (rim : ∀ i, G.Adj i (cycleStep i 1))
    (avoid : ¬ G.ContainsC9) {e : Fin n × Fin n} (h : eightJump e = true) : ¬ G.Adj e.1 e.2 := by
  intro he
  rcases of_decide_eq_true h with direct | reverse
  · exact G.no_eight_jump hn rim avoid e.1 (direct.symm ▸ he)
  · exact G.no_eight_jump hn rim avoid e.2 (reverse.symm ▸ G.symmetric he)

private theorem Graph.edgeCount_of_rim_and_chords {G : Graph n} (hn : 10 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9) :
    G.edgeCount = (edgePairs n).countP rimEdge +
      (chordPairs n).countP (fun e => by classical exact decide (G.Adj e.1 e.2)) := by
  classical
  unfold Graph.edgeCount chordPairs
  rw [List.countP_filter]
  have partition (edges : List (Fin n × Fin n)) :
      edges.countP (fun e => decide (G.Adj e.1 e.2)) = edges.countP rimEdge +
      edges.countP (fun e => decide (G.Adj e.1 e.2) && (!rimEdge e && !eightJump e)) := by
    induction edges with
    | nil => rfl
    | cons e edges ih =>
      simp only [List.countP_cons, ih]
      cases hr : rimEdge e
      · cases hj : eightJump e
        · simp [Nat.add_assoc]
        · simp [G.absent_jump hn rim avoid hj]
      · simp [G.present_on_rim rim hr]
        omega
  exact partition _

private theorem Graph.adj_orderedEdge {G : Graph n} {u v : Fin n} :
    G.Adj (orderedEdge u v).1 (orderedEdge u v).2 ↔ G.Adj u v := by
  by_cases h : u < v
  · simp [orderedEdge,h]
  · simp only [orderedEdge,h,ite_false]
    exact ⟨G.symmetric,G.symmetric⟩

/-- A table entry gives the nine distinct vertices of a cycle all of
whose non-rim edges occur in the forbidden set. -/
private def validChordWord (chords : List (Fin n × Fin n)) (word : Fin 9 → Fin n) : Prop :=
  Function.Injective word ∧ ∀ i, let edge := orderedEdge (word i) (word (next i))
    rimEdge edge = true ∨ edge ∈ chords

private theorem Graph.forbidden_chords_of_word {G : Graph n}
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9)
    (word : Fin 9 → Fin n) (chords : List (Fin n × Fin n))
    (valid : validChordWord chords word) : ¬ ∀ e ∈ chords, G.Adj e.1 e.2 := by
  intro all
  apply avoid
  refine ⟨word,valid.1,fun i => G.adj_orderedEdge.mp ?_⟩
  exact (valid.2 i).elim (G.present_on_rim rim) (all _)

/-- Finite Hamiltonian inputs use the vertices of the given cycle as
labels. At even orders one of the indicated chords must also be present. -/
def BrandtNineChordCases (limit : Nat) : Prop :=
  ∀ (n : Nat) (G : Graph n) (hn : 10 ≤ n), n ≤ limit →
    (∀ i, G.Adj i (cycleStep i 1)) →
    (n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
      G.Adj ⟨0,by omega⟩ jump) → brandtThreshold n < G.edgeCount → G.ContainsC9

private theorem ordered_mem_edgePairs {e : Fin n × Fin n} (h : e.1 < e.2) :
    e ∈ edgePairs n := by
  obtain ⟨u,v⟩ := e
  exact List.mem_flatMap.mpr ⟨u,List.mem_finRange _,List.mem_map.mpr
    ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true h⟩,rfl⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem rim_count_through24 (n : Fin 25) (lo : 10 ≤ n.val) :
    (edgePairs n.val).countP rimEdge = n.val := by
  revert n
  decide +kernel

/-- It suffices to rule out the specified large subsets of the chord
catalogue. In the even case the subset includes a normalized chord. -/
def BrandtNineChordSearch : Prop :=
  ∀ (n : Nat) (lo : 10 ≤ n), n ≤ 24 →
    ∀ chords, chords.Sublist (chordPairs n) →
    (n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
      (⟨0,by omega⟩,jump) ∈ chords) →
    brandtThreshold n < n + chords.length →
    ∃ word, validChordWord chords word

private theorem brandtNineChordCases_of_bounded_search {limit : Nat} (bounded : limit ≤ 24)
    (search : ∀ (n : Nat) (lo : 10 ≤ n), n ≤ limit →
      ∀ chords, chords.Sublist (chordPairs n) →
      (n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
        (⟨0,by omega⟩,jump) ∈ chords) →
      brandtThreshold n < n + chords.length → ∃ word, validChordWord chords word) :
    BrandtNineChordCases limit := by
  classical
  intro n G lo hi rim normalized dense
  apply Classical.byContradiction
  intro avoid
  let present : List (Fin n × Fin n) := (chordPairs n).filter (fun e => decide (G.Adj e.1 e.2))
  have count := G.edgeCount_of_rim_and_chords lo rim avoid
  rw [rim_count_through24 ⟨n,by omega⟩ lo, List.countP_eq_length_filter] at count
  change G.edgeCount = n + present.length at count
  have anchor : n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
      (⟨0,by omega⟩,jump) ∈ present := by
    rcases normalized with odd | ⟨jump,lb,ub,par,edge⟩
    · exact Or.inl odd
    · right
      refine ⟨jump,lb,ub,par,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,?_⟩,decide_eq_true edge⟩⟩
      · exact ordered_mem_edgePairs (by change 0 < jump.val; omega)
      · simp only [Bool.and_eq_true_iff, Bool.not_eq_true']
        constructor
        · apply decide_eq_false
          change ¬ ((cycleStep (⟨0,by omega⟩ : Fin n) 1) = jump ∨ cycleStep jump 1 = ⟨0,by omega⟩)
          intro h
          rcases h with h | h
          · have eq := congrArg Fin.val h
            change (0 + 1) % n = jump.val at eq
            rw [Nat.mod_eq_of_lt (by omega)] at eq
            omega
          · have eq := congrArg Fin.val h
            change (jump.val + 1) % n = 0 at eq
            rw [Nat.mod_eq_of_lt (by omega)] at eq
            omega
        · cases forbidden : eightJump (⟨0,by omega⟩,jump)
          · rfl
          · exact False.elim (G.absent_jump lo rim avoid forbidden edge)
  obtain ⟨word, valid⟩ := search n lo hi present List.filter_sublist anchor (count ▸ dense)
  exact G.forbidden_chords_of_word rim avoid word present valid
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem brandtNineChordCases_of_search (search : BrandtNineChordSearch) : BrandtNineChordCases 24 :=
  brandtNineChordCases_of_bounded_search (by decide) search

namespace ChordSearch

private def insertClass (pair : E → E → Bool) (x : E) : List (List E) → List (List E)
  | [] => [[x]]
  | row :: rest => if row.all (pair x) then (x :: row) :: rest else row :: insertClass pair x rest

private def greedyCover (pair : E → E → Bool) (xs : List E) : List (List E) :=
  xs.foldr (insertClass pair) []

private def countRows (present : E → Bool) (classes : List (List E)) : Nat :=
  (classes.map (List.countP present)).sum

private theorem countRows_insert (pair : E → E → Bool) (present : E → Bool) (x : E)
    (rows : List (List E)) :
    countRows present (insertClass pair x rows) = countRows present rows + (if present x then 1 else 0) := by
  induction rows with
  | nil => simp [countRows, insertClass]
  | cons row rest ih =>
    simp only [insertClass]
    split <;> simp only [countRows, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢ <;> omega

private theorem countRows_cover (pair : E → E → Bool) (present : E → Bool) (xs : List E) :
    countRows present (greedyCover pair xs) = xs.countP present := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simpa only [greedyCover, List.foldr_cons, List.countP_cons, countRows_insert] using
      congrArg (fun n => n + (if present x then 1 else 0)) ih

private theorem greedyCover_good (pair : E → E → Bool) (xs : List E) :
    ∀ row ∈ greedyCover pair xs, row.Pairwise (fun a b => pair a b = true) := by
  have keep (x : E) (rows : List (List E))
      (h : ∀ row ∈ rows, row.Pairwise (fun a b => pair a b = true)) :
      ∀ row ∈ insertClass pair x rows, row.Pairwise (fun a b => pair a b = true) := by
    induction rows with
    | nil =>
      intro row hr
      have eq : row = [x] := List.mem_singleton.mp hr
      simp [eq]
    | cons top rest ih =>
      have htop := h top (by simp)
      have hrst : ∀ r ∈ rest, r.Pairwise (fun a b => pair a b = true) :=
        fun r hr => h r (List.mem_cons_of_mem _ hr)
      rw [insertClass]
      split
      · rename_i yes
        intro row hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp yes,htop⟩
        · exact hrst row hmem
      · intro row hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · exact htop
        · exact ih hrst row hmem
  induction xs with
  | nil => simp [greedyCover]
  | cons x rest ih => exact keep x (greedyCover pair rest) ih

private theorem edge_count_of_pairwise (present : E → Bool) (pair : E → E → Bool)
    (sound : ∀ a b, pair a b = true → present a = true → present b = false)
    (xs : List E) (good : xs.Pairwise (fun a b => pair a b = true)) : xs.countP present ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp good
    cases h : present x
    · simpa [List.countP_cons,h] using ih tail
    · have zero : rest.countP present = 0 := List.countP_eq_zero.mpr fun y hy eq => by
        rw [sound x y (first y hy) h] at eq
        contradiction
      simp [h,zero]

private theorem greedyCover_bound (present : E → Bool) (pair : E → E → Bool)
    (sound : ∀ a b, pair a b = true → present a = true → present b = false)
    (xs : List E) : xs.countP present ≤ (greedyCover pair xs).length := by
  have rows (classes : List (List E)) (h : ∀ row ∈ classes,
      row.Pairwise (fun a b => pair a b = true)) : countRows present classes ≤ classes.length := by
    induction classes with
    | nil => simp [countRows]
    | cons row rest ih =>
      have first := edge_count_of_pairwise present pair sound row (h row (by simp))
      have tail := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      simp only [countRows, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
  rw [← countRows_cover pair present xs]
  exact rows _ (greedyCover_good pair xs)

private def compatible (pair : E → E → Bool) (triple : E → E → E → Bool)
    (selected : List E) (x y : E) : Bool :=
  !pair x y && selected.all (fun a => !triple a x y)

/-- Capped branching over the selected chords. A true result certifies
that no sufficiently large choice satisfies the verified exclusions. -/
private def excluded [BEq E] (pair : E → E → Bool) (triple : E → E → E → Bool)
    (fuel : Nat) (selected options : List E) (needed : Nat) : Bool :=
  if options.length < needed then true else
    let cover := greedyCover pair options
    if cover.length < needed then true else
      match fuel with
      | 0 => false
      | m + 1 =>
        match cover.getLast?.bind List.getLast? with
        | none => false
        | some x =>
          if !options.contains x || needed == 0 then false else
            let tail := options.erase x
            excluded pair triple m selected tail needed &&
              excluded pair triple m (x :: selected) (tail.filter (compatible pair triple selected x)) (needed - 1)

private theorem excluded_sound [BEq E] [LawfulBEq E]
    (present : E → Bool) (pair : E → E → Bool) (triple : E → E → E → Bool)
    (soundP : ∀ a b, pair a b = true → present a = true → present b = false)
    (soundT : ∀ a b c, triple a b c = true → present a = true → present b = true → present c = false)
    (fuel : Nat) (selected options : List E) (needed : Nat)
    (known : ∀ a ∈ selected, present a = true)
    (check : excluded pair triple fuel selected options needed = true) :
    options.countP present < needed := by
  induction fuel generalizing selected options needed with
  | zero =>
    rw [excluded.eq_1] at check
    dsimp only at check
    split at check
    · exact Nat.lt_of_le_of_lt List.countP_le_length (by assumption)
    · split at check
      · exact Nat.lt_of_le_of_lt (greedyCover_bound present pair soundP options) (by assumption)
      · contradiction
  | succ m ih =>
    rw [excluded.eq_1] at check
    dsimp only at check
    split at check
    · exact Nat.lt_of_le_of_lt List.countP_le_length (by assumption)
    · split at check
      · exact Nat.lt_of_le_of_lt (greedyCover_bound present pair soundP options) (by assumption)
      · split at check
        · contradiction
        · rename_i x _
          split at check
          · contradiction
          · rename_i hg
            have hx : x ∈ options := by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hg)).1
            have pos : needed > 0 := by
              have e := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hg)).2
              exact Nat.pos_of_ne_zero (by simpa using e)
            obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp check
            have perm := List.perm_cons_erase hx
            rw [perm.countP_eq present, List.countP_cons]
            cases he : present x
            · simpa only [he, Bool.false_eq_true, ite_false, Nat.add_zero] using
                ih selected (options.erase x) needed known off
            · have keeps : ∀ y ∈ options.erase x, present y = true →
                  compatible pair triple selected x y = true := by
                intro y _ hy
                have hp : pair x y = false := by
                  exact Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (hy.symm.trans (soundP x y h he)))
                have ht : ∀ a ∈ selected, triple a x y = false := by
                  intro a ha
                  exact Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (hy.symm.trans (soundT a x y h (known a ha) he)))
                simp only [compatible, hp, Bool.not_false, Bool.true_and, List.all_eq_true, Bool.not_eq_true']
                exact ht
              have count : ((options.erase x).filter (compatible pair triple selected x)).countP present =
                  (options.erase x).countP present := by
                rw [List.countP_filter]
                apply List.countP_congr
                intro y hy
                by_cases h : present y = true
                · simp [h, keeps y hy h]
                · simp [Bool.eq_false_iff.mpr h]
              have bound := ih (x :: selected) ((options.erase x).filter (compatible pair triple selected x))
                (needed - 1) (fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ he) (known y)) on
              rw [count] at bound
              simp
              omega

end ChordSearch
def rimContactConflict (i j : Fin m) : Bool :=
  decide (cycleStep i 1 = j ∨ cycleStep j 1 = i ∨ cycleStep i 7 = j ∨ cycleStep j 7 = i)

theorem Graph.rimContactConflict_sound {G : Graph n} (cycle : Fin m → Fin n)
    (length : 8 ≤ m) (injective : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m + 1)) (avoid : ¬ G.ContainsC9)
    (v : Fin n) (outside : ∀ i, v ≠ cycle i) (i j : Fin m)
    (conflict : rimContactConflict i j = true)
    (hi : G.neighbourProfile cycle v i = true) :
    G.neighbourProfile cycle v j = false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro hj
  have first : G.Adj v (cycle i) := of_decide_eq_true hi
  have last : G.Adj v (cycle j) := of_decide_eq_true hj
  have consecutive (a : Fin m) (ha : G.Adj v (cycle a))
      (hb : G.Adj v (cycle (cycleStep a 1))) : False := by
    have ne : a ≠ cycleStep a 1 := by
      intro eq
      exact G.loopless _ (eq.symm ▸ rim a)
    obtain ⟨ear, internal⟩ := G.attach_exterior_path cycle injective ne
      (Graph.SimplePath.single G v) (fun _ => outside) (G.symmetric ha) hb
    have bound := G.longestCycle_ear_bound cycle injective rim longest a 1 (by decide)
      (by omega) (by decide : 0 < 0 + 2) ear internal
    omega
  have seven (a : Fin m) (ha : G.Adj v (cycle a))
      (hb : G.Adj v (cycle (cycleStep a 7))) : False := by
    let path := G.path_along_cycle cycle injective rim a (l := 7) (by omega)
    exact avoid (G.containsC9_of_seven_path path v
      (fun k => (outside (cycleStep a k.val)).symm) ha (G.symmetric hb))
  rcases (of_decide_eq_true conflict : cycleStep i 1 = j ∨ cycleStep j 1 = i ∨
      cycleStep i 7 = j ∨ cycleStep j 7 = i) with eq | eq | eq | eq
  · exact consecutive i first (eq.symm ▸ last)
  · exact consecutive j last (eq.symm ▸ first)
  · exact seven i first (eq.symm ▸ last)
  · exact seven j last (eq.symm ▸ first)

private def rimContactCheck (m cap : Nat) : Bool :=
  ChordSearch.excluded (@rimContactConflict m) (fun _ _ _ => false)
    m [] (List.finRange m) (cap + 1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem oddRimContactChecks :
    rimContactCheck 15 5 = true ∧ rimContactCheck 17 6 = true ∧
      rimContactCheck 19 7 = true ∧ rimContactCheck 21 7 = true := by decide +kernel

/-- For the indicated odd cycle lengths the independent contact set
must also omit pairs seven steps apart along the rim. -/
theorem Graph.longest_odd_cycle_contacts_bound {G : Graph n} (cycle : Fin m → Fin n)
    (order : m = 15 ∨ m = 17 ∨ m = 19 ∨ m = 21) (injective : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m + 1)) (avoid : ¬ G.ContainsC9)
    (v : Fin n) (outside : ∀ i, v ≠ cycle i) :
    G.neighbourCountOn cycle v ≤ min 7 ((m - 5) / 2) := by
  have size : 8 ≤ m := by omega
  let cap := min 7 ((m - 5) / 2)
  have checked : rimContactCheck m cap = true := by
    rcases order with rfl | rfl | rfl | rfl
    · exact oddRimContactChecks.1
    · exact oddRimContactChecks.2.1
    · exact oddRimContactChecks.2.2.1
    · exact oddRimContactChecks.2.2.2
  have sound := ChordSearch.excluded_sound (G.neighbourProfile cycle v) rimContactConflict
    (fun _ _ _ => false)
    (G.rimContactConflict_sound cycle size injective rim longest avoid v outside)
    (by simp) m [] (List.finRange m) (cap + 1) (by simp) checked
  exact Nat.le_of_lt_succ sound

/-- Graph order and longest odd cycle order pairs excluded by the contact bounds. -/
def excludedLongestOddCycleOrder (n m : Nat) : Prop :=
  (n = 17 ∧ m = 15) ∨ ((n = 18 ∨ n = 19 ∨ n = 20) ∧ m = 17) ∨
    ((n = 20 ∨ n = 21) ∧ m = 19) ∨ (n = 22 ∧ m = 21)

/-- These longest odd cycles are too long to leave an exterior vertex
with the required degree. -/
theorem Graph.no_longest_odd_cycle_of_small_degree_threshold {G : Graph n}
    (cycle : Fin m → Fin n)
    (orders : excludedLongestOddCycleOrder n m)
    (injective : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (m + 1)) (avoid : ¬ G.ContainsC9)
    (degree : ∀ v, n + 2 ≤ 3 * G.degreeIn (List.finRange n) v) : False := by
  classical
  unfold excludedLongestOddCycleOrder at orders
  let required := (n + 4) / 3
  have minimum (v : Fin n) : required ≤ G.degreeIn (List.finRange n) v := by
    have h := degree v
    dsimp [required]
    omega
  obtain ⟨outside, nd, fresh, _, perm, size⟩ := Graph.partition_around cycle injective
  obtain ⟨v, hv, _⟩ := find_outside (used := []) nd (by simp; omega)
  have bound := G.longest_odd_cycle_contacts_bound cycle (by omega) injective rim longest avoid v (fresh v hv)
  have edgeCount : G.degreeIn (List.finRange n) v =
      G.degreeIn outside v + G.neighbourCountOn cycle v := by
    rw [← G.cycle_degree_eq_contacts, ← G.degreeIn_append]
    unfold Graph.degreeIn
    exact perm.countP_eq _
  have zero : G.degreeIn outside v = 0 := by
    unfold Graph.degreeIn
    apply List.countP_eq_zero.mpr
    intro w hw yes
    have adj : G.Adj v w := of_decide_eq_true yes
    by_cases isOne : outside.length = 1
    · have small := G.degreeIn_le_pred_length hv
      unfold Graph.degreeIn at small
      have positive : 1 ≤ outside.countP (fun x => decide (G.Adj v x)) := by
        change 0 < outside.countP (fun x => decide (G.Adj v x))
        exact List.countP_pos_iff.mpr ⟨w,hw,yes⟩
      omega
    · apply G.longest_cycle_exterior_independent_of_degree cycle (by omega) injective rim longest
        minimum _ v w (fresh v hv) (fresh w hw) adj
      dsimp [required]
      omega
  have lower := minimum v
  rw [edgeCount,zero,Nat.zero_add] at lower
  dsimp [required] at lower
  omega

private def listChordWord (chords : List (Fin n × Fin n)) (word : List (Fin n)) : Bool :=
  if len : word.length = 9 then
    decide word.Nodup && (List.finRange 9).all fun i =>
      let edge := orderedEdge
        (word[i.val]'(len.symm ▸ i.isLt)) (word[(next i).val]'(len.symm ▸ (next i).isLt))
      rimEdge edge || chords.contains edge
  else false

private theorem listChordWord_sound {chords : List (Fin n × Fin n)} {word : List (Fin n)}
    (valid : listChordWord chords word = true) : ∃ labels, validChordWord chords labels := by
  unfold listChordWord at valid
  split at valid
  · rename_i length
    obtain ⟨distinct, sides⟩ := Bool.and_eq_true_iff.mp valid
    refine ⟨fun i => word[i.val]'(length.symm ▸ i.isLt),?_,?_⟩
    · intro i j eq
      exact Fin.ext ((of_decide_eq_true distinct : word.Nodup).eq_of_getElem_eq _ _ eq)
    · intro i
      have check := List.all_eq_true.mp sides i (List.mem_finRange i)
      simpa only [Bool.or_eq_true_iff, List.contains_iff_mem] using check
  · contradiction

private def directions (e : Fin n × Fin n) : List (Fin n × Fin n) :=
  [e,(e.2,e.1)]

/-- Both arcs are included when they fit in a nine-cycle with at least
two chords. A zero-length arc is a single vertex. -/
private def shortArcs (a b : Fin n) : List (Nat × Fin n × Bool) :=
  let fwd := (b.val + n - a.val) % n
  let rev := (a.val + n - b.val) % n
  (if fwd ≤ 7 then [(fwd,a,false)] else []) ++ (if rev ≤ 7 then [(rev,b,true)] else [])

private def arcLabels (arc : Nat × Fin n × Bool) : List (Fin n) :=
  let labels := (List.range (arc.1 + 1)).map (cycleStep arc.2.1)
  if arc.2.2 then labels.reverse else labels

private def pairWord (a b : Fin n × Fin n) : Bool :=
  (directions a).any fun x => (directions b).any fun y =>
    (shortArcs x.2 y.1).any fun p => (shortArcs y.2 x.1).any fun q =>
      p.1 + q.1 == 7 && listChordWord [a,b] (arcLabels p ++ arcLabels q)

private def tripleWord (a b c : Fin n × Fin n) : Bool :=
  (directions a).any fun x => (directions b).any fun y => (directions c).any fun z =>
    (shortArcs x.2 y.1).any fun p => (shortArcs y.2 z.1).any fun q => (shortArcs z.2 x.1).any fun r =>
      p.1 + q.1 + r.1 == 6 && listChordWord [a,b,c] (arcLabels p ++ arcLabels q ++ arcLabels r)

private theorem pairWord_sound {a b : Fin n × Fin n} (word : pairWord a b = true) :
    ∃ labels, validChordWord [a,b] labels := by
  obtain ⟨x, _, w⟩ := List.any_eq_true.mp word
  obtain ⟨y, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨p, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨q, _, w⟩ := List.any_eq_true.mp w
  exact listChordWord_sound (Bool.and_eq_true_iff.mp w).2

private theorem tripleWord_sound {a b c : Fin n × Fin n} (word : tripleWord a b c = true) :
    ∃ labels, validChordWord [a,b,c] labels := by
  obtain ⟨x, _, w⟩ := List.any_eq_true.mp word
  obtain ⟨y, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨z, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨p, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨q, _, w⟩ := List.any_eq_true.mp w
  obtain ⟨r, _, w⟩ := List.any_eq_true.mp w
  exact listChordWord_sound (Bool.and_eq_true_iff.mp w).2

namespace ChordSearch

private abbrev Incident (V E : Type) := V → E → Bool

private def rowScore (pair : E → E → Bool) (selected options : List E)
    (incident : Incident V E) (need : V → Nat) (v : V) : Option (V × Nat × Bool) :=
  let taken := selected.countP (incident v)
  if need v ≤ taken then none else
    let row := options.filter (incident v)
    let cap := (greedyCover pair row).length
    some (v, 2 * (cap + taken - need v) + row.length, decide (cap + taken < need v))

private def weakest (pair : E → E → Bool) (selected options : List E)
    (vertices : List V) (incident : Incident V E) (need : V → Nat) :=
  (vertices.filterMap (rowScore pair selected options incident need)).foldl
    (fun (best : Option (V × Nat × Bool)) row =>
      if let some old := best then
        if row.2.2 || (!old.2.2 && row.2.1 < old.2.1) then some row else best
      else some row) none

private def degreeExcluded [BEq E] (pair : E → E → Bool) (triple : E → E → E → Bool)
    (vertices : List V) (incident : Incident V E) (need : V → Nat)
    (fuel : Nat) (selected options : List E) : Bool :=
  if vertices.any (fun v => (rowScore pair selected options incident need v).any (·.2.2)) then
    true
  else if let some (v, _, _) := weakest pair selected options vertices incident need then
    match fuel, options.find? (incident v) with
    | m + 1, some x =>
      if options.contains x then
        let tail := options.erase x
        degreeExcluded pair triple vertices incident need m selected tail &&
          degreeExcluded pair triple vertices incident need m (x :: selected)
            (tail.filter (compatible pair triple selected x))
      else false
    | _, _ => false
  else false

private theorem degreeExcluded_sound [BEq E] [LawfulBEq E]
    (present : E → Bool) (pair : E → E → Bool) (triple : E → E → E → Bool)
    (soundP : ∀ a b, pair a b = true → present a = true → present b = false)
    (soundT : ∀ a b c, triple a b c = true → present a = true → present b = true → present c = false)
    (vertices : List V) (incident : Incident V E) (need : V → Nat)
    (fuel : Nat) (selected options : List E)
    (known : ∀ a ∈ selected, present a = true)
    (enough : ∀ v ∈ vertices, need v ≤ selected.countP (incident v) +
      (options.filter (incident v)).countP present)
    (check : degreeExcluded pair triple vertices incident need fuel selected options = true) : False := by
  have replay (u : Nat) (S O : List E)
      (ok : ∀ a ∈ S, present a = true)
      (more : ∀ v ∈ vertices, need v ≤ S.countP (incident v) + (O.filter (incident v)).countP present)
      (search : degreeExcluded pair triple vertices incident need u S O = true)
      (step : ∀ m, u = m + 1 → ∀ S' O',
        (∀ a ∈ S', present a = true) →
        (∀ v ∈ vertices, need v ≤ S'.countP (incident v) + (O'.filter (incident v)).countP present) →
        degreeExcluded pair triple vertices incident need m S' O' = true → False) : False := by
    rw [degreeExcluded.eq_1] at search
    dsimp only at search
    split at search
    · rename_i deficient
      obtain ⟨v, hv, lack⟩ := List.any_eq_true.mp deficient
      unfold rowScore at lack
      dsimp only at lack
      split at lack
      · contradiction
      · have cap := greedyCover_bound present pair soundP (O.filter (incident v))
        have count := more v hv
        have insufficient : (greedyCover pair (O.filter (incident v))).length +
            S.countP (incident v) < need v := of_decide_eq_true lack
        omega
    · split at search
      · split at search
        · rename_i _ m x hp
          split at search
          · rename_i member
            have xmem := List.contains_iff_mem.mp member
            obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp search
            have partition (v : V) : (O.filter (incident v)).countP present =
                (if incident v x && present x then 1 else 0) +
                  ((O.erase x).filter (incident v)).countP present := by
              simp only [List.countP_filter]
              rw [(List.perm_cons_erase xmem).countP_eq _, List.countP_cons]
              simp only [Bool.and_comm, Nat.add_comm]
            cases hx : present x
            · apply step m rfl S (O.erase x) ok _ off
              intro v hv
              have h := more v hv
              simpa [partition v, hx] using h
            · let keep := compatible pair triple S x
              have preserves (y : E) (hy : present y = true) : keep y = true := by
                have hp' : pair x y = false := Bool.eq_false_iff.mpr fun h => by
                  rw [soundP x y h hx] at hy
                  contradiction
                have ht : ∀ a ∈ S, triple a x y = false := by
                  intro a ha
                  exact Bool.eq_false_iff.mpr fun h => by
                    rw [soundT a x y h (ok a ha) hx] at hy
                    contradiction
                simp only [keep, compatible, hp', Bool.not_false, Bool.true_and,
                  List.all_eq_true, Bool.not_eq_true']
                exact ht
              have count (v : V) : (((O.erase x).filter keep).filter (incident v)).countP present =
                  ((O.erase x).filter (incident v)).countP present := by
                simp only [List.countP_filter]
                apply List.countP_congr
                intro y _
                cases h : present y
                · simp
                · simp [preserves y h]
              apply step m rfl (x :: S) ((O.erase x).filter keep) _ _ on
              · intro y hy
                exact (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (ok y)
              · intro v hv
                rw [count v, List.countP_cons]
                have bound := more v hv
                rw [partition v] at bound
                simp only [hx,Bool.and_true] at bound
                omega
          · contradiction
        · contradiction
      · contradiction
  induction fuel generalizing selected options with
  | zero =>
    exact replay 0 selected options known enough check (by simp)
  | succ m ih =>
    apply replay (m + 1) selected options known enough check
    intro k hk
    have : m = k := by omega
    subst k
    exact ih

end ChordSearch

private def excludeRoot (pair : E → E → Bool) (triple : E → E → E → Bool) [BEq E]
    (fuel : Nat) (options : List E) (needed : Nat) (anchor : Option E) : Bool :=
  match anchor with
  | none => ChordSearch.excluded pair triple fuel [] options needed
  | some e => ChordSearch.excluded pair triple fuel [e]
      ((options.erase e).filter fun x => !pair e x) (needed - 1)

private theorem excludeRoot_sound [BEq E] [LawfulBEq E]
    (present : E → Bool) (pair : E → E → Bool) (triple : E → E → E → Bool)
    (soundP : ∀ a b, pair a b = true → present a = true → present b = false)
    (soundT : ∀ a b c, triple a b c = true → present a = true → present b = true → present c = false)
    (fuel : Nat) (options : List E) (needed : Nat) (anchor : Option E)
    (anchored : ∀ e, anchor = some e → e ∈ options ∧ present e = true)
    (check : excludeRoot pair triple fuel options needed anchor = true) :
    options.countP present < needed := by
  cases anchor with
  | none =>
    exact ChordSearch.excluded_sound present pair triple soundP soundT fuel [] options needed (by simp) check
  | some e =>
    obtain ⟨he, chosen⟩ := anchored e rfl
    have alone : ∀ x ∈ [e], present x = true := by simpa using chosen
    have bound := ChordSearch.excluded_sound present pair triple soundP soundT fuel [e]
      ((options.erase e).filter fun x => !pair e x) (needed - 1) alone check
    have keeps : ((options.erase e).filter fun x => !pair e x).countP present =
        (options.erase e).countP present := by
      rw [List.countP_filter]
      apply List.countP_congr
      intro x _
      by_cases hx : present x = true
      · have noPair : pair e x = false := Bool.eq_false_iff.mpr
          (fun h => Bool.noConfusion (hx.symm.trans (soundP e x h chosen)))
        simp [hx,noPair]
      · simp [Bool.eq_false_iff.mpr hx]
    rw [keeps] at bound
    rw [(List.perm_cons_erase he).countP_eq present, List.countP_cons]
    simp only [chosen, ite_true]
    omega

private theorem valid_cycle_of_excludeRoot (options chords : List (Fin n × Fin n))
    (sub : List.Sublist chords options)
    (pair : (Fin n × Fin n) → (Fin n × Fin n) → Bool)
    (triple : (Fin n × Fin n) → (Fin n × Fin n) → (Fin n × Fin n) → Bool)
    (hpair : ∀ a b, pair a b = true → ∃ labels, validChordWord [a,b] labels)
    (htriple : ∀ a b c, triple a b c = true → ∃ labels, validChordWord [a,b,c] labels)
    (fuel needed : Nat) (anchor : Option (Fin n × Fin n))
    (anchors : ∀ e, anchor = some e → e ∈ chords) (dense : needed ≤ chords.length)
    (check : excludeRoot pair triple fuel options needed anchor = true) :
    ∃ labels, validChordWord chords labels := by
  apply Classical.byContradiction
  intro none
  let present (e : Fin n × Fin n) := chords.contains e
  have noExt {clause : List (Fin n × Fin n)} (inside : clause ⊆ chords)
      (found : ∃ labels, validChordWord clause labels) : False := by
    obtain ⟨labels, valid⟩ := found
    exact none ⟨labels,valid.1,fun i => (valid.2 i).elim Or.inl (fun e => Or.inr (inside e))⟩
  have pairSound (a b) (h : pair a b = true) (ha : present a = true) : present b = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    apply noExt _ (hpair a b h)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun e => e ▸ List.contains_iff_mem.mp ha) (fun e => e ▸ List.contains_iff_mem.mp hb)
  have tripleSound (a b c) (h : triple a b c = true) (ha : present a = true) (hb : present b = true) :
      present c = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    apply noExt _ (htriple a b c h)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e
    · exact e ▸ List.contains_iff_mem.mp ha
    · exact e ▸ List.contains_iff_mem.mp hb
    · exact e ▸ List.contains_iff_mem.mp hc
  have bound := excludeRoot_sound present pair triple pairSound tripleSound fuel options needed anchor
    (fun e eq => ⟨sub.subset (anchors e eq), List.contains_iff_mem.mpr (anchors e eq)⟩) check
  have lower : chords.length ≤ options.countP present := by
    rw [← List.countP_eq_length.mpr (fun e he => List.contains_iff_mem.mpr he)]
    exact sub.countP_le
  omega

private def chordAnchors (n : Nat) : List (Option (Fin n × Fin n)) :=
  if n % 2 = 1 then [none] else (chordPairs n).filterMap fun (e : Fin n × Fin n) =>
    if e.1.val == 0 && e.2.val % 2 == 0 && e.2.val ≤ n / 2 then some (some e) else none

private def incidentEdge (v : Fin n) (e : Fin n × Fin n) : Bool :=
  decide (e.1 = v ∨ e.2 = v)

private theorem Graph.degree_le_rim_and_chords {G : Graph n} (hn : 10 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9) (v : Fin n) :
    G.degreeIn (List.finRange n) v ≤ 2 +
      ((chordPairs n).filter (incidentEdge v)).countP
        (fun e => by classical exact decide (G.Adj e.1 e.2)) := by
  classical
  let next := cycleStep v 1
  let prev := cycleStep v (n - 1)
  let present := fun (e : Fin n × Fin n) => decide (G.Adj e.1 e.2)
  let edges := ((chordPairs n).filter (incidentEdge v)).filter present
  let neighbours := (List.finRange n).filter fun u => decide (G.Adj v u)
  let extra := neighbours.filter fun u => decide (u ≠ next ∧ u ≠ prev)
  have all (u : Fin n) (hu : u ∈ extra) : orderedEdge v u ∈ edges := by
    have adj : G.Adj v u := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hu).1).2
    obtain ⟨skipNext,skipPrev⟩ := (of_decide_eq_true (List.mem_filter.mp hu).2 :
      u ≠ next ∧ u ≠ prev)
    have distinct : v ≠ u := fun h => G.loopless v (h ▸ adj)
    have g : G.Adj (orderedEdge v u).1 (orderedEdge v u).2 := G.adj_orderedEdge.mpr adj
    have noRim : rimEdge (orderedEdge v u) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hu : cycleStep v 1 = u ∨ cycleStep u 1 = v := by
        rcases (of_decide_eq_true h : cycleStep (orderedEdge v u).1 1 = (orderedEdge v u).2 ∨
          cycleStep (orderedEdge v u).2 1 = (orderedEdge v u).1) with he | he
        · by_cases hv : v < u
          · exact Or.inl (by simpa [orderedEdge,hv] using he)
          · exact Or.inr (by simpa [orderedEdge,hv] using he)
        · by_cases hv : v < u
          · exact Or.inr (by simpa [orderedEdge,hv] using he)
          · exact Or.inl (by simpa [orderedEdge,hv] using he)
      rcases hu with a | b
      · exact skipNext a.symm
      · have h := congrArg (fun w => cycleStep w (n - 1)) b
        rw [cycleStep_add, show 1 + (n - 1) = n by omega, cycleStep_period] at h
        exact skipPrev h
    have noJump : eightJump (orderedEdge v u) = false :=
      Bool.eq_false_iff.mpr (fun h => G.absent_jump hn rim avoid h g)
    have ordered : (orderedEdge v u).1 < (orderedEdge v u).2 := by
      by_cases hv : v < u
      · simp [orderedEdge,hv]
      · simp only [orderedEdge,hv,ite_false]
        have hne := fun eq : u.val = v.val => distinct (Fin.ext eq.symm)
        change ¬v.val < u.val at hv
        change u.val < v.val
        omega
    have touches : incidentEdge v (orderedEdge v u) = true := by
      by_cases h : v < u <;> simp [incidentEdge, orderedEdge, h]
    simp only [edges, chordPairs, List.mem_filter]
    exact ⟨⟨⟨ordered_mem_edgePairs ordered,by simp [noRim,noJump]⟩,touches⟩,decide_eq_true g⟩
  have mapInj : Function.Injective (orderedEdge v) := by
    intro a b eq
    by_cases ha : v < a <;> by_cases hb : v < b <;>
      simp only [orderedEdge,ha,hb,ite_true,ite_false,Prod.mk.injEq] at eq
    · exact eq.2
    · exact eq.2.trans eq.1
    · exact eq.1.trans eq.2
    · exact eq.1
  have extraLength : extra.length ≤ edges.length := by
    have nd : extra.Nodup := ((List.nodup_finRange n).filter _).filter _
    have ndMap : (extra.map (orderedEdge v)).Nodup := nd.map _ (fun _ _ h eq => h (mapInj eq))
    have sub : extra.map (orderedEdge v) ⊆ edges := by
      intro _ h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact all u hu
    have cap := ndMap.length_le_of_subset sub
    simpa only [List.length_map] using cap
  have cap : neighbours.length ≤ (next :: prev :: extra).length := by
    have nd : neighbours.Nodup := (List.nodup_finRange n).filter _
    apply nd.length_le_of_subset
    intro u hu
    by_cases a : u = next
    · simp [a]
    by_cases b : u = prev
    · simp [b]
    simp [extra,a,b,hu]
  have count : G.degreeIn (List.finRange n) v = neighbours.length := by
    simp [Graph.degreeIn, neighbours, List.countP_eq_length_filter]
  rw [count]
  simp only [List.length_cons] at cap
  rw [show edges.length = ((chordPairs n).filter (incidentEdge v)).countP present from
    (List.countP_eq_length_filter ..).symm] at extraLength
  dsimp only [present] at extraLength
  omega

/-- Exact checker for the Hamiltonian case with a prescribed minimum degree. -/
def brandtHamiltonianDegreeCheck (n required : Nat) : Bool :=
  let cs := chordPairs n
  (chordAnchors n).all fun anchor =>
    let selected := anchor.toList
    let options := match anchor with
      | none => cs
      | some a => (cs.erase a).filter (fun e => !pairWord a e)
    ChordSearch.degreeExcluded pairWord tripleWord (List.finRange n) incidentEdge
      (fun _ => required - 2) cs.length selected options

private theorem Graph.no_normalized_rim_of_brandtHamiltonianDegreeCheck {G : Graph n} (hn : 10 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1))
    (parity : n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
      G.Adj ⟨0,by omega⟩ jump)
    (degree : ∀ v, required ≤ G.degreeIn (List.finRange n) v)
    (check : brandtHamiltonianDegreeCheck n required = true) : G.ContainsC9 := by
  classical
  apply Classical.byContradiction
  intro avoid
  let present := fun (e : Fin n × Fin n) => decide (G.Adj e.1 e.2)
  have pairSound (a b : Fin n × Fin n) (h : pairWord a b = true)
      (ha : present a = true) : present b = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨word,valid⟩ := pairWord_sound h
    apply G.forbidden_chords_of_word rim avoid word [a,b] valid
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact of_decide_eq_true ha
    · exact of_decide_eq_true hb
  have tripleSound (a b c : Fin n × Fin n) (h : tripleWord a b c = true)
      (ha : present a = true) (hb : present b = true) : present c = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    obtain ⟨word,valid⟩ := tripleWord_sound h
    apply G.forbidden_chords_of_word rim avoid word [a,b,c] valid
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact of_decide_eq_true ha
    · exact of_decide_eq_true hb
    · exact of_decide_eq_true hc
  have rows (v : Fin n) : required - 2 ≤
      ((chordPairs n).filter (incidentEdge v)).countP present := by
    have a := G.degree_le_rim_and_chords hn rim avoid v
    have b := degree v
    dsimp only [present]
    omega
  by_cases odd : n % 2 = 1
  · have root := List.all_eq_true.mp check none (by simp [chordAnchors,odd])
    simp only [Option.toList] at root
    exact ChordSearch.degreeExcluded_sound present pairWord tripleWord pairSound tripleSound
      (List.finRange n) incidentEdge (fun _ => required - 2) (chordPairs n).length [] (chordPairs n)
        (by simp) (fun v _ => by simpa using rows v) root
  obtain ⟨jump,lo,hi,even,adj⟩ := parity.resolve_left odd
  let a : Fin n × Fin n := (⟨0,by omega⟩,jump)
  have amem : a ∈ chordPairs n := by
    have hr : rimEdge a = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rcases (of_decide_eq_true h : cycleStep a.1 1 = a.2 ∨ cycleStep a.2 1 = a.1) with one | wrap
      · have eq := congrArg Fin.val one
        change 1 % n = jump.val at eq
        rw [Nat.mod_eq_of_lt (by omega)] at eq
        omega
      · have eq := congrArg Fin.val wrap
        change (jump.val + 1) % n = 0 at eq
        rw [Nat.mod_eq_of_lt (by omega)] at eq
        omega
    have hj : eightJump a = false := Bool.eq_false_iff.mpr (fun h => G.absent_jump hn rim avoid h adj)
    exact List.mem_filter.mpr ⟨ordered_mem_edgePairs (show 0 < jump.val by omega), by simp [hr,hj]⟩
  have rootMem : some a ∈ chordAnchors n := by
    simp only [chordAnchors, odd, ite_false, List.mem_filterMap]
    exact ⟨a,amem,by simp [a,hi,even]⟩
  have root := List.all_eq_true.mp check (some a) rootMem
  have ha : present a = true := decide_eq_true adj
  let options := ((chordPairs n).erase a).filter (fun e => !pairWord a e)
  have count (v : Fin n) : ((chordPairs n).filter (incidentEdge v)).countP present =
      (if incidentEdge v a then 1 else 0) + (options.filter (incidentEdge v)).countP present := by
    have rest : (options.filter (incidentEdge v)).countP present =
        (((chordPairs n).erase a).filter (incidentEdge v)).countP present := by
      simp only [options, List.countP_filter]
      apply List.countP_congr
      intro e _
      cases h : present e
      · simp
      · have keep : pairWord a e = false := Bool.eq_false_iff.mpr fun bad =>
          Bool.noConfusion (h.symm.trans (pairSound a e bad ha))
        simp [keep]
    rw [rest]
    simp only [List.countP_filter]
    rw [(List.perm_cons_erase amem).countP_eq _,List.countP_cons]
    simp [ha,Nat.add_comm]
  exact ChordSearch.degreeExcluded_sound present pairWord tripleWord pairSound tripleSound
    (List.finRange n) incidentEdge (fun _ => required - 2) (chordPairs n).length [a] options
    (by simpa using ha) (fun v _ => by simpa [count v,List.countP_cons] using rows v) root

section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

theorem brandtHamiltonianDegreeCheck17 : brandtHamiltonianDegreeCheck 17 7 = true := by decide +kernel

end

/-- A checked order of the Hamiltonian degree-threshold specialization
of Brandt–Faudree–Goddard. -/
theorem Graph.containsC9_of_hamiltonian_degree_threshold {G : Graph n}
    (lower : 10 ≤ n) (notBipartite : ¬ G.Bipartite)
    (degree : ∀ v, n + 2 ≤ 3 * G.degreeIn (List.finRange n) v)
    (checked : brandtHamiltonianDegreeCheck n ((n + 4) / 3) = true)
    (hamiltonian : G.HasCycleAtLeast n) : G.ContainsC9 := by
  classical
  obtain ⟨m, length, cycle, injective, rim⟩ := hamiltonian
  have cap : m ≤ n := VertexSubset.order_le ⟨m,cycle,injective⟩
  have equal : m = n := by omega
  subst m
  have prove (labels : Fin n → Fin n) (inj : Function.Injective labels)
      (edges : ∀ i, G.Adj (labels i) (labels (cycleStep i 1)))
      (parity : n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧
        jump.val % 2 = 0 ∧ G.Adj (labels ⟨0,by omega⟩) (labels jump)) : G.ContainsC9 := by
    apply G.containsC9_of_induced labels inj
    apply (G.induced labels).no_normalized_rim_of_brandtHamiltonianDegreeCheck
      (by omega) edges parity _ checked
    intro v
    have bound := degree (labels v)
    have eq : (G.induced labels).degreeIn (List.finRange n) v =
        G.degreeIn (List.finRange n) (labels v) := by
      rw [G.degreeIn_induced]
      unfold Graph.degreeIn
      exact (spanning_labels_perm labels inj).countP_eq _
    omega
  by_cases even : n % 2 = 0
  · obtain ⟨labels, inj, edges, parity⟩ :=
      G.normalized_hamiltonian_cycle (by omega) even notBipartite cycle injective rim
    exact prove labels inj edges (Or.inr parity)
  · exact prove cycle injective rim (Or.inl (by omega))

def brandtChordOrderCheck (n : Nat) : Bool :=
  let cs := chordPairs n
  (chordAnchors n).all (excludeRoot pairWord tripleWord cs.length cs (brandtThreshold n + 1 - n))


private theorem valid_cycle_of_brandtChordOrderCheck (n : Nat) (lo : 10 ≤ n)
    (check : brandtChordOrderCheck n = true) (chords : List (Fin n × Fin n))
    (sub : chords.Sublist (chordPairs n))
    (normalized : n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
      (⟨0,by omega⟩,jump) ∈ chords)
    (dense : brandtThreshold n < n + chords.length) : ∃ labels, validChordWord chords labels := by
  let cs := chordPairs n
  have checked : ∀ anchor ∈ chordAnchors n,
      excludeRoot pairWord tripleWord cs.length cs (brandtThreshold n + 1 - n) anchor = true :=
    List.all_eq_true.mp check
  have exclude (anchor : Option (Fin n × Fin n)) (h : anchor ∈ chordAnchors n)
      (anchors : ∀ e, anchor = some e → e ∈ chords) : ∃ labels, validChordWord chords labels :=
    valid_cycle_of_excludeRoot cs chords sub pairWord tripleWord
      (fun _ _ h => pairWord_sound h) (fun _ _ _ h => tripleWord_sound h)
      cs.length (brandtThreshold n + 1 - n) anchor anchors (by omega) (checked anchor h)
  by_cases odd : n % 2 = 1
  · exact exclude none (by simp [chordAnchors,odd]) (by simp)
  · rcases normalized.resolve_left odd with ⟨jump,lb,ub,par,edge⟩
    let e : Fin n × Fin n := (⟨0,by omega⟩, jump)
    have hmem : some e ∈ chordAnchors n := by
      simp only [chordAnchors, odd, ite_false, List.mem_filterMap]
      refine ⟨e, sub.subset edge, ?_⟩
      simp [e, ub, par]
    exact exclude (some e) hmem (fun f eq => Option.some.inj eq ▸ edge)

section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem check10 : brandtChordOrderCheck 10 = true := by decide +kernel
private theorem check11 : brandtChordOrderCheck 11 = true := by decide +kernel
private theorem check12 : brandtChordOrderCheck 12 = true := by decide +kernel
private theorem check13 : brandtChordOrderCheck 13 = true := by decide +kernel
private theorem check14 : brandtChordOrderCheck 14 = true := by decide +kernel
private theorem check15 : brandtChordOrderCheck 15 = true := by decide +kernel

end

private theorem small_chordOrderCheck (n : Nat) (lo : 10 ≤ n) (hi : n ≤ 15) :
    brandtChordOrderCheck n = true := by
  have choices : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

/-- The finite checker has discharged orders ten through fifteen. Its
remaining outputs suffice to validate all of Brandt's chord cases. -/
theorem brandtNineChordSearch_of_order_checks
    (remaining : ∀ n, 16 ≤ n → n ≤ 24 → brandtChordOrderCheck n = true) : BrandtNineChordSearch := by
  intro n lo hi
  apply valid_cycle_of_brandtChordOrderCheck n lo
  by_cases known : n ≤ 15
  · exact small_chordOrderCheck n lo known
  · exact remaining n (by omega) hi

theorem brandtNineHamiltonianThrough_of_chord_cases {limit : Nat}
    (check : BrandtNineChordCases limit) : BrandtNineHamiltonianThrough limit := by
  classical
  intro n G lower upper nonbipartite dense hamilton
  obtain ⟨cycle, hinj, edges⟩ := hamilton
  have reduce (labels : Fin n → Fin n) (inj : Function.Injective labels)
      (rim : ∀ i, G.Adj (labels i) (labels (cycleStep i 1)))
      (anchor : n % 2 = 1 ∨ ∃ jump : Fin n, 2 ≤ jump.val ∧ jump.val ≤ n / 2 ∧ jump.val % 2 = 0 ∧
        (G.induced labels).Adj ⟨0,by omega⟩ jump) : G.ContainsC9 := by
    apply G.containsC9_of_induced labels inj
    apply check n (G.induced labels) lower upper rim anchor
    rwa [Graph.edgeCount_of_spanning_labels G labels inj]
  by_cases even : n % 2 = 0
  · obtain ⟨labels,inj,rim,anchor⟩ := G.normalized_hamiltonian_cycle lower even nonbipartite cycle hinj edges
    exact reduce labels inj rim (Or.inr anchor)
  · exact reduce cycle hinj edges (Or.inl (by omega))

/-- The smaller nonbipartite graph keeps the longest cycle and the density
threshold. A bipartite remainder instead gives the cycle directly. -/
private theorem brandtNineThrough_of_bounded_hamiltonian {limit : Nat} (bounded : limit ≤ 24)
    (hamiltonian : BrandtNineHamiltonianThrough limit) : BrandtNineThrough limit := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hn nonbipartite long dense
    have hn24 : n ≤ 24 := Nat.le_trans hn bounded
    let p (m : Nat) := 9 ≤ m ∧ ∃ cycle : Fin m → Fin n,
      Function.Injective cycle ∧ ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨m, ⟨hm, cycle, inj, edges⟩, high⟩ := exists_maximal_nat_of_bound p n long (by
      intro m hm
      obtain ⟨_, verts, hinj, _⟩ := hm
      exact VertexSubset.order_le ⟨m,verts,hinj⟩)
    have longest : ¬ G.HasCycleAtLeast (m + 1) := by
      rintro ⟨d,hd,verts,inj',edges'⟩
      have cap := high d (show p d from ⟨by omega,verts,inj',edges'⟩)
      omega
    by_cases h9 : m = 9
    · subst m
      exact ⟨cycle,inj,edges⟩
    have mn : m ≤ n := VertexSubset.order_le ⟨m,cycle,inj⟩
    by_cases full : m = n
    · subst m
      exact hamiltonian n G (by omega) hn nonbipartite dense ⟨cycle,inj,edges⟩
    have nonspanning : m < n := by omega
    obtain ⟨v, fresh, low⟩ := G.exists_low_degree_outside_longest_cycle cycle
      (by omega) inj edges longest nonspanning
    let rest := outsideVertex v
    let f := inList rest
    let H := G.induced f
    have hr : rest.length = n - 1 := by
      simp only [rest, List.length_erase_of_mem (List.mem_finRange v), List.length_finRange]
    have loss : G.edgeCount = G.edgeCountIn rest + G.degreeIn (List.finRange n) v := by
      rw [← G.edgeCountIn_finRange]
      exact G.edgeCountIn_erase (List.mem_finRange v)
    have restDense : brandtThreshold (n - 1) < G.edgeCountIn rest := by
      have budget := brandtThreshold_delete_le n hn24
      omega
    have edgeCount : H.edgeCount = G.edgeCountIn rest := by
      rw [← H.edgeCountIn_finRange, G.edgeCountIn_induced f, map_inList_finRange]
    have injective : Function.Injective f := inList_injective _ ((List.nodup_finRange n).erase _)
    have covers {u : Fin n} (hu : u ≠ v) : ∃ i, f i = u :=
      exists_inList_of_mem (mem_outsideVertex.mpr hu)
    by_cases bipartite : H.Bipartite
    · obtain ⟨part, across⟩ := bipartite
      let extend (u : Fin n) : Bool := decide (∃ i, f i = u ∧ part i = true)
      have onRest (i : Fin rest.length) : extend (f i) = part i := by
        cases h : part i
        · apply decide_eq_false
          rintro ⟨j, eq, hj⟩
          exact Bool.false_ne_true (h.symm.trans ((injective eq) ▸ hj))
        · exact decide_eq_true ⟨i,rfl,h⟩
      refine G.containsC9_of_dense_bipartite_deletion hn24 v nonbipartite cycle hm inj edges
        (fun i => (fresh i).symm) restDense extend ?_
      intro a b ha hb edge
      obtain ⟨i,rfl⟩ := covers ha
      obtain ⟨j,rfl⟩ := covers hb
      rw [onRest i,onRest j]
      exact across i j edge
    · have hlong : H.HasLongCycle := by
        have h (i : Fin m) : ∃ j, f j = cycle i := covers (fresh i).symm
        let chosen (i : Fin m) := Classical.choose (h i)
        have eq (i : Fin m) : f (chosen i) = cycle i := Classical.choose_spec (h i)
        refine ⟨m,hm,chosen,fun i j h => inj ((eq i).symm.trans ((congrArg f h).trans (eq j))),?_⟩
        intro i
        change G.Adj (f (chosen i)) (f (chosen (cycleStep i 1)))
        rw [eq,eq]
        exact edges i
      have denseH : brandtThreshold rest.length < H.edgeCount := by
        rw [edgeCount]
        exact (congrArg brandtThreshold hr).symm ▸ restDense
      have less : rest.length < n := by omega
      have small : rest.length ≤ limit := by omega
      exact G.containsC9_of_induced f injective
        (ih rest.length less H small bipartite hlong denseH)

theorem brandtNineThrough_of_hamiltonian
    (hamiltonian : BrandtNineHamiltonianThrough 24) : BrandtNineThrough 24 :=
  brandtNineThrough_of_bounded_hamiltonian (by decide) hamiltonian

section
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

private theorem check16 : brandtChordOrderCheck 16 = true := by decide +kernel
private theorem check17 : brandtChordOrderCheck 17 = true := by decide +kernel
private theorem check18 : brandtChordOrderCheck 18 = true := by decide +kernel
private theorem check19 : brandtChordOrderCheck 19 = true := by decide +kernel

end

/-- The fine Brandt bound with the Hamiltonian checks needed for a
nineteen-vertex remainder. -/
theorem brandtNineThrough19 : BrandtNineThrough 19 := by
  apply brandtNineThrough_of_bounded_hamiltonian (by decide)
  apply brandtNineHamiltonianThrough_of_chord_cases
  apply brandtNineChordCases_of_bounded_search (by decide)
  intro n lo hi
  apply valid_cycle_of_brandtChordOrderCheck n lo
  by_cases small : n ≤ 15
  · exact small_chordOrderCheck n lo small
  have choices : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact check16
  · exact check17
  · exact check18
  · exact check19

#print axioms brandtNineThrough19

/-- The two degree lists of an adjacent pair contain disjoint matched
opportunities. Each pair of opportunities closes a nine-cycle. -/
private def spokeMatching : Nat → List (Nat × Nat)
  | 10 => [(4, 2), (5, 3), (6, 4), (7, 5)]
  | 11 => [(4, 1), (6, 3), (7, 4), (9, 6), (2, 8)]
  | 12 => [(5, 1), (6, 2), (10, 4), (9, 5), (2, 8), (3, 9)]
  | 13 => [(6, 1), (7, 2), (9, 3), (10, 5), (11, 6), (2, 8), (3, 9), (4, 10)]
  | 14 => [(7, 1), (9, 3), (10, 4), (12, 6), (2, 8), (3, 9), (4, 10), (5, 11)]
  | 15 => [(9, 2), (10, 3), (11, 4), (12, 5), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12)]
  | 16 => [(9, 1), (10, 2), (11, 3), (12, 4), (13, 5), (14, 6), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13)]
  | 17 => [(10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13)]
  | 18 => [(11, 1), (12, 2), (13, 3), (14, 4), (15, 5), (16, 6), (2, 8), (4, 10), (5, 11), (6, 12), (7, 13), (9, 15)]
  | 19 => [(12, 1), (13, 2), (14, 3), (15, 4), (16, 5), (17, 6), (2, 8), (3, 9), (5, 11), (6, 12), (7, 13), (9, 15), (10, 16)]
  | 20 => [(13, 1), (14, 2), (15, 3), (16, 4), (17, 5), (18, 6), (2, 8), (3, 9), (4, 10), (6, 12), (7, 13), (9, 15), (10, 16), (11, 17)]
  | 21 => [(14, 1), (15, 2), (16, 3), (17, 4), (18, 5), (19, 6), (2, 8), (3, 9), (4, 10), (5, 11), (7, 13), (9, 15), (10, 16), (11, 17), (12, 18)]
  | 22 => [(7, 1), (16, 2), (17, 3), (18, 4), (19, 5), (20, 6), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (9, 15), (10, 16), (11, 17), (12, 18), (13, 19)]
  | 23 => [(16, 1), (17, 2), (18, 3), (19, 4), (20, 5), (21, 6), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (9, 15), (10, 16), (11, 17), (12, 18), (13, 19), (14, 20)]
  | 24 => [(17, 1), (18, 2), (9, 3), (20, 4), (21, 5), (22, 6), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (10, 16), (11, 17), (12, 18), (13, 19), (14, 20), (15, 21)]
  | _ => []

private def availableSpokes (a : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => (i != a) && !eightJump (orderedEdge a i)

private def spokeLabels (n : Nat) (hn : 0 < n) : List (Fin n × Fin n) :=
  (spokeMatching n).map fun (a,b) => (⟨a % n,Nat.mod_lt _ hn⟩, ⟨b % n,Nat.mod_lt _ hn⟩)

private def spokeMatchingValid (n : Nat) (lo : 10 ≤ n) : Prop :=
  let L : Fin n := ⟨0,by omega⟩
  let R : Fin n := ⟨n - 1,by omega⟩
  let M := spokeLabels n (by omega)
  (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
    M.all (fun (i,j) => (availableSpokes L).contains i && (availableSpokes R).contains j &&
      pairWord (orderedEdge L i) (orderedEdge R j)) = true ∧
    (availableSpokes L).length + (availableSpokes R).length ≤ n + M.length

private instance (n : Nat) (lo : 10 ≤ n) : Decidable (spokeMatchingValid n lo) := by
  unfold spokeMatchingValid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem spokeMatching_correct (q : Fin 25) (lo : 10 ≤ q.val) : spokeMatchingValid q.val lo := by
  revert q
  decide +kernel

private theorem count_of_disjoint_matches {α : Type} [DecidableEq α]
    (p q : α → Bool) (L R : List α) (M : List (α × α))
    (ndL : L.Nodup) (ndR : R.Nodup)
    (matchL : (M.map Prod.fst).Nodup) (matchR : (M.map Prod.snd).Nodup)
    (valid : ∀ e ∈ M, e.1 ∈ L ∧ e.2 ∈ R ∧ ¬ (p e.1 = true ∧ q e.2 = true)) :
    L.countP p + R.countP q + M.length ≤ L.length + R.length := by
  induction M generalizing L R with
  | nil =>
    have hL := List.countP_le_length (l := L) (p := p)
    have hR := List.countP_le_length (l := R) (p := q)
    simp
    omega
  | cons e tail ih =>
    obtain ⟨inL,inR,forbid⟩ := valid e (by simp)
    obtain ⟨absL, ndL'⟩ := List.nodup_cons.mp matchL
    obtain ⟨absR, ndR'⟩ := List.nodup_cons.mp matchR
    have tailValid (f) (hf : f ∈ tail) :
        f.1 ∈ L.erase e.1 ∧ f.2 ∈ R.erase e.2 ∧ ¬ (p f.1 = true ∧ q f.2 = true) := by
      obtain ⟨l,r,no⟩ := valid f (List.mem_cons_of_mem _ hf)
      exact ⟨ndL.mem_erase_iff.mpr ⟨fun eq => absL (eq ▸ List.mem_map_of_mem hf),l⟩,
        ndR.mem_erase_iff.mpr ⟨fun eq => absR (eq ▸ List.mem_map_of_mem hf),r⟩,no⟩
    have cap := ih (L.erase e.1) (R.erase e.2) (ndL.erase _) (ndR.erase _) ndL' ndR' tailValid
    rw [List.length_erase_of_mem inL, List.length_erase_of_mem inR] at cap
    rw [(List.perm_cons_erase inL).countP_eq p, (List.perm_cons_erase inR).countP_eq q]
    simp only [List.countP_cons, List.length_cons]
    have lpos : 0 < L.length := List.length_pos_of_mem inL
    have rpos : 0 < R.length := List.length_pos_of_mem inR
    by_cases p e.1 = true <;> by_cases q e.2 = true <;> simp_all <;> omega

private theorem Graph.degreeIn_eq_count_available {G : Graph n} (lo : 10 ≤ n)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9) (x : Fin n) :
    G.degreeIn (List.finRange n) x = (availableSpokes x).countP (fun i => by
      classical exact decide (G.Adj x i)) := by
  classical
  rw [availableSpokes, List.countP_filter, Graph.degreeIn]
  apply List.countP_congr
  intro i _
  by_cases h : G.Adj x i
  · have ne : i ≠ x := fun eq => G.loopless x (eq ▸ h)
    have no : eightJump (orderedEdge x i) = false := by
      apply Bool.eq_false_iff.mpr
      exact fun hJ => G.absent_jump lo rim avoid hJ (G.adj_orderedEdge.mpr h)
    simp [h,ne,no]
  · simp [h]

private theorem Graph.adjacent_degree_bound {G : Graph n} (lo : 10 ≤ n) (hi : n ≤ 24)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9) :
    G.degreeIn (List.finRange n) ⟨0,by omega⟩ +
      G.degreeIn (List.finRange n) ⟨n-1,by omega⟩ ≤ n := by
  classical
  let L : Fin n := ⟨0,by omega⟩
  let R : Fin n := ⟨n-1,by omega⟩
  let M := spokeLabels n (by omega)
  obtain ⟨ndL, ndR, pairs, size⟩ := spokeMatching_correct ⟨n,by omega⟩ lo
  have compatible (e : Fin n × Fin n) (mem : e ∈ M) :
      e.1 ∈ availableSpokes L ∧ e.2 ∈ availableSpokes R ∧
        ¬ (decide (G.Adj L e.1) = true ∧ decide (G.Adj R e.2) = true) := by
    have h := List.all_eq_true.mp pairs e mem
    obtain ⟨⟨hL,hR⟩,forbid⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨List.contains_iff_mem.mp hL,List.contains_iff_mem.mp hR,?_⟩
    rintro ⟨left,right⟩
    obtain ⟨word, valid⟩ := pairWord_sound forbid
    apply G.forbidden_chords_of_word rim avoid word _ valid
    intro chord memChord
    simp only [List.mem_cons, List.not_mem_nil, or_false] at memChord
    exact memChord.elim (fun e => e ▸ G.adj_orderedEdge.mpr (of_decide_eq_true left))
      (fun e => e ▸ G.adj_orderedEdge.mpr (of_decide_eq_true right))
  have cap := count_of_disjoint_matches (fun i => decide (G.Adj L i)) (fun i => decide (G.Adj R i))
    (availableSpokes L) (availableSpokes R) M ((List.nodup_finRange n).filter _)
    ((List.nodup_finRange n).filter _) ndL ndR compatible
  rw [← G.degreeIn_eq_count_available lo rim avoid L, ← G.degreeIn_eq_count_available lo rim avoid R] at cap
  change (availableSpokes L).length + (availableSpokes R).length ≤ n + M.length at size
  change G.degreeIn _ L + G.degreeIn _ R ≤ n
  omega


private theorem Graph.degreeIn_spanning_labels (G : Graph n)
    (f : Fin n → Fin n) (inj : Function.Injective f) (i : Fin n) :
    (G.induced f).degreeIn (List.finRange n) i = G.degreeIn (List.finRange n) (f i) := by
  classical
  rw [Graph.degreeIn, Graph.degreeIn, ← (spanning_labels_perm f inj).countP_eq
    (fun y => decide (G.Adj (f i) y)), List.countP_map]
  rfl

private theorem Graph.edgeCount_le_quarter_of_rim {G : Graph n} (lo : 10 ≤ n) (hi : n ≤ 24)
    (rim : ∀ i, G.Adj i (cycleStep i 1)) (avoid : ¬ G.ContainsC9) :
    G.edgeCount ≤ n * n / 4 := by
  let degree := G.degreeIn (List.finRange n)
  have localBound (i : Fin n) : degree i + degree (cycleStep i 1) ≤ n := by
    let labels (j : Fin n) := cycleStep (cycleStep i 1) j.val
    have hinj : Function.Injective labels := cycleRotation_injective _
    let H := G.induced labels
    have no : ¬ H.ContainsC9 := fun cycle => avoid (G.containsC9_of_induced labels hinj cycle)
    have hrim (j : Fin n) : H.Adj j (cycleStep j 1) := by
      change G.Adj (labels j) (labels (cycleStep j 1))
      have comm : labels (cycleStep j 1) = cycleStep (labels j) 1 := by
        apply Fin.ext
        let a := cycleStep i 1
        change (a.val + (j.val + 1) % n) % n = ((a.val + j.val) % n + 1) % n
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [comm]
      exact rim _
    have cap := H.adjacent_degree_bound lo hi hrim no
    rw [G.degreeIn_spanning_labels labels hinj, G.degreeIn_spanning_labels labels hinj] at cap
    have first : labels ⟨0,by omega⟩ = cycleStep i 1 :=
      Fin.ext (Nat.mod_eq_of_lt (cycleStep i 1).isLt)
    have last : labels ⟨n-1,by omega⟩ = i := by
      simp [labels, cycleStep_add, show 1 + (n - 1) = n by omega, cycleStep_period]
    rw [first,last] at cap
    exact Nat.add_comm (degree i) (degree (cycleStep i 1)) ▸ cap
  have adjBounds (xs : List (Fin n)) :
      (xs.map (fun i => degree i + degree (cycleStep i 1))).sum ≤ xs.length * n := by
    induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h := localBound i
      omega
  have sums (xs : List (Fin n)) :
      (xs.map (fun i => degree i + degree (cycleStep i 1))).sum =
        (xs.map degree).sum + ((xs.map (fun i => cycleStep i 1)).map degree).sum := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons, List.sum_cons,ih]; omega
  have succInj : Function.Injective (fun i : Fin n => cycleStep i 1) := by
    intro i j eq
    have same := congrArg (fun z => cycleStep z (n - 1)) eq
    simpa only [cycleStep_add, show 1 + (n - 1) = n by omega, cycleStep_period] using same
  have sameDegreeSum := ((spanning_labels_perm _ succInj).map degree).sum_nat
  have count := adjBounds (List.finRange n)
  rw [sums, sameDegreeSum, List.length_finRange] at count
  have handshake := G.degree_sum (List.finRange n)
  rw [G.edgeCountIn_finRange] at handshake
  change ((List.finRange n).map degree).sum = _ at handshake
  omega

private theorem Graph.edgeCount_le_quarter_of_hamiltonian {G : Graph n} (lo : 10 ≤ n) (hi : n ≤ 24)
    (cycle : Fin n → Fin n) (inj : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.ContainsC9) :
    G.edgeCount ≤ n * n / 4 := by
  rw [← G.edgeCount_of_spanning_labels cycle inj]
  exact (G.induced cycle).edgeCount_le_quarter_of_rim lo hi rim (fun h => avoid (G.containsC9_of_induced cycle inj h))

private theorem quarter_delete_le (n : Nat) (hi : n ≤ 24) :
    (n - 1) * (n - 1) / 4 + (n - 1) / 2 ≤ n * n / 4 := by
  have table : ∀ x : Fin 25, (x.val - 1) * (x.val - 1) / 4 + (x.val - 1) / 2 ≤ x.val * x.val / 4 := by
    decide +kernel
  exact table ⟨n,by omega⟩

theorem Graph.edgeCount_le_quarter_of_long_circumference {n : Nat} (G : Graph n)
    (hi : n ≤ 24) (long : G.HasLongCycle) (avoid : ¬ G.ContainsC9) :
    G.edgeCount ≤ n * n / 4 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let p (m : Nat) := 9 ≤ m ∧ ∃ cycle : Fin m → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨m, ⟨hm, cycle, inj, edges⟩, high⟩ := exists_maximal_nat_of_bound p n long (by
      intro q hp
      obtain ⟨_, f, hf, _⟩ := hp
      exact VertexSubset.order_le ⟨q,f,hf⟩)
    have large : 10 ≤ m := by
      by_cases h : m = 9
      · subst m
        exact False.elim (avoid ⟨cycle,inj,edges⟩)
      · omega
    by_cases spanning : m = n
    · subst m
      exact G.edgeCount_le_quarter_of_hamiltonian large hi cycle inj edges avoid
    have longest : ¬ G.HasCycleAtLeast (m + 1) := by
      rintro ⟨k,hk,f,hf,he⟩
      have cap := high k ⟨by omega,f,hf,he⟩
      omega
    have nb : m ≤ n := VertexSubset.order_le ⟨m,cycle,inj⟩
    obtain ⟨v, fresh, low⟩ := G.exists_low_degree_outside_longest_cycle cycle
      (by omega) inj edges longest (by omega)
    let rest := outsideVertex v
    let f := inList rest
    let H := G.induced f
    have size : rest.length = n - 1 := by simp [rest]
    have injf : Function.Injective f := inList_injective _ ((List.nodup_finRange n).erase _)
    have hlong : H.HasLongCycle := by
      have h (i : Fin m) : ∃ j, f j = cycle i := exists_inList_of_mem (mem_outsideVertex.mpr (fresh i).symm)
      let label (i : Fin m) := Classical.choose (h i)
      have eq (i : Fin m) : f (label i) = cycle i := Classical.choose_spec (h i)
      refine ⟨m,hm,label,fun i j h => inj ((eq i).symm.trans ((congrArg f h).trans (eq j))),?_⟩
      intro i
      change G.Adj (f (label i)) (f (label (cycleStep i 1)))
      rw [eq,eq]
      exact edges i
    have cap := ih rest.length (by omega) H (by omega) hlong
      (fun c => avoid (G.containsC9_of_induced f injf c))
    have count : H.edgeCount = G.edgeCountIn rest := by
      rw [← H.edgeCountIn_finRange, G.edgeCountIn_induced f, map_inList_finRange]
    rw [count,size] at cap
    have loss := G.edgeCountIn_erase (List.mem_finRange v)
    change G.edgeCountIn (List.finRange n) = G.edgeCountIn rest + G.degreeIn (List.finRange n) v at loss
    rw [G.edgeCountIn_finRange] at loss
    have arithmetic := quarter_delete_le n hi
    omega

theorem Graph.small_block_extremal_bound {n : Nat} (G : Graph n) (hi : n ≤ 24)
    (avoid : ¬ G.ContainsC9) : G.edgeCount ≤ cycleFreeEdgeBound n := by
  classical
  by_cases long : G.HasLongCycle
  · have h := G.edgeCount_le_quarter_of_long_circumference hi long avoid
    have table : ∀ x : Fin 25, x.val * x.val / 4 ≤ cycleFreeEdgeBound x.val := by decide +kernel
    exact Nat.le_trans h (table ⟨n,by omega⟩)
  · exact G.cycleFreeEdgeBound_of_no_long_cycle long


#print axioms Graph.small_block_extremal_bound
#print axioms Graph.cycle_contacts_le_half
#print axioms Graph.circumference_ge_of_min_degree
#print axioms Graph.longest_cycle_exterior_independent_of_degree
#print axioms Graph.even_cycle_parity_obstruction
#print axioms Graph.longest_cycle_at_small_degree_threshold
#print axioms Graph.longest_odd_cycle_contacts_bound
#print axioms Graph.no_longest_odd_cycle_of_small_degree_threshold
#print axioms brandtHamiltonianDegreeCheck17
#print axioms Graph.containsC9_of_hamiltonian_degree_threshold
#print axioms Graph.adjacent_exterior_contacts_bound
#print axioms Graph.exists_low_degree_outside_longest_cycle
#print axioms Graph.exists_low_degree_outside_of_longest_cycle_close_to_spanning
#print axioms brandtThreshold_delete_le
#print axioms Graph.containsC9_of_dense_bipartite_deletion
#print axioms brandtNineChordSearch_of_order_checks
#print axioms brandtNineChordCases_of_search
#print axioms brandtNineHamiltonianThrough_of_chord_cases
#print axioms brandtNineThrough_of_hamiltonian

end RamseyC9
