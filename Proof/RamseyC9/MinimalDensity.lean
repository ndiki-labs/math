module
import all RamseyC9.BrandtNine

namespace RamseyC9

/-- Deleting two vertices leaves paths between all surviving pairs.
Repeated deletion labels also express deletion of one vertex. -/
def Graph.IsThreeConnected (G : Graph n) : Prop :=
  4 ≤ n ∧ ∀ u v a b, a ≠ u → a ≠ v → b ≠ u → b ≠ v →
    ∃ (length : Nat) (path : G.SimplePath length a b),
      ∀ i, path.vertex i ≠ u ∧ path.vertex i ≠ v

private theorem map_finRange_inList (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [inList]

private theorem Graph.edgeCount_induced_list (G : Graph n) (xs : List (Fin n)) :
    (G.induced (inList xs)).edgeCount = G.edgeCountIn xs := by
  rw [← (G.induced (inList xs)).edgeCountIn_finRange, G.edgeCountIn_induced,
    map_finRange_inList]

private theorem Graph.degreeIn_eq_zero {G : Graph n} (A : List (Fin n)) (v : Fin n)
    (h : ∀ x ∈ A, ¬ G.Adj v x) : G.degreeIn A v = 0 := by
  classical
  exact List.countP_eq_zero.mpr (fun x hx hx' => h x hx (of_decide_eq_true hx'))

private theorem Graph.degreeIn_le_size (G : Graph n) (A : List (Fin n)) (v : Fin n) :
    G.degreeIn A v ≤ A.length := List.countP_le_length

private theorem Graph.exists_two_vertex_split (G : Graph n) (large : 4 ≤ n)
    (failure : ¬ G.IsThreeConnected) :
    ∃ A B S : List (Fin n), (A ++ B ++ S).Perm (List.finRange n) ∧
      A ≠ [] ∧ B ≠ [] ∧ S.length ≤ 2 ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  let reaches (u v a b : Fin n) := ∃ (d : Nat) (P : G.SimplePath d a b),
    ∀ i, P.vertex i ≠ u ∧ P.vertex i ≠ v
  have stops : ∃ u v a b, a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ ¬ reaches u v a b := by
    apply Classical.byContradiction
    intro ok
    apply failure
    refine ⟨large, fun u v a b au av bu bv => ?_⟩
    apply Classical.byContradiction
    intro no
    exact ok ⟨u,v,a,b,au,av,bu,bv,no⟩
  obtain ⟨u,v,a,b,au,av,bu,bv,stop⟩ := stops
  let p (x : Fin n) := decide (reaches u v a x)
  let q (x : Fin n) := decide (x ≠ u ∧ x ≠ v)
  let all := List.finRange n
  let A := all.filter p
  let rest := all.filter (fun x => !p x)
  let B := rest.filter q
  let S := rest.filter (fun x => !q x)
  have part : (A ++ B ++ S).Perm all :=
    (List.Perm.of_eq (List.append_assoc A B S)).trans
      (((List.filter_append_perm q rest).append_left A).trans (List.filter_append_perm p all))
  have hA : a ∈ A := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true
    ⟨0,Graph.SimplePath.single G a,fun _ => ⟨au,av⟩⟩⟩
  have hB : b ∈ B :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, by simp [p,stop]⟩,
      decide_eq_true ⟨bu,bv⟩⟩
  have nd := part.nodup_iff.mpr (List.nodup_finRange n)
  have ndS := (List.nodup_append.mp nd).2.1
  have short : S.length ≤ 2 := by
    have sub : S ⊆ [u,v] := by
      intro x hx
      have h := (List.mem_filter.mp hx).2
      by_cases eu : x = u
      · simp [eu]
      by_cases ev : x = v
      · simp [ev]
      · simp [q,eu,ev] at h
    exact ndS.length_le_of_subset sub
  refine ⟨A,B,S,part,fun empty => by simp [empty] at hA,
    fun empty => by simp [empty] at hB,short,?_⟩
  intro x hx y hy xy
  obtain ⟨d,P,within⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
  have notReached : ¬ reaches u v a y := by
    have h := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
    simpa [p] using h
  have fresh : y ≠ u ∧ y ≠ v := of_decide_eq_true (List.mem_filter.mp hy).2
  apply notReached
  by_cases contained : ∃ i, P.vertex i = y
  · obtain ⟨i,hit⟩ := contained
    let start : Fin (d+1) := ⟨0,by omega⟩
    have origin : P.vertex start = a := P.first
    have shortened :
        ∃ (length : Nat) (Q : G.SimplePath length (P.vertex start) (P.vertex i)),
          ∀ j, Q.vertex j ≠ u ∧ Q.vertex j ≠ v := by
      refine ⟨i.val - start.val,P.segment start i (by change 0 ≤ i.val; omega),?_⟩
      intro j
      exact within ⟨start.val+j.val,by have := j.isLt; have := i.isLt; omega⟩
    rw [origin,hit] at shortened
    exact shortened
  · refine ⟨d+1,P.snoc y (fun i eq => contained ⟨i,eq⟩) xy,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa [Graph.SimplePath.snoc] using fresh
    | cast i => simpa [Graph.SimplePath.snoc] using within i

private theorem separator_edge_budget : ∀ (n : Fin 34) (a : Fin 18) (b : Fin 34),
    17 ≤ n.val → 8 ≤ a.val → a.val ≤ b.val → b.val < n.val →
    n.val ≤ a.val+b.val → a.val+b.val ≤ n.val+2 →
    cycleFreeEdgeBound a.val +
      (if 16 ≤ b.val then densityBound b.val else cycleFreeEdgeBound b.val) ≤
      densityBound n.val := by decide +kernel

/-- Minimality bounds the larger side of a separator, and the small-graph
extremal bound controls the smaller side. -/
theorem Graph.three_connected_of_minimal_density {G : Graph n}
    (large : 17 ≤ n) (small : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (dense : densityBound n < G.edgeCount)
    (degree : ∀ x, 7 ≤ G.degreeIn (List.finRange n) x)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective f → (G.induced f).edgeCount ≤ densityBound m) :
    G.IsThreeConnected := by
  classical
  apply Classical.byContradiction
  intro failure
  obtain ⟨A,B,S,part,an,bn,s2,noCross⟩ := G.exists_two_vertex_split (by omega) failure
  have contradict (L R : List (Fin n)) (part : (L ++ R ++ S).Perm (List.finRange n))
      (nonL : L ≠ []) (nonR : R ≠ []) (sorted : L.length ≤ R.length)
      (off : ∀ a ∈ L, ∀ b ∈ R, ¬ G.Adj a b) : False := by
    have nd := part.nodup_iff.mpr (List.nodup_finRange n)
    obtain ⟨ndLR,ndS,disj⟩ := List.nodup_append.mp nd
    obtain ⟨ndL,ndR,_⟩ := List.nodup_append.mp ndLR
    let X := L ++ S
    let Y := R ++ S
    have ndX : X.Nodup := List.nodup_append.mpr ⟨ndL,ndS,fun a ha b hb => disj _ (List.mem_append_left _ ha) _ hb⟩
    have ndY : Y.Nodup := List.nodup_append.mpr ⟨ndR,ndS,fun a ha b hb => disj _ (List.mem_append_right _ ha) _ hb⟩
    have len := part.length_eq
    simp only [List.length_append,List.length_finRange] at len
    have xlen : X.length = L.length+S.length := List.length_append
    have ylen : Y.length = R.length+S.length := List.length_append
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil L nonL
    have da := degree a
    have compare : G.degreeIn (L ++ R ++ S) a = G.degreeIn (List.finRange n) a :=
      part.countP_eq (fun x => decide (G.Adj a x))
    rw [G.degreeIn_append,G.degreeIn_append,G.degreeIn_eq_zero R a (off a ha),Nat.add_zero,
      ← G.degreeIn_append] at compare
    have limit := G.degreeIn_le_pred_length (xs := X) (List.mem_append_left _ ha)
    change G.degreeIn X a = G.degreeIn (List.finRange n) a at compare
    have xlo : 8 ≤ X.length := by omega
    have xhi : X.length < 18 := by omega
    have yhi : Y.length < n := by have := List.length_pos_of_mem ha; omega
    have yz : Y.length < 34 := by omega
    have noCycle (Z : List (Fin n)) (ndZ : Z.Nodup) : ¬(G.induced (inList Z)).ContainsC9 :=
      fun h => avoid (G.containsC9_of_induced _ (inList_injective Z ndZ) h)
    have costX : G.edgeCountIn X ≤ cycleFreeEdgeBound X.length := by
      rw [← G.edgeCount_induced_list X]
      exact (G.induced (inList X)).small_block_extremal_bound (by omega) (noCycle X ndX)
    have costY : G.edgeCountIn Y ≤
        (if 16 ≤ Y.length then densityBound Y.length else cycleFreeEdgeBound Y.length) := by
      rw [← G.edgeCount_induced_list Y]
      split
      · exact minimal Y.length (inList Y) (by assumption) yhi (inList_injective Y ndY)
      · exact (G.induced (inList Y)).small_block_extremal_bound (by omega) (noCycle Y ndY)
    have absent : (L.map (G.degreeIn R)).sum = 0 := by
      have eq : L.map (G.degreeIn R) = L.map (fun _ => (0 : Nat)) :=
        List.map_congr_left (fun x hx => G.degreeIn_eq_zero R x (off x hx))
      rw [eq]
      change (L.map (Function.const (Fin n) 0)).sum = 0
      rw [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
    have total := G.edgeCountIn_perm part
    rw [G.edgeCountIn_finRange,G.edgeCountIn_append (L ++ R) S,G.edgeCountIn_append L R,
      absent,Nat.add_zero,List.map_append,List.sum_append] at total
    have left := G.edgeCountIn_append L S
    have right := G.edgeCountIn_append R S
    change G.edgeCountIn X = _ at left
    change G.edgeCountIn Y = _ at right
    have bound := separator_edge_budget ⟨n,by omega⟩ ⟨X.length,xhi⟩ ⟨Y.length,yz⟩
    change 17 ≤ n → 8 ≤ X.length → X.length ≤ Y.length → Y.length < n →
      n ≤ X.length+Y.length → X.length+Y.length ≤ n+2 → _ at bound
    have cap := bound large xlo (by omega) yhi (by omega) (by omega)
    change cycleFreeEdgeBound X.length +
      (if 16 ≤ Y.length then densityBound Y.length else cycleFreeEdgeBound Y.length) ≤
      densityBound n at cap
    omega
  rcases Nat.le_total A.length B.length with h | h
  · exact contradict A B part an bn h noCross
  · exact contradict B A ((List.Perm.append_right S List.perm_append_comm).trans part) bn an h
      (fun b hb a ha edge => noCross a ha b hb (G.symmetric edge))

/-- A minimal violation loses at least the increment of the density bound,
plus one edge, on deleting a nonempty set with at least 16 survivors. -/
theorem Graph.density_loss_of_induced {G : Graph n}
    (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective f → (G.induced f).edgeCount ≤ densityBound m)
    (xs : List (Fin n)) (nd : xs.Nodup) (large : 16 ≤ xs.length) (proper : xs.length < n) :
    G.edgeCountIn xs + densityBound n + 1 ≤ G.edgeCount + densityBound xs.length := by
  have cap := minimal xs.length (inList xs) large proper (inList_injective xs nd)
  rw [G.edgeCount_induced_list] at cap
  omega

/-- When at least 17 vertices survive, deleting `s` vertices costs at
least `7*s+1` edges. At order 16 the cost is at least `7*s`. -/
theorem Graph.density_loss_lower_bound {G : Graph n}
    (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective f → (G.induced f).edgeCount ≤ densityBound m)
    (xs : List (Fin n)) (nd : xs.Nodup) (large : 16 ≤ xs.length) (proper : xs.length < n) :
    G.edgeCountIn xs + 7*(n-xs.length) + (if xs.length = 16 then 0 else 1) ≤ G.edgeCount := by
  have loss := G.density_loss_of_induced dense minimal xs nd large proper
  unfold densityBound at loss
  rw [ite_eq_right (by omega : n ≠ 16)] at loss
  split at loss
  · rename_i h
    rw [ite_eq_left h]
    omega
  · rename_i h
    rw [ite_eq_right h]
    omega

/-- The linear bound has increment six from order 16 to 17 and increment
seven thereafter. Minimality converts those increments into degree bounds. -/
theorem Graph.degree_of_minimal_density {G : Graph n} (large : 17 ≤ n)
    (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective f → (G.induced f).edgeCount ≤ densityBound m)
    (v : Fin n) : (if n = 17 then 7 else 8) ≤ G.degreeIn (List.finRange n) v := by
  let xs := (List.finRange n).erase v
  have size : xs.length = n-1 := by
    rw [List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
  have drop := G.density_loss_lower_bound dense minimal xs ((List.nodup_finRange n).erase v)
    (by omega) (by omega)
  have split := G.edgeCountIn_erase (List.mem_finRange v)
  rw [G.edgeCountIn_finRange] at split
  change G.edgeCount = G.edgeCountIn xs + G.degreeIn (List.finRange n) v at split
  rw [size] at drop
  by_cases base : n = 17
  · subst n
    change G.edgeCountIn xs + 7 ≤ G.edgeCount at drop
    change 7 ≤ G.degreeIn (List.finRange 17) v
    omega
  · rw [ite_eq_right (by omega : n-1 ≠ 16)] at drop
    rw [ite_eq_right base]
    omega

/-- Enumerate the sublists of a fixed length by their positions. -/
private def selections : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: xs => (selections k xs).map (List.cons a) ++ selections (k+1) xs

private def chooseCount : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | k + 1, n + 1 => chooseCount k n + chooseCount (k+1) n

private theorem length_selections (k : Nat) (xs : List α) :
    (selections k xs).length = chooseCount k xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [selections,chooseCount,ih]

private theorem selection_spec {ys xs : List α} {k : Nat} (h : ys ∈ selections k xs) :
    ys.length = k ∧ ys.Sublist xs := by
  induction xs generalizing ys k with
  | nil => cases k <;> simp_all [selections]
  | cons a xs ih =>
    cases k with
    | zero =>
      simp only [selections,List.mem_singleton] at h
      subst ys
      exact ⟨rfl,List.nil_sublist _⟩
    | succ k =>
      rcases List.mem_append.mp h with first | later
      · obtain ⟨zs,mem,rfl⟩ := List.mem_map.mp first
        obtain ⟨size,sub⟩ := ih mem
        exact ⟨by simp [size],sub.cons_cons a⟩
      · obtain ⟨size,sub⟩ := ih later
        exact ⟨size,sub.cons a⟩

private theorem selections_filter (k : Nat) (xs : List α) (p : α → Bool) :
    selections k (xs.filter p) = (selections k xs).filter (fun ys => ys.all p) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => simp [selections,List.filter_cons,List.all_nil]
    | succ k =>
      cases ha : p a <;>
        simp [selections,ha,ih,List.filter_append,List.filter_map,Function.comp_def,List.all_cons]

private theorem sum_neighbours_flip (xs : List α) (ys : List β) (p : α → β → Bool) :
    (xs.map (fun x => ys.countP (p x))).sum =
      (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction xs with
  | nil =>
    change 0 = (ys.map (Function.const β 0)).sum
    rw [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.countP_cons,List.map_cons,List.sum_cons] at ih ⊢
      omega

private theorem sum_le_of_row_bound (xs : List α) (f : α → Nat) (cap : Nat)
    (each : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    have h' := each x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem Graph.inducedK44_of_stable_cut {G : Graph n} {A B : List (Fin n)}
    (ndA : A.Nodup) (ndB : B.Nodup) (a4 : 4 ≤ A.length) (b4 : 4 ≤ B.length)
    (disj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (sA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (sB : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (cross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    G.ContainsInducedK44 := by
  let f (i : Fin 4) := inList A (i.castLE a4)
  let g (i : Fin 4) := inList B (i.castLE b4)
  let w : Fin (4+4) → Fin n := Fin.addCases f g
  have fm i : f i ∈ A := inList_mem A _
  have gm i : g i ∈ B := inList_mem B _
  have fi : Function.Injective f := fun i j h =>
    Fin.ext (congrArg (fun i : Fin A.length => i.val) (inList_injective A ndA h))
  have gi : Function.Injective g := fun i j h =>
    Fin.ext (congrArg (fun i : Fin B.length => i.val) (inList_injective B ndB h))
  refine ⟨w,?_,?_⟩
  · intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [w,Fin.addCases_left,Fin.addCases_right]
    · exact fun h => congrArg _ (fi h)
    · exact fun h => (disj _ (fm _) _ (gm _) h).elim
    · exact fun h => (disj _ (fm _) _ (gm _) h.symm).elim
    · exact fun h => congrArg _ (gi h)
  · intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [w,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
    · exact ⟨fun h => (sA _ (fm _) _ (fm _) h).elim,fun h => by
        rcases h with h | h <;> omega⟩
    · rename_i i j
      exact ⟨fun _ => Or.inl ⟨i.isLt,by omega⟩,fun _ => cross _ (fm _) _ (gm _)⟩
    · rename_i i j
      exact ⟨fun _ => Or.inr ⟨j.isLt,by omega⟩,fun _ => G.symmetric (cross _ (fm _) _ (gm _))⟩
    · exact ⟨fun h => (sB _ (gm _) _ (gm _) h).elim,fun h => by
        rcases h with h | h <;> omega⟩

/-- Count the incidences of a vertex on one side with four neighbours
on the other side. Every selected quadruple has at most three witnesses. -/
private theorem Graph.quadruple_moment {G : Graph n} (A B : List (Fin n))
    (ndA : A.Nodup) (ndB : B.Nodup) (avoid : ¬G.ContainsInducedK44)
    (disj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (sA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (sB : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b) :
    (A.map (fun x => chooseCount 4 (G.degreeIn B x))).sum ≤ 3*chooseCount 4 B.length := by
  classical
  let hit (x : Fin n) (Q : List (Fin n)) := Q.all (fun y => decide (G.Adj x y))
  have row x : (selections 4 B).countP (hit x) = chooseCount 4 (G.degreeIn B x) := by
    rw [List.countP_eq_length_filter]
    change ((selections 4 B).filter (fun Q => Q.all (fun y => decide (G.Adj x y)))).length = _
    rw [← selections_filter, length_selections]
    unfold Graph.degreeIn
    rw [List.countP_eq_length_filter]
  have each (Q) (hq : Q ∈ selections 4 B) : A.countP (fun x => hit x Q) ≤ 3 := by
    obtain ⟨q4,sub⟩ := selection_spec hq
    let W := A.filter (fun x => hit x Q)
    have eq : A.countP (fun x => hit x Q) = W.length := List.countP_eq_length_filter
    apply Classical.byContradiction
    intro many
    have subW : W ⊆ A := fun _ h => (List.mem_filter.mp h).1
    have w4 : 4 ≤ W.length := by omega
    apply avoid (G.inducedK44_of_stable_cut (A := W) (B := Q)
      (ndA.filter _) (ndB.sublist sub) w4 (by omega)
      (fun a ha b hb => disj a (subW ha) b (sub.subset hb))
      (fun a ha b hb => sA a (subW ha) b (subW hb))
      (fun a ha b hb => sB a (sub.subset ha) b (sub.subset hb)) ?_)
    intro a ha b hb
    have bits : Q.all (fun y => decide (G.Adj a y)) = true := (List.mem_filter.mp ha).2
    exact of_decide_eq_true (List.all_eq_true.mp bits b hb)
  have flip := sum_neighbours_flip A (selections 4 B) hit
  rw [List.map_congr_left (fun x _ => row x)] at flip
  rw [flip]
  have cap := sum_le_of_row_bound (selections 4 B) (fun Q => A.countP (fun x => hit x Q)) 3 each
  rw [length_selections,Nat.mul_comm] at cap
  exact cap

private theorem choose_four_support :
    ∀ q d : Fin 13, chooseCount 4 q.val + chooseCount 3 q.val * d.val ≤
      chooseCount 4 d.val + chooseCount 3 q.val * q.val := by decide +kernel

private def momentReject (a b target : Nat) : Prop :=
  let q := target/a
  q ≤ 12 ∧ a*chooseCount 4 q + chooseCount 3 q*target >
    3*chooseCount 4 b + a*(chooseCount 3 q*q)

private instance (a b target : Nat) : Decidable (momentReject a b target) := by
  unfold momentReject
  infer_instance

/-- Bounds from the two fourth-moment inequalities at orders 16 through 24. -/
def bipartiteDensityCap (n : Nat) : Nat :=
  (#[52, 57, 64, 70, 78, 84, 91, 98, 107] : Array Nat)[n-16]?.getD 0

private theorem density_moment_table : ∀ a b : Fin 13, 16 ≤ a.val+b.val →
    bipartiteDensityCap (a.val+b.val)+1 ≤ a.val*b.val →
    let target := bipartiteDensityCap (a.val+b.val)+1
    momentReject a.val b.val target ∨ momentReject b.val a.val target := by decide +kernel

private theorem Graph.no_large_bipartite_moment {G : Graph n} (A B : List (Fin n))
    (bcap : B.length ≤ 12) (target : Nat)
    (large : target ≤ (A.map (G.degreeIn B)).sum)
    (moment : (A.map (fun x => chooseCount 4 (G.degreeIn B x))).sum ≤ 3*chooseCount 4 B.length)
    (reject : momentReject A.length B.length target) : False := by
  let q := target/A.length
  let a := chooseCount 4 q
  let b := chooseCount 3 q
  have qcap : q ≤ 12 := reject.1
  have row (d : Nat) (hd : d ≤ 12) :
      a+b*d ≤ chooseCount 4 d+b*q := choose_four_support ⟨q,by omega⟩ ⟨d,by omega⟩
  have support (X : List (Fin n)) :
      X.length*a + b*(X.map (G.degreeIn B)).sum ≤
        (X.map (fun x => chooseCount 4 (G.degreeIn B x))).sum + X.length*(b*q) := by
    induction X with
    | nil => simp
    | cons x xs ih =>
      have edge := row (G.degreeIn B x) (Nat.le_trans (G.degreeIn_le_size B x) bcap)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
  have total := support A
  have more := Nat.mul_le_mul_left b large
  have impossible : A.length*a+b*target > 3*chooseCount 4 B.length+A.length*(b*q) := reject.2
  omega

/-- The two-sided fourth-moment count from answer-47 bounds every
bipartite graph in the hereditary class at orders 16 and above. -/
theorem Graph.edgeCount_le_bipartiteDensityCap {G : Graph n} (large : 16 ≤ n)
    (restricted : DensityRestrictions G) (bip : G.Bipartite) : G.edgeCount ≤ bipartiteDensityCap n := by
  classical
  obtain ⟨side,proper⟩ := bip
  let all := List.finRange n
  let A := all.filter side
  let B := all.filter (fun x => !side x)
  have part : (A ++ B).Perm all := List.filter_append_perm side all
  have total : A.length + B.length = n := by
    simpa only [all,List.length_append,List.length_finRange] using part.length_eq
  obtain ⟨ndA,ndB,disj⟩ := List.nodup_append.mp (part.nodup_iff.mpr (List.nodup_finRange n))
  have hasA (x) (mem : x ∈ A) : side x = true := (List.mem_filter.mp mem).2
  have hasB (x) (mem : x ∈ B) : side x = false := by
    have h := (List.mem_filter.mp mem).2
    simpa using h
  have sA (a) (ha : a ∈ A) (b) (hb : b ∈ A) (edge : G.Adj a b) : False :=
    proper a b edge ((hasA a ha).trans (hasA b hb).symm)
  have sB (a) (ha : a ∈ B) (b) (hb : b ∈ B) (edge : G.Adj a b) : False :=
    proper a b edge ((hasB a ha).trans (hasB b hb).symm)
  have twelve (L : List (Fin n)) (ndL : L.Nodup)
      (stable : ∀ a ∈ L, ∀ b ∈ L, ¬ G.Adj a b) : L.length ≤ 12 := by
    apply Classical.byContradiction
    intro high
    exact restricted.noIndependentSet (G.hasIndependentSet_of_list L ndL (by omega) stable)
  have la := twelve A ndA sA
  have lb := twelve B ndB sB
  have cross := G.edgeCountIn_eq_cross_sum A B sA sB
  rw [G.edgeCountIn_perm part,G.edgeCountIn_finRange] at cross
  have reverse := G.edgeCountIn_eq_cross_sum B A sB sA
  rw [G.edgeCountIn_perm (List.perm_append_comm.trans part),G.edgeCountIn_finRange] at reverse
  have upper := sum_le_of_row_bound A (G.degreeIn B) B.length (fun x _ => G.degreeIn_le_size B x)
  apply Classical.byContradiction
  intro dense
  let a : Fin 13 := ⟨A.length,by omega⟩
  let b : Fin 13 := ⟨B.length,by omega⟩
  have sz : 16 ≤ a.val+b.val := by change 16 ≤ A.length+B.length; omega
  have high : bipartiteDensityCap (a.val+b.val)+1 ≤ a.val*b.val := by
    change bipartiteDensityCap (A.length+B.length)+1 ≤ A.length*B.length
    rw [total]
    omega
  have test := density_moment_table a b sz high
  change momentReject A.length B.length (bipartiteDensityCap (A.length+B.length)+1) ∨
    momentReject B.length A.length (bipartiteDensityCap (A.length+B.length)+1) at test
  rw [total] at test
  rcases test with left | right
  · exact G.no_large_bipartite_moment A B lb (bipartiteDensityCap n+1) (by omega)
      (G.quadruple_moment A B ndA ndB restricted.noInducedBiclique disj sA sB) left
  · exact G.no_large_bipartite_moment B A la (bipartiteDensityCap n+1) (by omega)
      (G.quadruple_moment B A ndB ndA restricted.noInducedBiclique
        (fun x hx y hy => (disj y hy x hx).symm) sB sA) right

theorem Graph.density_bound_of_bipartite {G : Graph n} (large : 16 ≤ n)
    (restricted : DensityRestrictions G) (bip : G.Bipartite) : G.edgeCount ≤ densityBound n := by
  have small : n ≤ 24 := by
    apply Classical.byContradiction
    intro big
    exact G.not_bipartite_of_no_independent_thirteen (by omega) restricted.noIndependentSet bip
  have table : ∀ m : Fin 25, 16 ≤ m.val → bipartiteDensityCap m.val ≤ densityBound m.val :=
    by decide +kernel
  exact Nat.le_trans (G.edgeCount_le_bipartiteDensityCap large restricted bip) (table ⟨n,by omega⟩ large)

/-- Order sixteen is the base of the hereditary density bound. -/
theorem Graph.density_bound_at_sixteen {G : Graph 16}
    (restricted : DensityRestrictions G) : G.edgeCount ≤ densityBound 16 := by
  classical
  by_cases bip : G.Bipartite
  · exact G.density_bound_of_bipartite (by decide) restricted bip
  by_cases cycle : G.HasLongCycle
  · change G.edgeCount ≤ brandtThreshold 16
    exact Nat.le_of_not_gt (fun dense =>
      restricted.noCycle (brandtNineThrough19 16 G (by decide) bip cycle dense))
  · exact G.edgeCount_le_densityBound16_of_no_long_cycle cycle

theorem Graph.IsThreeConnected.isTwoConnected {G : Graph n} (connected : G.IsThreeConnected) :
    G.IsTwoConnected :=
  ⟨by have := connected.1; omega,fun u a b a_ne b_ne => by
    obtain ⟨d,P,inside⟩ := connected.2 u u a b a_ne a_ne b_ne b_ne
    exact ⟨d,P,fun i => (inside i).1⟩⟩

/-- A minimal violation has a long cycle, is nonbipartite and remains
connected after removing any two vertices. -/
theorem Graph.minimal_density_structure {G : Graph n}
    (large : 16 ≤ n) (small : n ≤ 33) (restricted : DensityRestrictions G)
    (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective f → (G.induced f).edgeCount ≤ densityBound m) :
    17 ≤ n ∧ ¬ G.Bipartite ∧ G.IsThreeConnected ∧ G.HasLongCycle ∧
      ∀ v, (if n = 17 then 7 else 8) ≤ G.degreeIn (List.finRange n) v := by
  have n17 : 17 ≤ n := by
    by_cases h : n = 16
    · subst n
      exact (Nat.not_lt_of_ge (G.density_bound_at_sixteen restricted) dense).elim
    · omega
  have degree := G.degree_of_minimal_density n17 dense minimal
  have atLeastSeven v : 7 ≤ G.degreeIn (List.finRange n) v := by
    have h := degree v
    split at h <;> omega
  have conn := G.three_connected_of_minimal_density n17 small restricted.noCycle dense atLeastSeven minimal
  refine ⟨n17,fun bip => Nat.not_lt_of_ge (G.density_bound_of_bipartite large restricted bip) dense,
    conn,?_,degree⟩
  apply Classical.byContradiction
  intro short
  have cap := G.kopylov_nine_of_path_lemma (kopylovPathLemmaNine n) (by omega)
    conn.isTwoConnected short
  unfold densityBound at dense
  rw [ite_eq_right (by omega : n ≠ 16)] at dense
  omega

#print axioms Graph.edgeCount_le_bipartiteDensityCap
#print axioms Graph.density_loss_lower_bound
#print axioms Graph.three_connected_of_minimal_density
#print axioms Graph.density_bound_at_sixteen
#print axioms Graph.minimal_density_structure

end RamseyC9
