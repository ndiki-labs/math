module
import all RamseyC9.UpperBound

namespace RamseyC9

/-- A simple cycle with its length specified. -/
def Graph.HasCycleLength (G : Graph n) (m : Nat) : Prop :=
  ∃ c : Fin m → Fin n, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (cycleStep i 1))

private def Graph.HasOddCycle (G : Graph n) : Prop :=
  ∃ m, 3 ≤ m ∧ m % 2 = 1 ∧ G.HasCycleLength m

private inductive Graph.Walk (G : Graph n) : Nat → Fin n → Fin n → Prop
  | nil (u) : Walk G 0 u u
  | step {d u v w} : Walk G d u v → G.Adj v w → Walk G (d + 1) u w

private theorem Graph.Walk.append {G : Graph n} {u v w : Fin n}
    (P : G.Walk d u v) (Q : G.Walk e v w) : G.Walk (d + e) u w := by
  induction Q with
  | nil => exact P
  | step _ h ih => exact .step (ih P) h

private theorem Graph.Walk.reverse {G : Graph n} {u v : Fin n}
    (P : G.Walk d u v) : G.Walk d v u := by
  induction P with
  | nil => exact .nil _
  | @step d u v w _ hadj ih =>
    simpa only [Nat.zero_add, Nat.add_comm 1] using
      (Graph.Walk.step (Graph.Walk.nil w) (G.symmetric hadj)).append ih

private theorem Graph.Walk.parity_path {G : Graph n} {u v : Fin n}
    (walk : G.Walk d u v) (noOdd : ¬ G.HasOddCycle) :
    ∃ e, e % 2 = d % 2 ∧ Nonempty (G.SimplePath e u v) := by
  induction walk with
  | nil u => exact ⟨0, rfl, ⟨Graph.SimplePath.single G u⟩⟩
  | @step d u v w _ edge ih =>
    obtain ⟨e, parity, ⟨path⟩⟩ := ih
    by_cases fresh : ∀ j, path.vertex j ≠ w
    · exact ⟨e + 1, by omega, ⟨path.snoc w fresh edge⟩⟩
    have repeated : ∃ j, path.vertex j = w := by
      apply Classical.byContradiction
      intro no
      exact fresh fun j hj => no ⟨j, hj⟩
    obtain ⟨j, hj⟩ := repeated
    have hj' : j.val ≤ e := by have := j.isLt; omega
    have endDifferent : j.val < e := by
      by_cases endEq : j = Fin.last e
      · rw [endEq, path.last] at hj
        exact False.elim (G.loopless v (hj ▸ edge))
      · have hv : j.val ≠ e := fun h => endEq (Fin.ext h)
        omega
    have even : (e - j.val + 1) % 2 = 0 := by
      by_cases even : (e - j.val + 1) % 2 = 0
      · exact even
      let tail := path.segment j (Fin.last e) hj'
      exact False.elim (noOdd ⟨e - j.val + 1, by omega, by omega, tail.vertex, tail.injective,
        G.cycle_embedding_of_closed_path tail (by rw [hj, path.last]; exact edge)⟩)
    let head := path.segment (0 : Fin (e + 1)) j (Nat.zero_le _)
    have good : Nonempty (G.SimplePath j.val u w) :=
      ⟨(by simpa only [Fin.val_zero, Nat.sub_zero] using head.reframe path.first hj)⟩
    exact ⟨j.val, by omega, good⟩

private theorem Graph.Walk.even_closed {G : Graph n} {u : Fin n}
    (walk : G.Walk d u u) (noOdd : ¬ G.HasOddCycle) : d % 2 = 0 := by
  obtain ⟨e, parity, ⟨path⟩⟩ := walk.parity_path noOdd
  have h := congrArg Fin.val (path.injective (path.first.trans path.last.symm))
  change 0 = e at h
  omega

private theorem least_walk_root {p : Fin n → Prop} (h : ∃ v, p v) :
    ∃ r, p r ∧ ∀ v, p v → r.val ≤ v.val := by
  obtain ⟨v, hv⟩ := h
  let P (m : Nat) := ∀ v : Fin n, v.val = m → p v → ∃ r, p r ∧ ∀ w, p w → r.val ≤ w.val
  have all (m : Nat) : P m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hm hv
      by_cases smaller : ∃ w : Fin n, p w ∧ w.val < m
      · obtain ⟨w, hw, lt⟩ := smaller
        exact ih w.val lt w rfl hw
      · exact ⟨v, hv, fun w hw => Nat.le_of_not_gt fun lt => smaller ⟨w, hw, hm ▸ lt⟩⟩
  exact all v.val v rfl hv

private theorem Graph.bipartite_of_no_odd_cycle (G : Graph n) (noOdd : ¬ G.HasOddCycle) :
    G.Bipartite := by
  classical
  let reaches (u v : Fin n) := ∃ d, G.Walk d u v
  have root (v : Fin n) := least_walk_root (p := fun u => reaches u v) ⟨v, 0, .nil v⟩
  let r (v : Fin n) := Classical.choose (root v)
  have minimal (v : Fin n) := Classical.choose_spec (root v)
  have sameRoot {u v : Fin n} (h : G.Adj u v) : r u = r v := by
    have move {a b s : Fin n} (adj : G.Adj a b) (p : reaches s a) : reaches s b := by
      obtain ⟨d, hd⟩ := p
      exact ⟨d + 1, .step hd adj⟩
    exact Fin.ext (Nat.le_antisymm
      ((minimal u).2 _ (move (G.symmetric h) (minimal v).1))
      ((minimal v).2 _ (move h (minimal u).1)))
  let even (v : Fin n) := ∃ d, d % 2 = 0 ∧ G.Walk d (r v) v
  refine ⟨fun v => decide (even v), ?_⟩
  intro u v adj same
  have parity (x : Fin n) {d} (w : G.Walk d (r x) x) : even x ↔ d % 2 = 0 := by
    constructor
    · rintro ⟨e, he, W⟩
      have closed := (w.append W.reverse).even_closed noOdd
      omega
    · exact fun h => ⟨d, h, w⟩
  obtain ⟨d, w⟩ := (minimal u).1
  have w' : G.Walk (d + 1) (r v) v := sameRoot adj ▸ Graph.Walk.step w adj
  have same' : even u ↔ even v := by simpa only [decide_eq_decide] using same
  have contra := (parity u w).symm.trans (same'.trans (parity v w'))
  by_cases h : d % 2 = 0
  · have := contra.mp h; omega
  · exact h (contra.mpr (by omega))

private structure Graph.ShortestOddCycle (G : Graph n) (g : Nat) where
  lengthGe : 3 ≤ g
  odd : g % 2 = 1
  cycle : Fin g → Fin n
  injective : Function.Injective cycle
  rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
  shortest : ∀ m, 3 ≤ m → m % 2 = 1 → G.HasCycleLength m → g ≤ m

private theorem Graph.shortestOddCycle_of_nonbipartite {G : Graph n} (h : ¬ G.Bipartite) :
    ∃ g, Nonempty (G.ShortestOddCycle g) := by
  have odd : G.HasOddCycle := Classical.byContradiction fun no =>
    h (G.bipartite_of_no_odd_cycle no)
  let P (g : Nat) := 3 ≤ g ∧ g % 2 = 1 ∧ G.HasCycleLength g
  have least (g : Nat) (hg : P g) : ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
    induction g using Nat.strongRecOn with
    | ind g ih =>
      by_cases smaller : ∃ k, P k ∧ k < g
      · obtain ⟨k, hk, lt⟩ := smaller
        exact ih k lt hk
      · exact ⟨g, hg, fun k hk => Nat.le_of_not_gt fun lt => smaller ⟨k, hk, lt⟩⟩
  obtain ⟨g, hg⟩ := odd
  obtain ⟨k, ⟨ge, parity, c, ci, rim⟩, min⟩ := least g hg
  exact ⟨k, ⟨⟨ge, parity, c, ci, rim, fun m ge parity cyc => min m ⟨ge, parity, cyc⟩⟩⟩⟩


private theorem forward_arcs {i j : Fin g} (lt : i.val < j.val) :
    cycleStep i (j.val - i.val) = j ∧ cycleStep j (g - (j.val - i.val)) = i := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · apply Fin.ext
    change (i.val + (j.val - i.val)) % g = j.val
    rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · apply Fin.ext
    change (j.val + (g - (j.val - i.val))) % g = i.val
    rw [show j.val + (g - (j.val - i.val)) = i.val + g by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem Graph.ShortestOddCycle.arc_gaps {G : Graph n} (C : G.ShortestOddCycle g)
    {i j : Fin g} (lt : i.val < j.val) {e : Nat} (he : e = 1 ∨ e = 2)
    (closed : ∀ (d : Nat), d % 2 ≠ e % 2 → 3 ≤ d + e →
        (d = j.val - i.val ∨ d = g - (j.val - i.val)) → G.HasCycleLength (d + e)) :
    (j.val - i.val = e ∨ j.val - i.val = g - e) := by
  have hj := j.isLt
  have parity := C.odd
  let a := j.val - i.val
  let b := g - a
  have posA : 0 < a := by omega
  have posB : 0 < b := by dsimp [a, b]; omega
  have total : a + b = g := by dsimp [a, b]; omega
  change a = e ∨ a = g - e
  by_cases p : a % 2 = e % 2
  · have length : 3 ≤ b + e := by omega
    have bound := C.shortest (b + e) length (by omega) (closed b (by omega) length (Or.inr rfl))
    omega
  · have length : 3 ≤ a + e := by omega
    have bound := C.shortest (a + e) length (by omega) (closed a p length (Or.inl rfl))
    omega

private theorem Graph.ShortestOddCycle.no_chord {G : Graph n} (C : G.ShortestOddCycle g)
    (small : 5 ≤ g) {i j : Fin g} (lt : i.val < j.val) (edge : G.Adj (C.cycle i) (C.cycle j)) :
    j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = g) := by
  have hj := j.isLt
  have hi := i.isLt
  obtain ⟨a, b⟩ := forward_arcs lt
  have gap := C.arc_gaps lt (e := 1) (Or.inl rfl) (by
    intro d _ _ which
    rcases which with rfl | rfl
    · let P := (G.path_along_cycle C.cycle C.injective C.rim i (l := j.val - i.val) (by omega)).reframe
        rfl (congrArg C.cycle a)
      exact ⟨P.vertex, P.injective, G.cycle_embedding_of_closed_path P (G.symmetric edge)⟩
    · let P := (G.path_along_cycle C.cycle C.injective C.rim j (l := g - (j.val - i.val))
        (by omega)).reframe rfl (congrArg C.cycle b)
      exact ⟨P.vertex, P.injective, G.cycle_embedding_of_closed_path P edge⟩)
  omega

private theorem Graph.ShortestOddCycle.contact_gap {G : Graph n} (C : G.ShortestOddCycle g)
    {x : Fin n} (fresh : ∀ i, x ≠ C.cycle i)
    {i j : Fin g} (lt : i.val < j.val) (ei : G.Adj x (C.cycle i)) (ej : G.Adj x (C.cycle j)) :
    j.val - i.val = 2 ∨ j.val - i.val = g - 2 := by
  have hj := j.isLt
  have hi := i.isLt
  obtain ⟨a, b⟩ := forward_arcs lt
  apply C.arc_gaps lt (e := 2) (Or.inr rfl)
  intro d _ _ which
  have closeArc (k l : Fin g) (hd : d < g) (endEq : cycleStep k d = l)
      (left : G.Adj x (C.cycle k)) (right : G.Adj x (C.cycle l)) : G.HasCycleLength (d + 2) := by
    let P₀ := G.path_along_cycle C.cycle C.injective C.rim k hd
    let P := P₀.snoc x (fun u => Ne.symm (fresh (cycleStep k u.val))) (by
      rw [endEq]; exact G.symmetric right)
    exact ⟨P.vertex, P.injective, G.cycle_embedding_of_closed_path P left⟩
  rcases which with rfl | rfl
  · exact closeArc i j (by omega) a ei ej
  · exact closeArc j i (by omega) b ej ei

private theorem length_le_two_of_no_distinct_three {xs : List α}
    (h : ∀ i ∈ xs, ∀ j ∈ xs, ∀ k ∈ xs, i ≠ j → i ≠ k → j ≠ k → False)
    (nd : xs.Nodup) : xs.length ≤ 2 := by
  by_cases big : 2 < xs.length
  · have idx0 : 0 < xs.length := by omega
    have idx1 : 1 < xs.length := by omega
    exact False.elim (h _ (List.getElem_mem idx0) _ (List.getElem_mem idx1) _ (List.getElem_mem big)
      (fun eq => by have := nd.eq_of_getElem_eq idx0 idx1 eq; omega)
      (fun eq => by have := nd.eq_of_getElem_eq idx0 big eq; omega)
      (fun eq => by have := nd.eq_of_getElem_eq idx1 big eq; omega))
  · omega

private theorem Graph.ShortestOddCycle.contacts_le_two {G : Graph n} (C : G.ShortestOddCycle g)
    (small : 5 ≤ g) {x : Fin n} (fresh : ∀ i, x ≠ C.cycle i) :
    G.neighbourCountOn C.cycle x ≤ 2 := by
  classical
  let ns := (List.finRange g).filter (G.neighbourProfile C.cycle x)
  have ordered (i j k : Fin g) (ij : i.val < j.val) (jk : j.val < k.val)
      (ei : G.Adj x (C.cycle i)) (ej : G.Adj x (C.cycle j)) (ek : G.Adj x (C.cycle k)) :
      False := by
    have hk := k.isLt
    have odd := C.odd
    have a := C.contact_gap fresh ij ei ej
    have b := C.contact_gap fresh jk ej ek
    have c := C.contact_gap fresh (Nat.lt_trans ij jk) ei ek
    omega
  have bound : ns.length ≤ 2 := by
    apply length_le_two_of_no_distinct_three _ ((List.nodup_finRange g).filter _)
    intro i hi j hj k hk ij ik jk
    have ei : G.Adj x (C.cycle i) := of_decide_eq_true (List.mem_filter.mp hi).2
    have ej : G.Adj x (C.cycle j) := of_decide_eq_true (List.mem_filter.mp hj).2
    have ek : G.Adj x (C.cycle k) := of_decide_eq_true (List.mem_filter.mp hk).2
    have ijn : i.val ≠ j.val := fun h => ij (Fin.ext h)
    have ikn : i.val ≠ k.val := fun h => ik (Fin.ext h)
    have jkn : j.val ≠ k.val := fun h => jk (Fin.ext h)
    by_cases a : i.val < j.val
    · by_cases b : j.val < k.val
      · exact ordered i j k a b ei ej ek
      · by_cases c : i.val < k.val
        · exact ordered i k j c (by omega) ei ek ej
        · exact ordered k i j (by omega) a ek ei ej
    · by_cases b : i.val < k.val
      · exact ordered j i k (by omega) b ej ei ek
      · by_cases c : j.val < k.val
        · exact ordered j k i c (by omega) ej ek ei
        · exact ordered k j i (by omega) (by omega) ek ej ei
  simpa only [ns, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter] using bound

private theorem Graph.ShortestOddCycle.rim_degree_le_two {G : Graph n} (C : G.ShortestOddCycle g)
    (small : 5 ≤ g) (j : Fin g) : G.neighbourCountOn C.cycle (C.cycle j) ≤ 2 := by
  classical
  let ns := (List.finRange g).filter (G.neighbourProfile C.cycle (C.cycle j))
  have subset : ns ⊆ [cycleStep j 1, cycleStep j (g - 1)] := by
    intro i hi
    have ei : G.Adj (C.cycle j) (C.cycle i) := of_decide_eq_true (List.mem_filter.mp hi).2
    have hne : i.val ≠ j.val := fun e => G.loopless _ (by simpa only [Fin.ext e] using ei)
    have hi' := i.isLt
    have hj' := j.isLt
    suffices i = cycleStep j 1 ∨ i = cycleStep j (g - 1) by simpa using this
    by_cases lt : j.val < i.val
    · rcases C.no_chord small lt ei with h | h
      · left
        apply Fin.ext
        change i.val = (j.val + 1) % g
        rw [← h, Nat.mod_eq_of_lt hi']
      · right
        apply Fin.ext
        change i.val = (j.val + (g - 1)) % g
        rw [h.1, Nat.zero_add, Nat.mod_eq_of_lt (by omega : g - 1 < g)]
        omega
    · have alt := C.no_chord small (show i.val < j.val by omega) (G.symmetric ei)
      rcases alt with h | h
      · right
        apply Fin.ext
        change i.val = (j.val + (g - 1)) % g
        rw [show j.val + (g - 1) = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
      · left
        apply Fin.ext
        change i.val = (j.val + 1) % g
        rw [h.1, h.2, Nat.mod_self]
  have nd : ns.Nodup := (List.nodup_finRange g).filter _
  have bound := nd.length_le_of_subset subset
  simpa only [ns, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter,
    List.length_cons, List.length_nil] using bound

theorem sum_bounded {α : Type} {xs : List α} {w : α → Nat} {cap : Nat}
    (bound : ∀ x ∈ xs, w x ≤ cap) : (xs.map w).sum ≤ cap * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := bound x (List.mem_cons_self ..)
    have b := ih fun y hy => bound y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem sum_at_least {α : Type} {xs : List α} {w : α → Nat} {cap : Nat}
    (bound : ∀ x ∈ xs, cap ≤ w x) : cap * xs.length ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := bound x (List.mem_cons_self ..)
    have b := ih fun y hy => bound y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem cut_sum_comm (G : Graph n) (A B : List (Fin n)) :
    (A.map (G.degreeIn B)).sum = (B.map (G.degreeIn A)).sum := by
  have h := G.edgeCountIn_perm (List.perm_append_comm (l₁ := A) (l₂ := B))
  rw [G.edgeCountIn_append, G.edgeCountIn_append] at h
  omega

private theorem Graph.ShortestOddCycle.outside_degree_sum_lower {G : Graph n}
    (C : G.ShortestOddCycle g) (large : 5 ≤ g) (degree : ∀ v, d + 2 ≤ G.degreeIn (List.finRange n) v)
    (out : List (Fin n)) (split : (List.finRange n).Perm (out ++ (List.finRange g).map C.cycle)) :
    d * g ≤ (out.map (G.degreeIn ((List.finRange g).map C.cycle))).sum := by
  rw [cut_sum_comm]
  have lower : ∀ v ∈ (List.finRange g).map C.cycle, d ≤ G.degreeIn out v := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    have hd := degree (C.cycle i)
    have same : G.degreeIn (List.finRange n) (C.cycle i) =
        G.degreeIn (out ++ (List.finRange g).map C.cycle) (C.cycle i) := split.countP_eq _
    rw [same, G.degreeIn_append, G.cycle_degree_eq_contacts] at hd
    have rim := C.rim_degree_le_two large i
    omega
  simpa using sum_at_least lower

private theorem Graph.ShortestOddCycle.degree_le_twice_order {G : Graph n}
    (C : G.ShortestOddCycle g) (large : 5 ≤ g) (degree : ∀ v, d + 2 ≤ G.degreeIn (List.finRange n) v) :
    (d + 2) * g ≤ 2 * n := by
  obtain ⟨out, _, fresh, _, split, size⟩ := Graph.partition_around C.cycle C.injective
  have lower := C.outside_degree_sum_lower large degree out split
  have upper := sum_bounded (xs := out) (cap := 2) (w := G.degreeIn ((List.finRange g).map C.cycle))
    (fun x hx => by
      rw [G.cycle_degree_eq_contacts]
      exact C.contacts_le_two large (fresh x hx))
  rw [Nat.add_mul]
  omega

/-- At minimum degree eight, a triangle-free, nonbipartite graph on at most
33 vertices has shortest odd cycle of length five or seven. -/
theorem Graph.odd_girth_five_or_seven {G : Graph n} (upper : n ≤ 33)
    (notBipartite : ¬ G.Bipartite) (noTriangle : ¬ G.ContainsClique 3)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v) :
    G.HasCycleLength 5 ∨ G.HasCycleLength 7 := by
  obtain ⟨g, ⟨C⟩⟩ := G.shortestOddCycle_of_nonbipartite notBipartite
  have large : 5 ≤ g := by
    have lower := C.lengthGe
    have parity := C.odd
    by_cases eq : g = 3
    · subst g
      exfalso
      apply noTriangle
      refine ⟨C.cycle, C.injective, ?_⟩
      intro i j different
      have check : ∀ i j : Fin 3, i ≠ j → cycleStep i 1 = j ∨ cycleStep j 1 = i := by decide
      rcases check i j different with h | h
      · simpa only [h] using C.rim i
      · exact G.symmetric (by simpa only [h] using C.rim j)
    · omega
  have bound := C.degree_le_twice_order (d := 6) large degree
  have parity := C.odd
  have candidates : g = 5 ∨ g = 7 := by omega
  rcases candidates with rfl | rfl
  · exact Or.inl ⟨C.cycle, C.injective, C.rim⟩
  · exact Or.inr ⟨C.cycle, C.injective, C.rim⟩

/-- An exterior path and an oriented arc between its attachment labels form
a simple cycle. -/
private theorem Graph.cycle_of_rim_and_exterior {G : Graph n} (cycle : Fin m → Fin n)
    (inj : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    {a b : Fin m} (different : a ≠ b) {l : Nat} (positive : 0 < l) (short : l < m)
    (ends : cycleStep b l = a) {x y : Fin n} (path : G.SimplePath d x y)
    (outside : ∀ i j, path.vertex i ≠ cycle j)
    (first : G.Adj x (cycle a)) (last : G.Adj y (cycle b)) : G.HasCycleLength (d + 2 + l) := by
  obtain ⟨ear, fresh⟩ :=
    G.attach_exterior_path cycle inj different path outside (G.symmetric first) last
  let arc := (G.path_along_cycle cycle inj rim b short).reframe rfl (congrArg cycle ends)
  apply G.cycle_of_two_paths ear arc (by omega) positive
  intro i j ei aj same
  by_cases zero : i.val = 0
  · have eq : i = 0 := Fin.ext zero
    rw [eq] at same
    change ear.vertex ⟨0, Nat.succ_pos (d + 2)⟩ = arc.vertex j at same
    rw [ear.first] at same
    have h := congrArg Fin.val (arc.injective (same.symm.trans arc.last.symm))
    change j.val = l at h
    omega
  · exact fresh i (by omega) ei (cycleStep b j.val) same

private def heptagonLabelCompatible (d : Nat) (a b : Fin 7) : Prop :=
  (d = 1 → a ≠ b) ∧
  ∀ l : Fin 7, l.val ≠ 0 → (cycleStep b l.val = a ∨ cycleStep a l.val = b) →
    d + 2 + l.val ≠ 5 ∧ d + 2 + l.val ≠ 9

private instance (d : Nat) (a b : Fin 7) : Decidable (heptagonLabelCompatible d a b) :=
  inferInstanceAs (Decidable ((_ → _) ∧ ∀ _ : Fin 7, _ → _ → _ ∧ _))

private theorem heptagon_no_common_label :
    ∀ d : Fin 3, d.val ≠ 0 → ∀ a b c : Fin 7,
      (b.val = a.val + 2 ∨ a.val = b.val + 2 ∨ b.val = a.val + 5 ∨ a.val = b.val + 5) →
      heptagonLabelCompatible d.val a c → heptagonLabelCompatible d.val b c → False := by decide

private theorem Graph.ShortestOddCycle.compatible_heptagon_labels {G : Graph n}
    (C : G.ShortestOddCycle 7) (avoid : ¬ G.ContainsC9) {x y : Fin n}
    (path : G.SimplePath d x y) (fresh : ∀ i j, path.vertex i ≠ C.cycle j)
    {a b : Fin 7} (first : G.Adj x (C.cycle a)) (last : G.Adj y (C.cycle b)) :
    heptagonLabelCompatible d a b := by
  constructor
  · intro one same
    subst b
    subst d
    let P := path.snoc (C.cycle a) (fun i => fresh i a) last
    have short : G.HasCycleLength 3 :=
      ⟨P.vertex, P.injective, G.cycle_embedding_of_closed_path P (G.symmetric first)⟩
    have h := C.shortest 3 (by decide) (by decide) short
    omega
  · intro l positive ends
    have neq : a ≠ b := by
      intro eq
      have fixed : ∀ b l : Fin 7, l.val ≠ 0 → cycleStep b l.val ≠ b := by decide
      exact fixed b l positive (ends.elim (·.trans eq) (fun h => eq ▸ h))
    have cycle : G.HasCycleLength (d + 2 + l.val) := by
      rcases ends with h | h
      · exact G.cycle_of_rim_and_exterior C.cycle C.injective C.rim neq (by omega)
          l.isLt h path fresh first last
      · exact G.cycle_of_rim_and_exterior C.cycle C.injective C.rim neq.symm (by omega)
          l.isLt h path.reverse (fun i => fresh i.rev) last first
    constructor
    · intro eq
      rw [eq] at cycle
      have h := C.shortest 5 (by decide) (by decide) cycle
      omega
    · intro eq
      rw [eq] at cycle
      exact avoid cycle

private theorem Graph.two_neighboursOn_of_two_le {G : Graph n} (cycle : Fin g → Fin n)
    (x : Fin n) (double : 2 ≤ G.neighbourCountOn cycle x) :
    ∃ a b : Fin g, a ≠ b ∧ G.Adj x (cycle a) ∧ G.Adj x (cycle b) := by
  classical
  let ns := (List.finRange g).filter (G.neighbourProfile cycle x)
  have size : 2 ≤ ns.length := by
    simpa only [ns, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter] using double
  have first : 0 < ns.length := by omega
  have second : 1 < ns.length := by omega
  have nd : ns.Nodup := (List.nodup_finRange g).filter _
  exact ⟨ns[0]'first, ns[1]'second, (fun h => by have := nd.eq_of_getElem_eq first second h; omega),
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem first)).2,
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem second)).2⟩

private theorem Graph.ShortestOddCycle.two_heptagon_contacts_block_path {G : Graph n}
    (C : G.ShortestOddCycle 7) (avoid : ¬ G.ContainsC9) {x y : Fin n}
    {d : Nat} (short : d = 1 ∨ d = 2) (path : G.SimplePath d x y)
    (fresh : ∀ i j, path.vertex i ≠ C.cycle j)
    (double : 2 ≤ G.neighbourCountOn C.cycle x) (c : Fin 7) (last : G.Adj y (C.cycle c)) : False := by
  obtain ⟨a, b, distinct, ha, hb⟩ := G.two_neighboursOn_of_two_le C.cycle x double
  have xFresh (i : Fin 7) : x ≠ C.cycle i := by rw [← path.first]; exact fresh _ i
  have valDifferent : a.val ≠ b.val := fun eq => distinct (Fin.ext eq)
  have gaps : b.val = a.val + 2 ∨ a.val = b.val + 2 ∨
      b.val = a.val + 5 ∨ a.val = b.val + 5 := by
    by_cases lt : a.val < b.val
    · have h := C.contact_gap xFresh lt ha hb
      omega
    · have h := C.contact_gap xFresh (show b.val < a.val by omega) hb ha
      omega
  have hd : d < 3 := by omega
  have positive : d ≠ 0 := by omega
  exact heptagon_no_common_label ⟨d, hd⟩ positive a b c gaps
    (C.compatible_heptagon_labels avoid path fresh ha last)
    (C.compatible_heptagon_labels avoid path fresh hb last)

theorem degree_eq_filter {G : Graph n} {out : List (Fin n)} {v : Fin n}
    (p : Fin n → Bool) (each : ∀ w ∈ out, G.Adj v w → p w = true) :
    G.degreeIn out v = G.degreeIn (out.filter p) v := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_filter]
  apply List.countP_congr
  intro w hw
  by_cases edge : G.Adj v w
  · simp [edge, each w hw edge]
  · simp [edge]

theorem degree_le_one_of_unique {G : Graph n} {out : List (Fin n)} {v : Fin n}
    (nd : out.Nodup) (unique : ∀ u ∈ out, ∀ w ∈ out, G.Adj v u → G.Adj v w → u = w) :
    G.degreeIn out v ≤ 1 := by
  classical
  let N := out.filter (fun x => decide (G.Adj v x))
  change out.countP (fun x => decide (G.Adj v x)) ≤ 1
  rw [List.countP_eq_length_filter]
  by_cases empty : N = []
  · change N.length ≤ 1
    simp [empty]
  · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil N empty
    have hu' := List.mem_filter.mp hu
    have hn : N.Nodup := nd.filter _
    have sub : N ⊆ [u] := by
      intro w hw
      have hw' := List.mem_filter.mp hw
      simpa only [List.mem_singleton] using
        unique w hw'.1 u hu'.1 (of_decide_eq_true hw'.2) (of_decide_eq_true hu'.2)
    exact hn.length_le_of_subset sub

private theorem sum_small_classes {α : Type} (out : List α) (w : α → Nat)
    (cap : ∀ x ∈ out, w x ≤ 2) :
    (out.map w).sum + (out.filter fun x => decide (w x = 0)).length =
      out.length + (out.filter fun x => decide (w x = 2)).length := by
  induction out with
  | nil => rfl
  | cons x xs ih =>
    have bound := cap x (List.mem_cons_self ..)
    have h := ih fun u hu => cap u (List.mem_cons_of_mem _ hu)
    by_cases a : w x = 0 <;> by_cases b : w x = 2 <;>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons,
        a, b, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, reduceCtorEq] <;> omega

private theorem Graph.ShortestOddCycle.no_heptagon {G : Graph n}
    (C : G.ShortestOddCycle 7) (upper : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (degree : ∀ v, 6 ≤ G.degreeIn (List.finRange n) v) : False := by
  classical
  obtain ⟨out, nd, fresh, _, split, size⟩ := Graph.partition_around C.cycle C.injective
  let rim := (List.finRange 7).map C.cycle
  let w := G.degreeIn rim
  let positives := out.filter (fun x => decide (w x = 2))
  let zeroes := out.filter (fun x => decide (w x = 0))
  have double {x : Fin n} (hx : x ∈ positives) : 2 ≤ G.neighbourCountOn C.cycle x := by
    rw [← G.cycle_degree_eq_contacts]
    exact Nat.le_of_eq (of_decide_eq_true (List.mem_filter.mp hx).2).symm
  have outerD {x : Fin n} (hx : x ∈ positives) : x ∈ out := (List.mem_filter.mp hx).1
  have outerZ {x : Fin n} (hx : x ∈ zeroes) : x ∈ out := (List.mem_filter.mp hx).1
  have cap (x : Fin n) (hx : x ∈ out) : w x ≤ 2 := by
    change G.degreeIn rim x ≤ 2
    rw [G.cycle_degree_eq_contacts]
    exact C.contacts_le_two (by decide) (fresh x hx)
  have onlyZ (x : Fin n) (hx : x ∈ positives) (y : Fin n) (hy : y ∈ out)
      (edge : G.Adj x y) : w y = 0 := by
    classical
    by_cases eq : w y = 0
    · exact eq
    have neighbour : ∃ c, G.Adj y (C.cycle c) := by
      apply Classical.byContradiction
      intro no
      apply eq
      change G.degreeIn rim y = 0
      exact List.countP_eq_zero.mpr (by
        intro v hv he
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact no ⟨c, of_decide_eq_true he⟩)
    obtain ⟨c, hc⟩ := neighbour
    apply False.elim
    apply C.two_heptagon_contacts_block_path avoid (Or.inl rfl) (Graph.SimplePath.one edge)
      _ (double hx) c hc
    intro i j
    change (if i.val = 0 then x else y) ≠ C.cycle j
    split
    · exact fresh x (outerD hx) j
    · exact fresh y hy j
  have lowerD (x : Fin n) (hx : x ∈ positives) : 4 ≤ G.degreeIn zeroes x := by
    have total := degree x
    have same : G.degreeIn (List.finRange n) x = G.degreeIn (out ++ rim) x := split.countP_eq _
    have eq := degree_eq_filter (G := G) (v := x) (fun y => decide (w y = 0))
      (fun y hy edge => decide_eq_true (onlyZ x hx y hy edge))
    rw [same, G.degreeIn_append, eq] at total
    change 6 ≤ G.degreeIn zeroes x + w x at total
    have := cap x (outerD hx)
    omega
  have upperZ (z : Fin n) (hz : z ∈ zeroes) : G.degreeIn positives z ≤ 1 := by
    apply degree_le_one_of_unique (nd.filter _)
    intro x hx y hy zx zy
    by_cases xy : x = y
    · exact xy
    have yz : y ≠ z := fun e => G.loopless z (e ▸ zy)
    let P := Graph.SimplePath.one (G.symmetric zx)
    have freshY (i : Fin 2) : P.vertex i ≠ y := by
      change (if i.val = 0 then x else z) ≠ y
      split
      · exact xy
      · exact yz.symm
    let Q := P.snoc y freshY zy
    have all (i : Fin 3) (j : Fin 7) : Q.vertex i ≠ C.cycle j := by
      induction i using Fin.lastCases with
      | last => exact fresh y (outerD hy) j
      | cast i =>
        change Fin.lastCases y P.vertex i.castSucc ≠ C.cycle j
        rw [Fin.lastCases_castSucc]
        change (if i.val = 0 then x else z) ≠ C.cycle j
        split
        · exact fresh x (outerD hx) j
        · exact fresh z (outerZ hz) j
    obtain ⟨c, _, _, hc, _⟩ := G.two_neighboursOn_of_two_le C.cycle y (double hy)
    exact False.elim (C.two_heptagon_contacts_block_path avoid (Or.inr rfl) Q all (double hx) c hc)
  have cutD := sum_at_least lowerD
  have cutZ := sum_bounded upperZ
  rw [cut_sum_comm G positives zeroes] at cutD
  have count := sum_small_classes out w cap
  have lower := C.outside_degree_sum_lower (d := 4) (by decide) degree out split
  change 4 * 7 ≤ (out.map w).sum at lower
  change (out.map w).sum + zeroes.length = out.length + positives.length at count
  omega


private theorem Graph.inducedK44_of_complete_lists {G : Graph n} {A B : List (Fin n)}
    (ndA : A.Nodup) (ndB : B.Nodup) (lenA : 4 ≤ A.length) (lenB : 4 ≤ B.length)
    (disj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (stableA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (stableB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (cross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : G.ContainsInducedK44 := by
  let a (i : Fin 4) := inList A (i.castLE lenA)
  let b (i : Fin 4) := inList B (i.castLE lenB)
  have ha (i : Fin 4) : a i ∈ A := inList_mem _ _
  have hb (i : Fin 4) : b i ∈ B := inList_mem _ _
  let f (i : Fin (4 + 4)) : Fin n := Fin.addCases (m := 4) (n := 4) a b i
  refine ⟨f, ?_, ?_⟩
  · intro i j eq
    change Fin (4 + 4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f, Fin.addCases_left, Fin.addCases_right] at eq
    · have iEq := inList_injective A ndA eq
      exact congrArg _ (Fin.ext (congrArg (fun i : Fin A.length => i.val) iEq))
    · exact (disj _ (ha _) _ (hb _) eq).elim
    · exact (disj _ (ha _) _ (hb _) eq.symm).elim
    · have iEq := inList_injective B ndB eq
      exact congrArg _ (Fin.ext (congrArg (fun i : Fin B.length => i.val) iEq))
  · intro i j
    change Fin (4 + 4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
    · rename_i i j
      have hi := i.isLt
      have hj := j.isLt
      exact ⟨fun edge => (stableA _ (ha _) _ (ha _) edge).elim, fun c => by omega⟩
    · rename_i i j
      exact ⟨fun _ => Or.inl ⟨i.isLt, by omega⟩, fun _ => cross _ (ha _) _ (hb _)⟩
    · rename_i i j
      exact ⟨fun _ => Or.inr ⟨j.isLt, by omega⟩, fun _ => G.symmetric (cross _ (ha _) _ (hb _))⟩
    · exact ⟨fun edge => (stableB _ (hb _) _ (hb _) edge).elim, fun c => by omega⟩

theorem Graph.path_four_of_alternating_edges {G : Graph n} {x y z u v : Fin n}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (uv : u ≠ v)
    (xv : x ≠ v) (yu : y ≠ u)
    (xu : G.Adj x u) (zu : G.Adj z u) (zv : G.Adj z v) (yv : G.Adj y v) :
    ∃ P : G.SimplePath 4 x y, ∀ i, P.vertex i ∈ [x, u, z, v, y] := by
  have neq {a b : Fin n} (e : G.Adj a b) : a ≠ b := fun eq => G.loopless a (eq ▸ e)
  let nodes := [x, u, z, v, y]
  have nd : nodes.Nodup := by
    simp [nodes, List.nodup_cons, xy, xz, yz.symm, uv, neq xu, (neq yv).symm,
      (neq zu).symm, neq zv, xv, yu.symm]
  let label (i : Fin 5) := inList nodes (i.cast (by rfl))
  refine ⟨⟨label, fun i j eq => ?_, rfl, rfl, ?_⟩, fun i => inList_mem nodes (i.cast (by rfl))⟩
  · exact Fin.ext (congrArg Fin.val (inList_injective nodes nd eq))
  · intro i
    have table : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases table i with rfl | rfl | rfl | rfl
    · exact xu
    · exact G.symmetric zu
    · exact zv
    · exact G.symmetric yv

private theorem length_union_le {α : Type} {A B X : List α}
    (ndA : A.Nodup) (ndB : B.Nodup) (ne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (subA : A ⊆ X) (subB : B ⊆ X) : A.length + B.length ≤ X.length := by
  have nd := List.nodup_append.mpr ⟨ndA, ndB, ne⟩
  simpa only [List.length_append] using
    nd.length_le_of_subset (show A ++ B ⊆ X from fun x h =>
      (List.mem_append.mp h).elim (fun hx => subA hx) (fun hx => subB hx))

private theorem mem_of_subset_of_length {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (bound : ys.length ≤ xs.length)
    (z : α) (hz : z ∈ ys) : z ∈ xs := by
  by_cases exists' : z ∈ xs
  · exact exists'
  · have longer := (List.nodup_cons.mpr ⟨exists', nd⟩).length_le_of_subset
      (show z :: xs ⊆ ys from fun x h => (List.mem_cons.mp h).elim (· ▸ hz) (fun hx => sub hx))
    simp only [List.length_cons] at longer
    omega

private theorem Graph.bipartite_same_side_four_from_lists {G : Graph n} {A B : List (Fin n)}
    (ndA : A.Nodup) (ndB : B.Nodup) (capA : A.length ≤ 12) (capB : B.length ≤ 12)
    (disjoint : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (stableA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (stableB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (degA : ∀ x ∈ A, 6 ≤ G.degreeIn B x) (degB : ∀ x ∈ B, 6 ≤ G.degreeIn A x)
    (avoid : ¬ G.ContainsInducedK44) {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) (different : x ≠ y) :
    ∃ P : G.SimplePath 4 x y, ∀ i, P.vertex i ∈ A ∨ P.vertex i ∈ B := by
  classical
  apply Classical.byContradiction
  intro noPath
  let N (S : List (Fin n)) (u : Fin n) := S.filter (fun v => decide (G.Adj u v))
  have Nmem (S : List (Fin n)) (u v : Fin n) : v ∈ N S u ↔ v ∈ S ∧ G.Adj u v := by simp [N]
  have Nlength (S : List (Fin n)) (u : Fin n) : (N S u).length = G.degreeIn S u := by
    simp [N, Graph.degreeIn, List.countP_eq_length_filter]
  let U := N B x
  let V := N B y
  have uBig : 6 ≤ U.length := (Nlength ..).symm ▸ degA x hx
  have vBig : 6 ≤ V.length := (Nlength ..).symm ▸ degA y hy
  have subU : U ⊆ B := fun u hu => ((Nmem ..).mp hu).1
  have subV : V ⊆ B := fun v hv => ((Nmem ..).mp hv).1
  have ndU : U.Nodup := ndB.filter _
  have ndV : V.Nodup := ndB.filter _
  have cannot (z : Fin n) (hz : z ∈ A) (zx : z ≠ x) (zy : z ≠ y)
      (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ V) (zu : G.Adj z u) (zv : G.Adj z v) :
      u = v := by
    by_cases eq : u = v
    · exact eq
    · obtain ⟨P, all⟩ := G.path_four_of_alternating_edges different zx.symm zy.symm eq
        (disjoint x hx v (subV hv)) (disjoint y hy u (subU hu))
        ((Nmem ..).mp hu).2 zu zv ((Nmem ..).mp hv).2
      apply (noPath ⟨P, ?_⟩).elim
      intro i
      have h := all i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h
      · exact h.symm ▸ Or.inl hx
      · exact h.symm ▸ Or.inr (subU hu)
      · exact h.symm ▸ Or.inl hz
      · exact h.symm ▸ Or.inr (subV hv)
      · exact h.symm ▸ Or.inl hy
  by_cases common : ∃ c ∈ U, c ∈ V
  · obtain ⟨c, hcU, hcV⟩ := common
    let A₀ := A.filter (fun u => decide (u ≠ x ∧ u ≠ y))
    have A₀mem (z : Fin n) : z ∈ A₀ ↔ z ∈ A ∧ z ≠ x ∧ z ≠ y := by simp [A₀]
    have ndA₀ : A₀.Nodup := ndA.filter _
    have cap₀ : A₀.length ≤ 10 := by
      have big := length_union_le (show [x,y].Nodup by simp [different]) ndA₀
        (show ∀ u ∈ [x,y], ∀ v ∈ A₀, u ≠ v from by
          intro u hu v hv eq
          have h := (A₀mem v).mp hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          exact hu.elim (fun e => h.2.1 (eq.symm.trans e)) (fun e => h.2.2 (eq.symm.trans e)))
        (show [x,y] ⊆ A from by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu;
                                exact hu.elim (· ▸ hx) (· ▸ hy))
        (show A₀ ⊆ A from fun z hz => ((A₀mem z).mp hz).1)
      simp only [List.length_cons, List.length_nil] at big
      omega
    let I := U.filter (fun u => decide (u ∈ V))
    let W := B.filter (fun u => decide (u ∉ U ∧ u ∉ V))
    have Imem (u : Fin n) : u ∈ I ↔ u ∈ U ∧ u ∈ V := by simp [I]
    have Wmem (u : Fin n) : u ∈ W ↔ u ∈ B ∧ u ∉ U ∧ u ∉ V := by simp [W]
    have subI : I ⊆ B := fun u hu => subU ((Imem u).mp hu).1
    have low (u : Fin n) (hu : u ∈ I) : 4 ≤ G.degreeIn A₀ u := by
      have size : (N A u).length ≤ 2 + (N A₀ u).length := by
        have nd : (N A u).Nodup := ndA.filter _
        have ll := nd.length_le_of_subset (show N A u ⊆ [x,y] ++ N A₀ u from by
          intro z hz
          have both := (Nmem A u z).mp hz
          by_cases zx : z = x
          · exact List.mem_append_left _ (by simp [zx])
          · by_cases zy : z = y
            · exact List.mem_append_left _ (by simp [zy])
            · exact List.mem_append_right _ ((Nmem ..).mpr ⟨(A₀mem z).mpr ⟨both.1,zx,zy⟩,both.2⟩))
        simp only [List.length_append, List.length_cons, List.length_nil] at ll
        omega
      rw [Nlength, Nlength] at size
      have := degB u (subI hu)
      omega
    have unique (z : Fin n) (hz : z ∈ A₀) : G.degreeIn I z ≤ 1 := by
      have h := (A₀mem z).mp hz
      exact degree_le_one_of_unique (ndU.filter _) (fun u hu v hv zu zv =>
        cannot z h.1 h.2.1 h.2.2 u ((Imem u).mp hu).1 v ((Imem v).mp hv).2 zu zv)
    have hcI := (Imem c).mpr ⟨hcU,hcV⟩
    have someN : (N A₀ c) ≠ [] := by
      have size := low c hcI
      rw [← Nlength] at size
      intro e
      simp [e] at size
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ someN
    have hz' := (Nmem ..).mp hz
    have zSide := (A₀mem z).mp hz'.1
    have zRestriction : N B z ⊆ c :: W := by
      intro t ht
      have tBoth := (Nmem B z t).mp ht
      by_cases tU : t ∈ U
      · have eq := cannot z zSide.1 zSide.2.1 zSide.2.2 t tU c hcV tBoth.2 (G.symmetric hz'.2)
        exact List.mem_cons.mpr (Or.inl eq)
      · by_cases tV : t ∈ V
        · have eq := cannot z zSide.1 zSide.2.1 zSide.2.2 c hcU t tV (G.symmetric hz'.2) tBoth.2
          exact List.mem_cons.mpr (Or.inl eq.symm)
        · exact List.mem_cons_of_mem _ ((Wmem t).mpr ⟨tBoth.1,tU,tV⟩)
    have wBig : 5 ≤ W.length := by
      have bound := (show (N B z).Nodup from ndB.filter _).length_le_of_subset zRestriction
      rw [Nlength, List.length_cons] at bound
      have := degA z zSide.1
      omega
    let V₀ := V.filter (fun v => decide (v ∉ U))
    have V₀mem (v : Fin n) : v ∈ V₀ ↔ v ∈ V ∧ v ∉ U := by simp [V₀]
    have partitionV : I.length + V₀.length = V.length := by
      have eq := (List.filter_append_perm (fun v => decide (v ∈ U)) V).length_eq
      have perm : (V.filter (fun v => decide (v ∈ U))).Perm I := by
        apply (List.perm_ext_iff_of_nodup (ndV.filter _) (ndU.filter _)).mpr
        intro v
        simp only [List.mem_filter, decide_eq_true_eq]
        exact and_comm
      rw [List.length_append, perm.length_eq] at eq
      simpa only [V₀, decide_not] using eq
    have joined : (U ++ V₀).Nodup := List.nodup_append.mpr
      ⟨ndU,ndV.filter _,fun u hu v hv eq => ((V₀mem v).mp hv).2 (eq ▸ hu)⟩
    have sum := length_union_le joined (ndB.filter _)
      (show ∀ u ∈ U ++ V₀, ∀ v ∈ W, u ≠ v from by
        intro u hu v hv eq
        have nv := (Wmem v).mp hv
        rcases List.mem_append.mp (eq ▸ hu) with l | r
        · exact nv.2.1 l
        · exact nv.2.2 ((V₀mem v).mp r).1)
      (show U ++ V₀ ⊆ B from fun v hv => (List.mem_append.mp hv).elim
        (fun h => subU h) (fun h => subV ((V₀mem v).mp h).1))
      (show W ⊆ B from fun v hv => ((Wmem v).mp hv).1)
    rw [List.length_append] at sum
    change U.length + V₀.length + W.length ≤ B.length at sum
    have lo := sum_at_least low
    have hi := sum_bounded (xs := A₀) (cap := 1) (fun z hz => unique z hz)
    rw [cut_sum_comm] at lo
    omega
  · have separate : ∀ u ∈ U, ∀ v ∈ V, u ≠ v := fun u hu v hv e => common ⟨u,hu,e ▸ hv⟩
    let Aᵤ := A.filter (fun z => decide (∃ u ∈ U, G.Adj z u))
    let Aᵥ := A.filter (fun z => decide (∃ v ∈ V, G.Adj z v))
    have AuMem (z : Fin n) : z ∈ Aᵤ ↔ z ∈ A ∧ ∃ u ∈ U, G.Adj z u := by simp [Aᵤ]
    have AvMem (z : Fin n) : z ∈ Aᵥ ↔ z ∈ A ∧ ∃ v ∈ V, G.Adj z v := by simp [Aᵥ]
    have AuV : ∀ u ∈ Aᵤ, ∀ v ∈ Aᵥ, u ≠ v := by
      intro z hz w hw eq
      subst w
      obtain ⟨zA,u,hu,zu⟩ := (AuMem z).mp hz
      obtain ⟨_,v,hv,zv⟩ := (AvMem z).mp hw
      have zx : z ≠ x := fun e => common ⟨v,(Nmem ..).mpr ⟨subV hv,e ▸ zv⟩,hv⟩
      have zy : z ≠ y := fun e => common ⟨u,hu,(Nmem ..).mpr ⟨subU hu,e ▸ zu⟩⟩
      exact separate u hu v hv (cannot z zA zx zy u hu v hv zu zv)
    have anyAu (u : Fin n) (hu : u ∈ U) : N A u ⊆ Aᵤ := by
      intro z hz
      have h := (Nmem A u z).mp hz
      exact (AuMem z).mpr ⟨h.1,u,hu,G.symmetric h.2⟩
    have anyAv (v : Fin n) (hv : v ∈ V) : N A v ⊆ Aᵥ := by
      intro z hz
      have h := (Nmem A v z).mp hz
      exact (AvMem z).mpr ⟨h.1,v,hv,G.symmetric h.2⟩
    have bigAu (u : Fin n) (hu : u ∈ U) : 6 ≤ Aᵤ.length := by
      have a := (show (N A u).Nodup from ndA.filter _).length_le_of_subset (anyAu u hu)
      rw [Nlength] at a
      exact Nat.le_trans (degB u (subU hu)) a
    have bigAv (v : Fin n) (hv : v ∈ V) : 6 ≤ Aᵥ.length := by
      have a := (show (N A v).Nodup from ndA.filter _).length_le_of_subset (anyAv v hv)
      rw [Nlength] at a
      exact Nat.le_trans (degB v (subV hv)) a
    have nonEmptyU : U ≠ [] := by intro h; simp [h] at uBig
    have nonEmptyV : V ≠ [] := by intro h; simp [h] at vBig
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ nonEmptyU
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonEmptyV
    have lu := bigAu u hu
    have lv := bigAv v hv
    have size := length_union_le (ndA.filter _) (ndA.filter _) AuV
      (show Aᵤ ⊆ A from fun z hz => ((AuMem z).mp hz).1)
      (show Aᵥ ⊆ A from fun z hz => ((AvMem z).mp hz).1)
    change Aᵤ.length + Aᵥ.length ≤ A.length at size
    have Aucap : Aᵤ.length ≤ 6 := by omega
    have Aubig : 4 ≤ Aᵤ.length := by omega
    apply avoid
    apply G.inducedK44_of_complete_lists (ndA.filter _) ndU Aubig (by omega)
    · exact fun z hz t ht => disjoint z ((AuMem z).mp hz).1 t (subU ht)
    · exact fun z hz t ht => stableA z ((AuMem z).mp hz).1 t ((AuMem t).mp ht).1
    · exact fun z hz t ht => stableB z (subU hz) t (subU ht)
    · intro z hz t ht
      have len : Aᵤ.length ≤ (N A t).length := by rw [Nlength]; exact Nat.le_trans Aucap (degB t (subU ht))
      have take := mem_of_subset_of_length (show (N A t).Nodup from ndA.filter _) (anyAu t ht) len z hz
      exact G.symmetric ((Nmem ..).mp take).2

private theorem Graph.clique_three_of_cycle {G : Graph n} (h : G.HasCycleLength 3) :
    G.ContainsClique 3 := by
  obtain ⟨c, inj, rim⟩ := h
  refine ⟨c, inj, ?_⟩
  intro i j different
  have check : ∀ i j : Fin 3, i ≠ j → cycleStep i 1 = j ∨ cycleStep j 1 = i := by decide
  rcases check i j different with h | h
  · simpa only [h] using rim i
  · exact G.symmetric (by simpa only [h] using rim j)

private theorem Graph.ShortestOddCycle.length_ge_of_triangle_free {G : Graph n}
    (C : G.ShortestOddCycle g) (noTriangle : ¬ G.ContainsClique 3) : 5 ≤ g := by
  have lower := C.lengthGe
  have odd := C.odd
  by_cases eq : g = 3
  · subst g
    exact (noTriangle (G.clique_three_of_cycle ⟨C.cycle,C.injective,C.rim⟩)).elim
  · omega

private def pentagonPair (a b : Fin 5) : Prop :=
  b.val = a.val + 2 ∨ a.val = b.val + 2 ∨ b.val = a.val + 3 ∨ a.val = b.val + 3

private instance (a b : Fin 5) : Decidable (pentagonPair a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem Graph.ShortestOddCycle.double_pentagon_labels {G : Graph n}
    (C : G.ShortestOddCycle 5) {x : Fin n} (fresh : ∀ i, x ≠ C.cycle i)
    (double : 2 ≤ G.neighbourCountOn C.cycle x) :
    ∃ a b, pentagonPair a b ∧ G.Adj x (C.cycle a) ∧ G.Adj x (C.cycle b) := by
  obtain ⟨a,b,distinct,ha,hb⟩ := G.two_neighboursOn_of_two_le C.cycle x double
  refine ⟨a,b,?_,ha,hb⟩
  have valDifferent : a.val ≠ b.val := fun eq => distinct (Fin.ext eq)
  unfold pentagonPair
  by_cases before : a.val < b.val
  · have := C.contact_gap fresh before ha hb
    omega
  · have := C.contact_gap fresh (show b.val < a.val by omega) hb ha
    omega

private theorem pentagon_doubles_have_three_arc :
    ∀ a b c d : Fin 5, pentagonPair a b → pentagonPair c d →
      ∃ i j : Fin 5, (i = a ∨ i = b) ∧ (j = c ∨ j = d) ∧
        (cycleStep j 3 = i ∨ cycleStep i 3 = j) := by decide

private theorem Graph.ShortestOddCycle.no_four_path_between_pentagon_doubles {G : Graph n}
    (C : G.ShortestOddCycle 5) (avoid : ¬ G.ContainsC9) {x y : Fin n}
    (path : G.SimplePath 4 x y) (fresh : ∀ i j, path.vertex i ≠ C.cycle j)
    (dx : 2 ≤ G.neighbourCountOn C.cycle x) (dy : 2 ≤ G.neighbourCountOn C.cycle y) :
    False := by
  obtain ⟨a,b,ab,ha,hb⟩ := C.double_pentagon_labels
    (fun i => by rw [← path.first]; exact fresh _ i) dx
  obtain ⟨c,d,cd,hc,hd⟩ := C.double_pentagon_labels
    (fun i => by rw [← path.last]; exact fresh _ i) dy
  obtain ⟨i,j,ij,jj,arc⟩ := pentagon_doubles_have_three_arc a b c d ab cd
  have check : ∀ j : Fin 5, cycleStep j 3 ≠ j := by decide
  have neq : i ≠ j := fun h => arc.elim (fun r => check j (r.trans h)) (fun r => check i (r.trans h.symm))
  have ei : G.Adj x (C.cycle i) := ij.elim (· ▸ ha) (· ▸ hb)
  have ej : G.Adj y (C.cycle j) := jj.elim (· ▸ hc) (· ▸ hd)
  rcases arc with e | e
  · exact avoid (G.cycle_of_rim_and_exterior C.cycle C.injective C.rim neq
      (by decide : 0 < 3) (by decide : 3 < 5) e path fresh ei ej)
  · exact avoid (G.cycle_of_rim_and_exterior C.cycle C.injective C.rim neq.symm
      (by decide : 0 < 3) (by decide : 3 < 5) e path.reverse (fun i => fresh i.rev) ej ei)

private theorem degree_sum_le_one_plus_doubles {α : Type} (S : List α) (w : α → Nat)
    (cap : ∀ x ∈ S, w x ≤ 2) :
    (S.map w).sum ≤ S.length + (S.filter (fun x => decide (w x = 2))).length := by
  have h := sum_small_classes S w cap
  omega

private theorem Graph.ShortestOddCycle.no_bipartite_pentagon_remainder {G : Graph n}
    (C : G.ShortestOddCycle 5) (restricted : DensityRestrictions G)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v) (out : List (Fin n))
    (nd : out.Nodup) (fresh : ∀ x ∈ out, ∀ i, x ≠ C.cycle i)
    (split : (List.finRange n).Perm (out ++ (List.finRange 5).map C.cycle))
    (bip : (G.induced (inList out)).Bipartite) : False := by
  classical
  obtain ⟨part, cross⟩ := bip
  let p (v : Fin n) := decide (∃ i, inList out i = v ∧ part i = true)
  let A := out.filter p
  let B := out.filter (fun v => !p v)
  let rim := (List.finRange 5).map C.cycle
  let w := G.degreeIn rim
  have cap (v : Fin n) (hv : v ∈ out) : w v ≤ 2 := by
    change G.degreeIn rim v ≤ 2
    rw [G.cycle_degree_eq_contacts]
    exact C.contacts_le_two (by decide) (fresh v hv)
  have Aout : A ⊆ out := fun v hv => (List.mem_filter.mp hv).1
  have Bout : B ⊆ out := fun v hv => (List.mem_filter.mp hv).1
  have cut := List.filter_append_perm p out
  have disj (x : Fin n) (hx : x ∈ A) (y : Fin n) (hy : y ∈ B) : x ≠ y := by
    intro e
    have a := (List.mem_filter.mp hx).2
    have b := (List.mem_filter.mp hy).2
    change (!p y) = true at b
    rw [← e, a] at b
    contradiction
  have pEq (i : Fin out.length) : p (inList out i) = part i := by
    by_cases hi : part i = true
    · exact (decide_eq_true ⟨i,rfl,hi⟩).trans hi.symm
    · have no : ¬ ∃ j, inList out j = inList out i ∧ part j = true := by
        rintro ⟨j,same,hj⟩
        exact hi ((inList_injective out nd same) ▸ hj)
      simp [p, no, Bool.eq_false_iff.mpr hi]
  have mono {x y : Fin n} (hx : x ∈ out) (hy : y ∈ out) (hp : p x = p y) : ¬ G.Adj x y := by
    intro e
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hx
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem hy
    have xi : inList out ⟨i,hi⟩ = x := ei
    have yj : inList out ⟨j,hj⟩ = y := ej
    have same : p (inList out ⟨i,hi⟩) = p (inList out ⟨j,hj⟩) := by rwa [xi,yj]
    rw [pEq,pEq] at same
    exact cross ⟨i,hi⟩ ⟨j,hj⟩ (by change G.Adj (inList out _) (inList out _); rwa [xi,yj]) same
  have stableA (x : Fin n) (hx : x ∈ A) (y : Fin n) (hy : y ∈ A) : ¬ G.Adj x y :=
    mono (Aout hx) (Aout hy) ((List.mem_filter.mp hx).2.trans (List.mem_filter.mp hy).2.symm)
  have stableB (x : Fin n) (hx : x ∈ B) (y : Fin n) (hy : y ∈ B) : ¬ G.Adj x y := by
    have absent {v : Fin n} (hv : v ∈ B) : p v = false := by
      have fact := (List.mem_filter.mp hv).2
      change (!p v) = true at fact
      cases h : p v <;> simp [h] at fact ⊢
    have ax := absent hx
    have ay := absent hy
    exact mono (Bout hx) (Bout hy) (ax.trans ay.symm)
  have ndA : A.Nodup := nd.filter _
  have ndB : B.Nodup := nd.filter _
  have capA : A.length ≤ 12 := by
    by_cases more : 13 ≤ A.length
    · exact (restricted.noIndependentSet (G.hasIndependentSet_of_list A ndA more stableA)).elim
    · omega
  have capB : B.length ≤ 12 := by
    by_cases more : 13 ≤ B.length
    · exact (restricted.noIndependentSet (G.hasIndependentSet_of_list B ndB more stableB)).elim
    · omega
  have degOut (x : Fin n) (hx : x ∈ out) : 6 ≤ G.degreeIn out x := by
    have d := degree x
    have e : G.degreeIn (List.finRange n) x = G.degreeIn (out ++ rim) x := split.countP_eq _
    rw [e,G.degreeIn_append] at d
    change 8 ≤ G.degreeIn out x + w x at d
    have := cap x hx
    omega
  have degA (a : Fin n) (ha : a ∈ A) : 6 ≤ G.degreeIn B a := by
    have same : G.degreeIn (A ++ B) a = G.degreeIn out a := cut.countP_eq _
    have zero : G.degreeIn A a = 0 := List.countP_eq_zero.mpr fun x hx e =>
      stableA a ha x hx (of_decide_eq_true e)
    rw [G.degreeIn_append, zero, Nat.zero_add] at same
    rw [same]
    exact degOut a (Aout ha)
  have degB (b : Fin n) (hb : b ∈ B) : 6 ≤ G.degreeIn A b := by
    have same : G.degreeIn (A ++ B) b = G.degreeIn out b := cut.countP_eq _
    have zero : G.degreeIn B b = 0 := List.countP_eq_zero.mpr fun x hx e =>
      stableB b hb x hx (of_decide_eq_true e)
    rw [G.degreeIn_append, zero, Nat.add_zero] at same
    rw [same]
    exact degOut b (Bout hb)
  have doubleCap {S : List (Fin n)} (ndS : S.Nodup) (sub : S ⊆ out)
      (path : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ P : G.SimplePath 4 x y,
        ∀ i, P.vertex i ∈ out) :
      (S.filter (fun x => decide (w x = 2))).length ≤ 1 := by
    let D := S.filter (fun x => decide (w x = 2))
    by_cases more : 1 < D.length
    · have a0 : 0 < D.length := by omega
      let x := D[0]'a0
      let y := D[1]'more
      have two (a : Fin n) (ha : a ∈ D) : a ∈ S ∧ 2 ≤ G.neighbourCountOn C.cycle a := by
        obtain ⟨ha, adj⟩ := List.mem_filter.mp ha
        refine ⟨ha, ?_⟩
        rw [← G.cycle_degree_eq_contacts]
        exact Nat.le_of_eq (of_decide_eq_true adj).symm
      have xD := two x (List.getElem_mem a0)
      have yD := two y (List.getElem_mem more)
      have ndD : D.Nodup := ndS.filter _
      have ne : x ≠ y := fun h => by have := ndD.eq_of_getElem_eq a0 more h; omega
      obtain ⟨P,stays⟩ := path x xD.1 y yD.1 ne
      exact (C.no_four_path_between_pentagon_doubles restricted.noCycle P
        (fun i j => fresh _ (stays i) j) xD.2 yD.2).elim
    · exact Nat.le_of_not_gt more
  have oneA := doubleCap ndA Aout (by
    intro x hx y hy ne
    obtain ⟨P,stays⟩ := G.bipartite_same_side_four_from_lists ndA ndB capA capB
      disj stableA stableB degA degB restricted.noInducedBiclique hx hy ne
    exact ⟨P, fun i => (stays i).elim (fun h => Aout h) (fun h => Bout h)⟩)
  have oneB := doubleCap ndB Bout (by
    intro x hx y hy ne
    obtain ⟨P,stays⟩ := G.bipartite_same_side_four_from_lists ndB ndA capB capA
      (fun x hx y hy => (disj y hy x hx).symm) stableB stableA degB degA
      restricted.noInducedBiclique hx hy ne
    exact ⟨P, fun i => (stays i).elim (fun h => Bout h) (fun h => Aout h)⟩)
  have lower := C.outside_degree_sum_lower (d := 6) (by decide) degree out split
  change 6 * 5 ≤ (out.map w).sum at lower
  have upperA := degree_sum_le_one_plus_doubles A w (fun x hx => cap x (Aout hx))
  have upperB := degree_sum_le_one_plus_doubles B w (fun x hx => cap x (Bout hx))
  have sum : (A.map w).sum + (B.map w).sum = (out.map w).sum := by
    simpa only [List.map_append,List.sum_append] using (cut.map w).sum_nat
  omega

private theorem map_finRange_inList' (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [inList]

private theorem Graph.ShortestOddCycle.another_pentagon {G : Graph n} (C : G.ShortestOddCycle 5)
    (upper : n ≤ 33) (noTriangle : ¬ G.ContainsClique 3) (restricted : DensityRestrictions G)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (out : List (Fin n)) (nd : out.Nodup) (fresh : ∀ x ∈ out, ∀ i, x ≠ C.cycle i)
    (split : (List.finRange n).Perm (out ++ (List.finRange 5).map C.cycle)) :
    (G.induced (inList out)).HasCycleLength 5 := by
  let H := G.induced (inList out)
  have noHtriangle : ¬ H.ContainsClique 3 := by
    rintro ⟨c,inj,edges⟩
    exact noTriangle ⟨inList out ∘ c,(inList_injective out nd).comp inj,edges⟩
  have hRestricted := restricted.induced _ (inList_injective out nd)
  have size := split.length_eq
  simp only [List.length_finRange, List.length_append, List.length_map] at size
  have minDegree (i : Fin out.length) : 6 ≤ H.degreeIn (List.finRange out.length) i := by
    let x := inList out i
    have h := degree x
    have eq : G.degreeIn (List.finRange n) x =
        G.degreeIn (out ++ (List.finRange 5).map C.cycle) x := split.countP_eq _
    rw [eq,G.degreeIn_append,G.cycle_degree_eq_contacts] at h
    have upper := C.contacts_le_two (by decide) (fresh x (inList_mem _ _))
    change 6 ≤ (G.induced (inList out)).degreeIn _ i
    rw [G.degreeIn_induced,map_finRange_inList']
    change 6 ≤ G.degreeIn out x
    omega
  have nonbipartite : ¬ H.Bipartite := fun bip =>
    C.no_bipartite_pentagon_remainder restricted degree out nd fresh split bip
  obtain ⟨g,⟨Q⟩⟩ := H.shortestOddCycle_of_nonbipartite nonbipartite
  have large := Q.length_ge_of_triangle_free noHtriangle
  have bound := Q.degree_le_twice_order (d := 4) large minDegree
  have parity := Q.odd
  have cases' : g = 5 ∨ g = 7 ∨ g = 9 := by omega
  rcases cases' with rfl | rfl | rfl
  · exact ⟨Q.cycle,Q.injective,Q.rim⟩
  · exact (Q.no_heptagon (by omega) hRestricted.noCycle minDegree).elim
  · exact (hRestricted.noCycle ⟨Q.cycle,Q.injective,Q.rim⟩).elim

/-- The remaining triangle-free case must contain two disjoint pentagons.
The proof also applies at order 23. -/
theorem Graph.disjoint_pentagons_of_triangle_free {G : Graph n}
    (upper : n ≤ 33) (restricted : DensityRestrictions G) (nonbipartite : ¬ G.Bipartite)
    (noTriangle : ¬ G.ContainsClique 3) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v) :
    ∃ c d : Fin 5 → Fin n, Function.Injective c ∧ Function.Injective d ∧
      (∀ i, G.Adj (c i) (c (cycleStep i 1))) ∧
      (∀ i, G.Adj (d i) (d (cycleStep i 1))) ∧ (∀ i j, c i ≠ d j) := by
  obtain ⟨g,⟨C⟩⟩ := G.shortestOddCycle_of_nonbipartite nonbipartite
  have large := C.length_ge_of_triangle_free noTriangle
  have bound := C.degree_le_twice_order (d := 6) large degree
  have parity := C.odd
  have cases' : g = 5 ∨ g = 7 := by omega
  rcases cases' with rfl | rfl
  · obtain ⟨out,nd,fresh,_,split,_⟩ := Graph.partition_around C.cycle C.injective
    obtain ⟨d,di,de⟩ := C.another_pentagon upper noTriangle restricted degree out nd fresh split
    exact ⟨C.cycle,inList out ∘ d,C.injective,(inList_injective out nd).comp di,C.rim,de,
      fun i j => (fresh _ (inList_mem _ _) i).symm⟩
  · exact (C.no_heptagon upper restricted.noCycle (fun v => by have := degree v; omega)).elim

#print axioms Graph.disjoint_pentagons_of_triangle_free
#print axioms Graph.odd_girth_five_or_seven


/-- Search an edge table for a simple path to a marked endpoint. The
initial forbidden list can contain vertices already used by a cycle. -/
def searchPath {m : Nat} (edge : Fin m → Fin m → Bool) (target : Fin m → Bool) :
    Nat → Fin m → List (Fin m) → Bool
  | 0, u, used => !used.contains u && target u
  | length + 1, u, used =>
      !used.contains u && (List.finRange m).any (fun v =>
        edge u v && searchPath edge target length v (u :: used))

theorem searchPath_sound {G : Graph n} (f : Fin m → Fin n) (inj : Function.Injective f)
    {edge : Fin m → Fin m → Bool} (preserves : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    (target : Fin m → Bool) (length : Nat) (u : Fin m) (used : List (Fin m))
    (yes : searchPath edge target length u used = true) :
    ∃ v, target v = true ∧ ∃ P : G.SimplePath length (f u) (f v),
      ∀ i, ∃ a, a ∉ used ∧ P.vertex i = f a := by
  induction length generalizing u used with
  | zero =>
    obtain ⟨fresh,marked⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨u,marked,Graph.SimplePath.single G (f u),fun _ => ⟨u,by simpa using fresh,rfl⟩⟩
  | succ length ih =>
    obtain ⟨fresh,go⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨v,_,go⟩ := List.any_eq_true.mp go
    obtain ⟨uv,go⟩ := Bool.and_eq_true_iff.mp go
    obtain ⟨w,tw,P,cover⟩ := ih v (u :: used) go
    have fresh' (i : Fin (length + 1)) : P.reverse.vertex i ≠ f u := by
      obtain ⟨a,ha,h⟩ := cover i.rev
      intro eq
      exact ha (List.mem_cons.mpr (Or.inl (inj (h.symm.trans eq))))
    let Q := P.reverse.snoc (f u) fresh' (G.symmetric (preserves u v uv))
    refine ⟨w,tw,Q.reverse,?_⟩
    intro i
    change ∃ a, a ∉ used ∧ Q.vertex i.rev = f a
    induction i.rev using Fin.lastCases with
    | last => exact ⟨u,by simpa using fresh,Q.last⟩
    | cast j =>
      change ∃ a, a ∉ used ∧ Fin.lastCases (f u) P.reverse.vertex j.castSucc = f a
      rw [Fin.lastCases_castSucc]
      obtain ⟨a,ha,h⟩ := cover j.rev
      exact ⟨a,fun z => ha (List.mem_cons_of_mem _ z),h⟩

private def tableHasCycle {m : Nat} (edge : Fin m → Fin m → Bool) (length : Nat) : Bool :=
  (List.finRange m).any (fun a => searchPath edge (fun b => edge b a) (length - 1) a [])

private theorem tableHasCycle_sound {G : Graph n} (f : Fin m → Fin n) (inj : Function.Injective f)
    {edge : Fin m → Fin m → Bool} (preserves : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    {length : Nat} (positive : 0 < length) (yes : tableHasCycle edge length = true) :
    G.HasCycleLength length := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp yes
  obtain ⟨b,bt,P,_⟩ := searchPath_sound f inj preserves (fun b => edge b a) _ a [] ha
  have lengthEq : length - 1 + 1 = length := by omega
  rw [← lengthEq]
  exact ⟨P.vertex,P.injective,G.cycle_embedding_of_closed_path P (preserves b a bt)⟩

private abbrev PentagonEdge := Fin 5 × Fin 5

private def pentagonRimEdge (a b : Fin 5) : Bool :=
  decide (cycleStep a 1 = b ∨ cycleStep b 1 = a)

private def pentagonCutEdge (cut : List PentagonEdge) (a b : Fin 10) : Bool :=
  Fin.addCases (m := 5) (n := 5) (motive := fun _ => Bool)
    (fun i => Fin.addCases (motive := fun _ => Bool)
      (pentagonRimEdge i) (fun j => cut.contains (i,j)) b)
    (fun i => Fin.addCases (motive := fun _ => Bool)
      (fun j => cut.contains (j,i)) (pentagonRimEdge i) b)
    a

private def cyclicDistanceFive (i j : Fin 5) : Nat :=
  let d := max i.val j.val - min i.val j.val
  min d (5 - d)

private def pentagonEdgesCompatible (e f : PentagonEdge) : Bool :=
  let a := cyclicDistanceFive e.1 f.1
  let b := cyclicDistanceFive e.2 f.2
  (a == b) || (a == 0 && b == 2) || (a == 2 && b == 0)

private theorem incompatible_pair_closes_cycle (a b c d : Fin 5) :
    pentagonEdgesCompatible (a,b) (c,d) = false →
      tableHasCycle (pentagonCutEdge [(a,b),(c,d)]) 3 = true ∨
      tableHasCycle (pentagonCutEdge [(a,b),(c,d)]) 9 = true := by
  have all : ∀ a b c d : Fin 5, pentagonEdgesCompatible (a,b) (c,d) = false →
      tableHasCycle (pentagonCutEdge [(a,b),(c,d)]) 3 = true ∨
      tableHasCycle (pentagonCutEdge [(a,b),(c,d)]) 9 = true := by decide
  exact all a b c d

private def allPentagonEdges : List PentagonEdge :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).map (fun b => (a,b))

def compatibleSubsets {α : Type} (ok : α → α → Bool) : List α → List (List α)
  | [] => [[]]
  | e :: es =>
    let tails := compatibleSubsets ok es
    tails ++ (tails.filter fun t => t.all (ok e)).map (e :: ·)

theorem filter_mem_compatibleSubsets {α : Type} (ok : α → α → Bool)
    (xs : List α) (p : α → Bool)
    (good : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → ok a b = true) :
    xs.filter p ∈ compatibleSubsets ok xs := by
  induction xs with
  | nil => simp [compatibleSubsets]
  | cons e es ih =>
    have rest := ih (fun a ha b hb => good a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    cases decision : p e
    · simpa only [List.filter_cons,decision,Bool.false_eq_true,ite_false,compatibleSubsets] using
        List.mem_append_left ((compatibleSubsets ok es).filter (fun t => t.all (ok e)) |>.map (e :: ·)) rest
    · have applies : (es.filter p).all (ok e) = true := by
        apply List.all_eq_true.mpr
        intro b hb
        have h := List.mem_filter.mp hb
        exact good e (List.mem_cons_self ..) b (List.mem_cons_of_mem _ h.1) decision h.2
      simp only [List.filter_cons,decision,ite_true,compatibleSubsets]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨rest,applies⟩,rfl⟩)

private def validPentagonCuts : List (List PentagonEdge) :=
  (compatibleSubsets pentagonEdgesCompatible allPentagonEdges).filter
    (fun cut => (cut.isEmpty || cut.contains (0,0)) && !tableHasCycle (pentagonCutEdge cut) 9)

private def Graph.PentagonPairAnchored (G : Graph n) (a b : Fin 5 → Fin n) : Prop :=
  (∀ i j, ¬ G.Adj (a i) (b j)) ∨ G.Adj (a 0) (b 0)

private def rotatePentagon (c : Fin 5 → α) (a : Fin 5) (i : Fin 5) : α := c (cycleStep a i.val)

private theorem rotatePentagon_rim {G : Graph n} {c : Fin 5 → Fin n}
    (rim : ∀ i, G.Adj (c i) (c (cycleStep i 1))) (a : Fin 5) :
    ∀ i, G.Adj (rotatePentagon c a i) (rotatePentagon c a (cycleStep i 1)) := by
  intro i
  have check : ∀ a i : Fin 5, cycleStep a (cycleStep i 1).val = cycleStep (cycleStep a i.val) 1 := by decide
  simpa only [rotatePentagon, check] using rim (cycleStep a i.val)

private theorem rotatePentagon_zero (c : Fin 5 → α) (a : Fin 5) :
    rotatePentagon c a 0 = c a := by
  have check : ∀ a : Fin 5, cycleStep a (0 : Fin 5).val = a := by decide
  simp only [rotatePentagon, check]

private def pentagonLabels {n : Nat} (a b : Fin 5 → Fin n) : Fin 10 → Fin n :=
  Fin.addCases (m := 5) (n := 5) (motive := fun _ => Fin n) a b

private theorem pentagonLabels_injective {a b : Fin 5 → Fin n}
    (ai : Function.Injective a) (bi : Function.Injective b) (disj : ∀ i j, a i ≠ b j) :
    Function.Injective (pentagonLabels a b) := by
  intro i j
  change Fin (5 + 5) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [pentagonLabels, Fin.addCases_left, Fin.addCases_right]
  · exact fun e => congrArg _ (ai e)
  · exact fun e => (disj _ _ e).elim
  · exact fun e => (disj _ _ e.symm).elim
  · exact fun e => congrArg _ (bi e)

private theorem pentagonCutEdge_preserves {G : Graph n} (a b : Fin 5 → Fin n)
    (rimA : ∀ i, G.Adj (a i) (a (cycleStep i 1))) (rimB : ∀ i, G.Adj (b i) (b (cycleStep i 1)))
    (cut : List PentagonEdge) (cross : ∀ e ∈ cut, G.Adj (a e.1) (b e.2)) :
    ∀ u v, pentagonCutEdge cut u v = true → G.Adj (pentagonLabels a b u) (pentagonLabels a b v) := by
  intro u v
  change Fin (5 + 5) at u v
  induction u using Fin.addCases <;> induction v using Fin.addCases <;>
    simp only [pentagonCutEdge, pentagonLabels, Fin.addCases_left, Fin.addCases_right]
  · intro h
    rcases of_decide_eq_true h with eq | eq
    · exact eq ▸ rimA _
    · exact G.symmetric (eq ▸ rimA _)
  · exact fun h => cross _ (by simpa using h)
  · exact fun h => G.symmetric (cross _ (by simpa using h))
  · intro h
    rcases of_decide_eq_true h with eq | eq
    · exact eq ▸ rimB _
    · exact G.symmetric (eq ▸ rimB _)

private theorem valid_pentagon_cut_of_graph {G : Graph n} (a b : Fin 5 → Fin n)
    (ai : Function.Injective a) (bi : Function.Injective b) (disj : ∀ i j, a i ≠ b j)
    (rimA : ∀ i, G.Adj (a i) (a (cycleStep i 1))) (rimB : ∀ i, G.Adj (b i) (b (cycleStep i 1)))
    (noTriangle : ¬ G.ContainsClique 3) (noNine : ¬ G.ContainsC9)
    (p : PentagonEdge → Bool) (actual : ∀ e, p e = true ↔ G.Adj (a e.1) (b e.2))
    (anchored : G.PentagonPairAnchored a b) :
    allPentagonEdges.filter p ∈ validPentagonCuts := by
  have inj := pentagonLabels_injective ai bi disj
  apply List.mem_filter.mpr
  constructor
  · apply filter_mem_compatibleSubsets
    intro e _ f _ he hf
    cases check : pentagonEdgesCompatible e f
    · exfalso
      have preserves := pentagonCutEdge_preserves a b rimA rimB [e,f] (by
        intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        exact ht.elim (fun x => (actual t).mp (x ▸ he)) (fun x => (actual t).mp (x ▸ hf)))
      rcases incompatible_pair_closes_cycle e.1 e.2 f.1 f.2 check with c | c
      · exact noTriangle (G.clique_three_of_cycle (tableHasCycle_sound _ inj preserves (by decide) c))
      · exact noNine (tableHasCycle_sound _ inj preserves (by decide) c)
    · rfl
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,?_⟩
    · rcases anchored with empty | present
      · apply Bool.or_eq_true_iff.mpr
        left
        have none : (allPentagonEdges.filter p) = [] := by
          by_cases ne : (allPentagonEdges.filter p) = []
          · exact ne
          · obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ ne
            exact (empty e.1 e.2 ((actual e).mp (List.mem_filter.mp he).2)).elim
        simp [none]
      · apply Bool.or_eq_true_iff.mpr
        right
        have hx : ((0 : Fin 5),(0 : Fin 5)) ∈ allPentagonEdges := by decide
        have h := List.mem_filter.mpr ⟨hx,(actual (0,0)).mpr present⟩
        simpa using h
    have preserves := pentagonCutEdge_preserves a b rimA rimB (allPentagonEdges.filter p)
      (fun e he => (actual e).mp (List.mem_filter.mp he).2)
    cases cycle : tableHasCycle (pentagonCutEdge (allPentagonEdges.filter p)) 9
    · rfl
    · exact (noNine (tableHasCycle_sound _ inj preserves (by decide) cycle)).elim


private def pentagonDoubleMark (a : Fin 5) (i : Fin 5) : Bool :=
  decide (i = a ∨ i = cycleStep a 2)

private def pentagonPairMark (a b : Fin 5) (i : Fin 10) : Bool :=
  Fin.addCases (m := 5) (n := 5) (motive := fun _ => Bool)
    (pentagonDoubleMark a) (pentagonDoubleMark b) i

def markedConnection {m : Nat} (edge : Fin m → Fin m → Bool)
    (first last : Fin m → Bool) (length : Nat) : Bool :=
  (List.finRange m).any (fun a => first a && searchPath edge last length a [])

private theorem Graph.has_cycle_of_marked_connection {G : Graph n} (f : Fin m → Fin n)
    (inj : Function.Injective f) {edge : Fin m → Fin m → Bool}
    (preserves : ∀ a b, edge a b = true → G.Adj (f a) (f b)) {x : Fin n} (fresh : ∀ i, f i ≠ x)
    (first last : Fin m → Bool)
    (firstAttach : ∀ i, first i = true → G.Adj x (f i))
    (lastAttach : ∀ i, last i = true → G.Adj x (f i))
    (length : Nat) (has : markedConnection edge first last length = true) :
    G.HasCycleLength (length + 2) := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp has
  obtain ⟨firstMark,found⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨b,lb,P,cover⟩ := searchPath_sound f inj preserves last length a [] found
  let Q := P.snoc x (fun i => by obtain ⟨j,_,h⟩ := cover i; exact h.symm ▸ fresh j)
    (G.symmetric (lastAttach b lb))
  exact ⟨Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q (firstAttach a firstMark)⟩

private theorem pentagonPair_doubleMark_spec :
    ∀ a b : Fin 5, pentagonPair a b → ∃ c : Fin 5, (a = c ∧ b = cycleStep c 2) ∨
      (b = c ∧ a = cycleStep c 2) := by decide

private theorem Graph.ShortestOddCycle.double_mark {G : Graph n} (C : G.ShortestOddCycle 5)
    {x : Fin n} (fresh : ∀ i, x ≠ C.cycle i) (double : 2 ≤ G.neighbourCountOn C.cycle x) :
    ∃ c : Fin 5, ∀ i, pentagonDoubleMark c i = true → G.Adj x (C.cycle i) := by
  obtain ⟨a,b,ab,ha,hb⟩ := C.double_pentagon_labels fresh double
  obtain ⟨c,eq⟩ := pentagonPair_doubleMark_spec a b ab
  refine ⟨c,fun i h => ?_⟩
  obtain hi | hi := of_decide_eq_true h
  · rw [hi]
    rcases eq with ⟨e,_⟩ | ⟨e,_⟩
    · exact e ▸ ha
    · exact e ▸ hb
  · rw [hi]
    rcases eq with ⟨_,e⟩ | ⟨_,e⟩
    · exact e ▸ hb
    · exact e ▸ ha

private def Graph.pentagon_is_shortestOddCycle {G : Graph n} (noTriangle : ¬ G.ContainsClique 3)
    (c : Fin 5 → Fin n) (inj : Function.Injective c) (rim : ∀ i, G.Adj (c i) (c (cycleStep i 1))) :
    G.ShortestOddCycle 5 := by
  exact ⟨by decide,by decide,c,inj,rim,fun m lower odd hc => by
    by_cases eq : m = 3
    · subst m
      exact (noTriangle (G.clique_three_of_cycle hc)).elim
    · omega⟩

/-- Enumerating the actual crossing edges gives the same cut size as the
degree sums. -/
private theorem Graph.pentagonCut_length {G : Graph n} (c d : Fin 5 → Fin n) :
    let p (e : PentagonEdge) := by classical exact decide (G.Adj (c e.1) (d e.2))
    (allPentagonEdges.filter p).length =
      (((List.finRange 5).map c).map (G.degreeIn ((List.finRange 5).map d))).sum := by
  classical
  let p (e : PentagonEdge) := decide (G.Adj (c e.1) (d e.2))
  change _ = _
  have total (rows : List (Fin 5)) :
      ((rows.flatMap fun a => (List.finRange 5).map (fun b => (a,b))).filter p).length =
        ((rows.map c).map (G.degreeIn ((List.finRange 5).map d))).sum := by
    induction rows with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]
      congr 1
      rw [← List.countP_eq_length_filter, List.countP_map, Graph.degreeIn, List.countP_map]
      rfl
  exact total (List.finRange 5)

private noncomputable def Graph.pentagonWeight (G : Graph n) (c d : Fin 5 → Fin n) : Nat :=
  (((List.finRange 5).map c).map (G.degreeIn ((List.finRange 5).map d))).sum

private theorem Graph.pentagonWeight_comm (G : Graph n) (c d : Fin 5 → Fin n) :
    G.pentagonWeight c d = G.pentagonWeight d c := cut_sum_comm G _ _

private structure Graph.MaximalPentagonPair (G : Graph n) (C D : G.ShortestOddCycle 5) : Prop where
  disjoint : ∀ i j, C.cycle i ≠ D.cycle j
  maximal : ∀ (c d : Fin 5 → Fin n), Function.Injective c → Function.Injective d →
    (∀ i, G.Adj (c i) (c (cycleStep i 1))) → (∀ i, G.Adj (d i) (d (cycleStep i 1))) →
    (∀ i j, c i ≠ d j) → G.pentagonWeight c d ≤ G.pentagonWeight C.cycle D.cycle

private theorem Graph.exists_maximal_pentagon_pair {G : Graph n} (triangleFree : ¬ G.ContainsClique 3)
    {c₀ d₀ : Fin 5 → Fin n} (ci : Function.Injective c₀) (di : Function.Injective d₀)
    (cr : ∀ i, G.Adj (c₀ i) (c₀ (cycleStep i 1))) (dr : ∀ i, G.Adj (d₀ i) (d₀ (cycleStep i 1)))
    (disj : ∀ i j, c₀ i ≠ d₀ j) :
    ∃ C D : G.ShortestOddCycle 5, G.MaximalPentagonPair C D := by
  classical
  let P (w : Nat) := ∃ c d : Fin 5 → Fin n, Function.Injective c ∧ Function.Injective d ∧
    (∀ i, G.Adj (c i) (c (cycleStep i 1))) ∧ (∀ i, G.Adj (d i) (d (cycleStep i 1))) ∧
    (∀ i j, c i ≠ d j) ∧ G.pentagonWeight c d = w
  have cap (c d : Fin 5 → Fin n) : G.pentagonWeight c d ≤ 25 := by
    exact sum_bounded (cap := 5) (xs := (List.finRange 5).map c)
      (w := G.degreeIn ((List.finRange 5).map d)) (fun _ _ => List.countP_le_length)
  have choose (m : Nat) (hm : P (25 - m)) (le : m ≤ 25) :
      ∃ w, P w ∧ ∀ u, P u → u ≤ w := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases more : ∃ w, P w ∧ 25 - m < w
      · obtain ⟨w,hw,big⟩ := more
        have bound : w ≤ 25 := by
          obtain ⟨c,d,_,_,_,_,_,wEq⟩ := hw
          exact wEq ▸ cap c d
        exact ih (25 - w) (by omega) (by rwa [show 25 - (25 - w) = w by omega]) (by omega)
      · exact ⟨25 - m,hm,fun w hw => Nat.le_of_not_gt fun gt => more ⟨w,hw,gt⟩⟩
  have bound := cap c₀ d₀
  obtain ⟨w,⟨c,d,cInj,dInj,cRim,dRim,fresh,wEq⟩,maximal⟩ :=
    choose (25 - G.pentagonWeight c₀ d₀)
      (by rw [show 25 - (25 - G.pentagonWeight c₀ d₀) = G.pentagonWeight c₀ d₀ by omega]
          exact ⟨c₀,d₀,ci,di,cr,dr,disj,rfl⟩) (by omega)
  exact ⟨G.pentagon_is_shortestOddCycle triangleFree c cInj cRim,
    G.pentagon_is_shortestOddCycle triangleFree d dInj dRim,
    ⟨fresh,fun c' d' c'i d'i c'r d'r cd => wEq ▸
      maximal _ ⟨c',d',c'i,d'i,c'r,d'r,cd,rfl⟩⟩⟩

private theorem Graph.MaximalPentagonPair.swap {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : G.MaximalPentagonPair C D) : G.MaximalPentagonPair D C :=
  ⟨fun i j => (M.disjoint j i).symm,fun c d ci di cr dr dj => by
    rw [G.pentagonWeight_comm D.cycle C.cycle]
    exact M.maximal c d ci di cr dr dj⟩

private theorem sum_update {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    {a : α} (mem : a ∈ xs) (f : α → Nat) (b : Nat) :
    (xs.map (fun i => if i = a then b else f i)).sum + f a = (xs.map f).sum + b := by
  have eq := List.perm_cons_erase mem
  rw [(eq.map f).sum_nat, (eq.map fun i => if i = a then b else f i).sum_nat]
  have rest : (xs.erase a).map (fun i => if i = a then b else f i) = (xs.erase a).map f := by
    apply List.map_congr_left
    intro i hi
    have e : i ≠ a := fun same => (List.Nodup.not_mem_erase nd) (same ▸ hi)
    simp [e]
  simp [rest]
  omega

private theorem mem_le_nat_sum (xs : List Nat) (v : Nat) (mem : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => exact (List.not_mem_nil mem).elim
  | cons h t ih =>
    simp only [List.mem_cons] at mem
    simp only [List.sum_cons]
    rcases mem with e | e
    · omega
    · have := ih e
      omega

private theorem Graph.MaximalPentagonPair.double_attachment_swap_bound {G : Graph n}
    {C D : G.ShortestOddCycle 5} (M : G.MaximalPentagonPair C D) {x : Fin n}
    (xC : ∀ i, x ≠ C.cycle i) (xD : ∀ j, x ≠ D.cycle j)
    (double : 2 ≤ G.neighbourCountOn C.cycle x) :
    G.neighbourCountOn D.cycle x ≤ G.pentagonWeight C.cycle D.cycle := by
  classical
  obtain ⟨a,ha⟩ := C.double_mark xC double
  let m := cycleStep a 1
  let c (i : Fin 5) := if i = m then x else C.cycle i
  have ci : Function.Injective c := by
    intro i j eq
    by_cases im : i = m <;> by_cases jm : j = m
    · exact im.trans jm.symm
    · exact (xC j (by simpa [c,im,jm] using eq)).elim
    · exact (xC i (by simpa [c,im,jm] using eq.symm)).elim
    · exact C.injective (by simpa [c,im,jm] using eq)
  have rim (i : Fin 5) : G.Adj (c i) (c (cycleStep i 1)) := by
    have check : ∀ i : Fin 5, cycleStep i 1 ≠ i := by decide
    by_cases im : i = m
    · have hne : cycleStep i 1 ≠ m := fun e => check i (e.trans im.symm)
      have hr : cycleStep i 1 = cycleStep a 2 := by
        rw [im]
        exact cycleStep_add a 1 1
      unfold c
      rw [ite_eq_left im,ite_eq_right hne,hr]
      exact ha _ (decide_eq_true (Or.inr rfl))
    · by_cases nextM : cycleStep i 1 = m
      · have eq : i = a := by
          have successorInjective : Function.Injective (fun j : Fin 5 => cycleStep j 1) := by
            intro u v eq
            have test : ∀ u v : Fin 5, cycleStep u 1 = cycleStep v 1 → u = v := by decide
            exact test u v eq
          exact successorInjective nextM
        unfold c
        rw [ite_eq_right im,ite_eq_left nextM,eq]
        exact G.symmetric (ha a (decide_eq_true (Or.inl rfl)))
      · simpa [c,im,nextM] using C.rim i
  have dj (i j : Fin 5) : c i ≠ D.cycle j := by
    by_cases im : i = m
    · simpa [c,im] using xD j
    · simpa [c,im] using M.disjoint i j
  let R := (List.finRange 5).map D.cycle
  let f (i : Fin 5) := G.degreeIn R (C.cycle i)
  have row : G.degreeIn R x ≤ f m := by
    have max := M.maximal c D.cycle ci D.injective rim D.rim dj
    have changeWeight := sum_update (List.finRange 5) (List.nodup_finRange 5)
      (List.mem_finRange m) f (G.degreeIn R x)
    have wc : G.pentagonWeight c D.cycle =
        ((List.finRange 5).map (fun i => if i = m then G.degreeIn R x else f i)).sum := by
      unfold Graph.pentagonWeight
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases e : i = m <;> simp [Function.comp_apply,c,e,f,R]
    have wC : G.pentagonWeight C.cycle D.cycle = ((List.finRange 5).map f).sum := by
      simp only [Graph.pentagonWeight,List.map_map]
      rfl
    rw [wc,wC] at max
    omega
  have rowCap : f m ≤ G.pentagonWeight C.cycle D.cycle := by
    unfold Graph.pentagonWeight
    rw [List.map_map]
    have mem : f m ∈ (List.finRange 5).map f := List.mem_map.mpr ⟨m,List.mem_finRange _,rfl⟩
    exact mem_le_nat_sum _ _ mem
  rw [← G.cycle_degree_eq_contacts]
  exact Nat.le_trans row rowCap


private abbrev PentagonTriple := Fin 5 × Fin 5 × Bool

private def pentagonTripleMark (p : PentagonTriple) (i : Fin 10) : Bool :=
  Fin.addCases (m := 5) (n := 5) (motive := fun _ => Bool)
    (fun a => if p.2.2 then pentagonDoubleMark p.1 a else a == p.1)
    (fun b => if p.2.2 then b == p.2.1 else pentagonDoubleMark p.2.1 b) i

private def allPentagonTriples : List PentagonTriple :=
  allPentagonEdges.flatMap fun (a,b) => [(a,b,false),(a,b,true)]

private theorem mem_all_pentagonTriples (p : PentagonTriple) : p ∈ allPentagonTriples := by
  have census : ∀ a b : Fin 5, ∀ theDoubleSide : Bool, (a,b,theDoubleSide) ∈ allPentagonTriples := by decide
  exact census p.1 p.2.1 p.2.2

private def blockedMarks (cut : List PentagonEdge) (mark : Fin 10 → Bool) : Bool :=
  markedConnection (pentagonCutEdge cut) mark mark 1 ||
    markedConnection (pentagonCutEdge cut) mark mark 7

private def viableTriples (cut : List PentagonEdge) : List PentagonTriple :=
  allPentagonTriples.filter (fun p => !blockedMarks cut (pentagonTripleMark p))

private def pentagonPairChecks (cut : List PentagonEdge) : Bool :=
  let w := cut.length
  let edge := pentagonCutEdge cut
  let triples := viableTriples cut
  (decide (w ≤ 5)) &&
  ((decide (w < 2) || (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
    blockedMarks cut (pentagonPairMark a b)))) &&
  (if 1 ≤ w ∧ w ≤ 2 then
    triples.all (fun a => triples.all (fun b =>
      let first := pentagonTripleMark a
      let last := pentagonTripleMark b
      (markedConnection edge first last 0 || markedConnection edge first last 6) &&
        markedConnection edge first last 3))
   else decide (w < 3) || triples.isEmpty))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
private theorem pentagonPairChecks_verified : validPentagonCuts.all pentagonPairChecks = true := by decide

private theorem Graph.exists_pentagon_contact {G : Graph n} (c : Fin 5 → Fin n) (x : Fin n)
    (one : 1 ≤ G.neighbourCountOn c x) : ∃ i, G.Adj x (c i) := by
  classical
  apply Classical.byContradiction
  intro clear'
  have zero : G.neighbourCountOn c x = 0 := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact List.countP_eq_zero.mpr fun i _ e => clear' ⟨i,of_decide_eq_true e⟩
  omega

private theorem Graph.pentagon_triple_encoding {G : Graph n}
    (C D : G.ShortestOddCycle 5) {x : Fin n}
    (xC : ∀ i, x ≠ C.cycle i) (xD : ∀ j, x ≠ D.cycle j)
    (size : 3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x) :
    ∃ p : PentagonTriple, ∀ i, pentagonTripleMark p i = true →
      G.Adj x (pentagonLabels C.cycle D.cycle i) := by
  have capA := C.contacts_le_two (by decide) xC
  have capB := D.contacts_le_two (by decide) xD
  by_cases doubleA : 2 ≤ G.neighbourCountOn C.cycle x
  · obtain ⟨a,ha⟩ := C.double_mark xC doubleA
    obtain ⟨b,hb⟩ := G.exists_pentagon_contact D.cycle x (by omega)
    refine ⟨(a,b,true),fun i h => ?_⟩
    change Fin (5 + 5) at i
    induction i using Fin.addCases
    · simpa only [pentagonLabels,Fin.addCases_left] using
        ha _ (by
          simp only [pentagonTripleMark,Fin.addCases_left] at h
          simpa using h)
    · rename_i j
      have same : j = b := by
        simp only [pentagonTripleMark,Fin.addCases_right] at h
        change (j == b) = true at h
        exact eq_of_beq h
      rw [pentagonLabels,Fin.addCases_right,same]
      exact hb
  · obtain ⟨a,ha⟩ := G.exists_pentagon_contact C.cycle x (by omega)
    obtain ⟨b,hb⟩ := D.double_mark xD (by omega)
    refine ⟨(a,b,false),fun i h => ?_⟩
    change Fin (5 + 5) at i
    induction i using Fin.addCases
    · rename_i j
      have same : j = a := by simpa [pentagonTripleMark,Fin.addCases_left] using h
      rw [pentagonLabels,Fin.addCases_left,same]
      exact ha
    · simpa only [pentagonLabels,Fin.addCases_right] using
        hb _ (by
          simp only [pentagonTripleMark,Fin.addCases_right] at h
          simpa using h)

private theorem Graph.not_blocked_marks {G : Graph n} (f : Fin 10 → Fin n)
    (inj : Function.Injective f) {cut : List PentagonEdge}
    (preserves : ∀ a b, pentagonCutEdge cut a b = true → G.Adj (f a) (f b))
    (triangleFree : ¬ G.ContainsClique 3) (avoid : ¬ G.ContainsC9) {x : Fin n}
    (fresh : ∀ i, f i ≠ x) (mark : Fin 10 → Bool)
    (attach : ∀ i, mark i = true → G.Adj x (f i)) : blockedMarks cut mark = false := by
  cases tested : blockedMarks cut mark
  · rfl
  · exfalso
    rcases Bool.or_eq_true_iff.mp tested with one | seven
    · exact triangleFree (G.clique_three_of_cycle
        (G.has_cycle_of_marked_connection f inj preserves fresh mark mark attach attach 1 one))
    · exact avoid (G.has_cycle_of_marked_connection f inj preserves fresh mark mark attach attach 7 seven)

theorem Graph.has_cycle_of_marked_connection_and_exterior {G : Graph n}
    (f : Fin m → Fin n) (inj : Function.Injective f) {edge : Fin m → Fin m → Bool}
    (preserves : ∀ a b, edge a b = true → G.Adj (f a) (f b))
    {x y : Fin n} (outside : G.SimplePath d x y) (fresh : ∀ i j, outside.vertex i ≠ f j)
    (first last : Fin m → Bool)
    (firstAttach : ∀ i, first i = true → G.Adj x (f i))
    (lastAttach : ∀ i, last i = true → G.Adj y (f i))
    {l : Nat} (positive : 0 < l) (has : markedConnection edge first last l = true) :
    G.HasCycleLength (d + 2 + l) := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp has
  obtain ⟨ta,found⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨b,tb,P,inside⟩ := searchPath_sound f inj preserves last l a [] found
  have ends : a ≠ b := by
    intro e
    have h := congrArg Fin.val (P.injective (P.first.trans ((congrArg f e).trans P.last.symm)))
    change 0 = l at h
    omega
  obtain ⟨ear,ears⟩ := G.attach_exterior_path f inj ends outside fresh
    (G.symmetric (firstAttach a ta)) (lastAttach b tb)
  apply G.cycle_of_two_paths ear P.reverse (by omega) positive
  intro i j iLt jLt eq
  by_cases zero : i.val = 0
  · have eq0 : i = ⟨0,Nat.succ_pos _⟩ := Fin.ext zero
    rw [eq0,ear.first] at eq
    have h := congrArg Fin.val (P.reverse.injective (eq.symm.trans P.reverse.last.symm))
    change j.val = l at h
    omega
  · obtain ⟨k,_,v⟩ := inside j.rev
    exact ears i (by omega) iLt k (eq.trans v)

private theorem Graph.triangle_of_shared_mark {G : Graph n} (f : Fin m → Fin n)
    (edge : Fin m → Fin m → Bool)
    {x y : Fin n} (xy : G.Adj x y)
    (freshX : ∀ i, x ≠ f i) (freshY : ∀ i, y ≠ f i)
    (first last : Fin m → Bool)
    (firstAttach : ∀ i, first i = true → G.Adj x (f i))
    (lastAttach : ∀ i, last i = true → G.Adj y (f i))
    (has : markedConnection edge first last 0 = true) :
    G.ContainsClique 3 := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp has
  obtain ⟨ta,found⟩ := Bool.and_eq_true_iff.mp ha
  have tb := (Bool.and_eq_true_iff.mp found).2
  let P := Graph.SimplePath.one xy
  have ne (i : Fin 2) : P.vertex i ≠ f a := by
    change (if i.val = 0 then x else y) ≠ f a
    split
    · exact freshX a
    · exact freshY a
  let Q := P.snoc (f a) ne (lastAttach a tb)
  exact G.clique_three_of_cycle ⟨Q.vertex,Q.injective,
    G.cycle_embedding_of_closed_path Q (G.symmetric (firstAttach a ta))⟩


private theorem finRange_rotated (a : Fin 5) :
    ((List.finRange 5).map (fun i => cycleStep a i.val)).Perm (List.finRange 5) := by
  have test : ∀ a : Fin 5,
      ((List.finRange 5).map (fun i => cycleStep a i.val)).Perm (List.finRange 5) := by decide
  exact test a

private theorem Graph.pentagonWeight_rotate (G : Graph n) (c d : Fin 5 → Fin n) (i j : Fin 5) :
    G.pentagonWeight (rotatePentagon c i) (rotatePentagon d j) = G.pentagonWeight c d := by
  have left : ((List.finRange 5).map (rotatePentagon c i)).Perm ((List.finRange 5).map c) := by
    change ((List.finRange 5).map (fun k => c (cycleStep i k.val))).Perm _
    simpa only [List.map_map,Function.comp_def] using (finRange_rotated i).map c
  have right : ((List.finRange 5).map (rotatePentagon d j)).Perm ((List.finRange 5).map d) := by
    change ((List.finRange 5).map (fun k => d (cycleStep j k.val))).Perm _
    simpa only [List.map_map,Function.comp_def] using (finRange_rotated j).map d
  unfold Graph.pentagonWeight
  rw [(left.map _).sum_nat,cut_sum_comm G _ _,(right.map _).sum_nat,cut_sum_comm G _ _]

private theorem Graph.anchor_maximal_pentagon_pair {G : Graph n}
    (noTriangle : ¬ G.ContainsClique 3) {C D : G.ShortestOddCycle 5}
    (maximal : G.MaximalPentagonPair C D) :
    ∃ C' D' : G.ShortestOddCycle 5,
      G.MaximalPentagonPair C' D' ∧ G.PentagonPairAnchored C'.cycle D'.cycle := by
  by_cases some : ∃ i j, G.Adj (C.cycle i) (D.cycle j)
  · obtain ⟨i,j,edge⟩ := some
    let c := rotatePentagon C.cycle i
    let d := rotatePentagon D.cycle j
    let C' := G.pentagon_is_shortestOddCycle noTriangle c
      (C.injective.comp (cycleRotation_injective i)) (rotatePentagon_rim C.rim i)
    let D' := G.pentagon_is_shortestOddCycle noTriangle d
      (D.injective.comp (cycleRotation_injective j)) (rotatePentagon_rim D.rim j)
    refine ⟨C',D',⟨fun a b => maximal.disjoint (cycleStep i a.val) (cycleStep j b.val),?_⟩,Or.inr ?_⟩
    · intro c' d' ci di cr dr disj
      change G.pentagonWeight c' d' ≤ G.pentagonWeight c d
      unfold c d
      rw [G.pentagonWeight_rotate]
      exact maximal.maximal c' d' ci di cr dr disj
    · change G.Adj (c 0) (d 0)
      simpa [c,d,rotatePentagon_zero] using edge
  · exact ⟨C,D,maximal,Or.inl fun i j h => some ⟨i,j,h⟩⟩

private structure Graph.PentagonProfileLimits (G : Graph n)
    (C D : G.ShortestOddCycle 5) : Prop where
  width : G.pentagonWeight C.cycle D.cycle ≤ 5
  outsideCap : ∀ x, (∀ i, x ≠ C.cycle i) → (∀ i, x ≠ D.cycle i) →
    G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x ≤
      if G.pentagonWeight C.cycle D.cycle = 1 ∨ G.pentagonWeight C.cycle D.cycle = 2 then 3 else 2
  noTripleEdge : ∀ x y, (∀ i, x ≠ C.cycle i) → (∀ i, x ≠ D.cycle i) →
    (∀ i, y ≠ C.cycle i) → (∀ i, y ≠ D.cycle i) →
    3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x →
    3 ≤ G.neighbourCountOn C.cycle y + G.neighbourCountOn D.cycle y → ¬ G.Adj x y
  noTripleFourPath : ∀ {x y} (P : G.SimplePath 4 x y),
    (∀ i j, P.vertex i ≠ C.cycle j) → (∀ i j, P.vertex i ≠ D.cycle j) →
    3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x →
    3 ≤ G.neighbourCountOn C.cycle y + G.neighbourCountOn D.cycle y → False

private theorem Graph.pentagon_profile_limits {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : G.MaximalPentagonPair C D) (anchored : G.PentagonPairAnchored C.cycle D.cycle)
    (noTriangle : ¬ G.ContainsClique 3) (avoid : ¬ G.ContainsC9) :
    G.PentagonProfileLimits C D := by
  classical
  let p (e : PentagonEdge) := decide (G.Adj (C.cycle e.1) (D.cycle e.2))
  let cut := allPentagonEdges.filter p
  let w := cut.length
  let f := pentagonLabels C.cycle D.cycle
  have weight : G.pentagonWeight C.cycle D.cycle = w := (G.pentagonCut_length C.cycle D.cycle).symm
  have actual (e : PentagonEdge) : p e = true ↔ G.Adj (C.cycle e.1) (D.cycle e.2) := by simp [p]
  have present := valid_pentagon_cut_of_graph C.cycle D.cycle C.injective D.injective
    M.disjoint C.rim D.rim noTriangle avoid p actual anchored
  have check := List.all_eq_true.mp pentagonPairChecks_verified cut present
  obtain ⟨width, rest⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨quadCheck,tripleCheck⟩ := Bool.and_eq_true_iff.mp rest
  change decide (w ≤ 5) = true at width
  have wCap := of_decide_eq_true width
  have inj : Function.Injective f := pentagonLabels_injective C.injective D.injective M.disjoint
  have preserves := pentagonCutEdge_preserves C.cycle D.cycle C.rim D.rim cut
    (fun e he => (actual e).mp (List.mem_filter.mp he).2)
  have joinFresh {x : Fin n} (xa : ∀ i, x ≠ C.cycle i) (xb : ∀ i, x ≠ D.cycle i) (i : Fin 10) :
      x ≠ f i := by
    change Fin (5 + 5) at i
    induction i using Fin.addCases
    · simpa only [f,pentagonLabels,Fin.addCases_left] using xa _
    · simpa only [f,pentagonLabels,Fin.addCases_right] using xb _
  have triples {x : Fin n} (xa : ∀ i, x ≠ C.cycle i) (xb : ∀ i, x ≠ D.cycle i)
      (size : 3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x) :
      ∃ t ∈ viableTriples cut, ∀ i, pentagonTripleMark t i = true → G.Adj x (f i) := by
    obtain ⟨t,links⟩ := G.pentagon_triple_encoding C D xa xb size
    have openMark := G.not_blocked_marks f inj preserves noTriangle avoid
      (fun i => (joinFresh xa xb i).symm) _ links
    exact ⟨t,List.mem_filter.mpr ⟨mem_all_pentagonTriples t,by simp [openMark]⟩,links⟩
  have cap {x : Fin n} (xa : ∀ i, x ≠ C.cycle i) (xb : ∀ i, x ≠ D.cycle i) :
      G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x ≤
        if w = 1 ∨ w = 2 then 3 else 2 := by
    have ca := C.contacts_le_two (by decide) xa
    have cb := D.contacts_le_two (by decide) xb
    have atMostThree : G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x ≤ 3 := by
      by_cases big : 2 ≤ G.neighbourCountOn C.cycle x ∧ 2 ≤ G.neighbourCountOn D.cycle x
      · by_cases wSmall : w < 2
        · have h := M.double_attachment_swap_bound xa xb big.1
          omega
        · obtain ⟨a,ha⟩ := C.double_mark xa big.1
          obtain ⟨b,hb⟩ := D.double_mark xb big.2
          have both (i : Fin 10) (h : pentagonPairMark a b i = true) : G.Adj x (f i) := by
            change Fin (5 + 5) at i
            induction i using Fin.addCases
            · simpa only [f,pentagonLabels,Fin.addCases_left] using
                ha _ (by simpa only [pentagonPairMark,Fin.addCases_left] using h)
            · simpa only [f,pentagonLabels,Fin.addCases_right] using
                hb _ (by simpa only [pentagonPairMark,Fin.addCases_right] using h)
          change (decide (w < 2) || (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
            blockedMarks cut (pentagonPairMark a b)))) = true at quadCheck
          rw [decide_eq_false wSmall,Bool.false_or] at quadCheck
          have yes := List.all_eq_true.mp (List.all_eq_true.mp quadCheck a (List.mem_finRange a))
            b (List.mem_finRange b)
          have no := G.not_blocked_marks f inj preserves noTriangle avoid
            (fun i => (joinFresh xa xb i).symm) _ both
          rw [no] at yes
          contradiction
      · omega
    by_cases mid : w = 1 ∨ w = 2
    · simpa [mid] using atMostThree
    · rw [ite_eq_right mid]
      by_cases many : 3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x
      · exfalso
        by_cases zero : w = 0
        · by_cases ha : 2 ≤ G.neighbourCountOn C.cycle x
          · have h := M.double_attachment_swap_bound xa xb ha
            omega
          · have hb : 2 ≤ G.neighbourCountOn D.cycle x := by omega
            have h := M.swap.double_attachment_swap_bound xb xa hb
            rw [G.pentagonWeight_comm D.cycle C.cycle,weight] at h
            omega
        · have notMid : ¬ (1 ≤ w ∧ w ≤ 2) := by omega
          change (if 1 ≤ w ∧ w ≤ 2 then _ else decide (w < 3) || (viableTriples cut).isEmpty) = true
            at tripleCheck
          rw [ite_eq_right notMid, decide_eq_false (by omega : ¬ w < 3),Bool.false_or] at tripleCheck
          obtain ⟨t,mem,_⟩ := triples xa xb many
          cases eq : viableTriples cut with
          | nil => simp [eq] at mem
          | cons a tail => simp [eq] at tripleCheck
      · omega
  have conflict {x y : Fin n} (xa : ∀ i, x ≠ C.cycle i) (xb : ∀ i, x ≠ D.cycle i)
      (ya : ∀ i, y ≠ C.cycle i) (yb : ∀ i, y ≠ D.cycle i)
      (threeX : 3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x)
      (threeY : 3 ≤ G.neighbourCountOn C.cycle y + G.neighbourCountOn D.cycle y) :
      ∃ a b : PentagonTriple,
        (∀ i, pentagonTripleMark a i = true → G.Adj x (f i)) ∧
        (∀ i, pentagonTripleMark b i = true → G.Adj y (f i)) ∧
        (markedConnection (pentagonCutEdge cut) (pentagonTripleMark a) (pentagonTripleMark b) 0 = true ∨
         markedConnection (pentagonCutEdge cut) (pentagonTripleMark a) (pentagonTripleMark b) 6 = true) ∧
        markedConnection (pentagonCutEdge cut) (pentagonTripleMark a) (pentagonTripleMark b) 3 = true := by
    have mid : 1 ≤ w ∧ w ≤ 2 := by
      have h := cap xa xb
      by_cases range : w = 1 ∨ w = 2
      · omega
      · rw [ite_eq_right range] at h
        omega
    obtain ⟨a,aMem,aLinks⟩ := triples xa xb threeX
    obtain ⟨b,bMem,bLinks⟩ := triples ya yb threeY
    change (if 1 ≤ w ∧ w ≤ 2 then (viableTriples cut).all _ else _) = true at tripleCheck
    rw [ite_eq_left mid] at tripleCheck
    have found := List.all_eq_true.mp (List.all_eq_true.mp tripleCheck a aMem) b bMem
    obtain ⟨sharedOrSix,pathThree⟩ := Bool.and_eq_true_iff.mp found
    exact ⟨a,b,aLinks,bLinks,Bool.or_eq_true_iff.mp sharedOrSix,pathThree⟩
  refine ⟨by omega,?_ ,?_ ,?_⟩
  · intro x xa xb
    rw [weight]
    exact cap xa xb
  · intro x y xa xb ya yb threeX threeY xy
    obtain ⟨a,b,ha,hb,six,_⟩ := conflict xa xb ya yb threeX threeY
    rcases six with shared | long
    · exact noTriangle (G.triangle_of_shared_mark f _ xy (joinFresh xa xb) (joinFresh ya yb) _ _ ha hb shared)
    · let P := Graph.SimplePath.one xy
      have fresh (i : Fin 2) (j : Fin 10) : P.vertex i ≠ f j := by
        change (if i.val = 0 then x else y) ≠ f j
        split
        · exact joinFresh xa xb j
        · exact joinFresh ya yb j
      exact avoid (G.has_cycle_of_marked_connection_and_exterior f inj preserves P fresh _ _ ha hb
        (by decide : 0 < 6) long)
  · intro x y P fa fb tx ty
    have xa (i : Fin 5) : x ≠ C.cycle i := by rw [← P.first]; exact fa _ i
    have xb (i : Fin 5) : x ≠ D.cycle i := by rw [← P.first]; exact fb _ i
    have ya (i : Fin 5) : y ≠ C.cycle i := by rw [← P.last]; exact fa _ i
    have yb (i : Fin 5) : y ≠ D.cycle i := by rw [← P.last]; exact fb _ i
    obtain ⟨a,b,ha,hb,_,path⟩ := conflict xa xb ya yb tx ty
    exact avoid (G.has_cycle_of_marked_connection_and_exterior f inj preserves P
      (fun i j => joinFresh (fa i) (fb i) j) _ _ ha hb (by decide : 0 < 3) path)


theorem Graph.neighbour_outside_given_list {G : Graph n} {xs : List (Fin n)} {x : Fin n}
    (nodup : xs.Nodup) (avoid : List (Fin n)) (degree : avoid.length < G.degreeIn xs x) :
    ∃ y ∈ xs, G.Adj x y ∧ y ∉ avoid := by
  classical
  apply Classical.byContradiction
  intro none
  let ns := xs.filter (fun y => decide (G.Adj x y))
  have sub : ns ⊆ avoid := by
    intro y hy
    apply Classical.byContradiction
    intro fresh
    have h := List.mem_filter.mp hy
    exact none ⟨y,h.1,of_decide_eq_true h.2,fresh⟩
  have nd : ns.Nodup := nodup.filter _
  have bound := nd.length_le_of_subset sub
  change _ < xs.countP (fun y => decide (G.Adj x y)) at degree
  rw [List.countP_eq_length_filter] at degree
  change avoid.length < ns.length at degree
  omega

private theorem sum_le_twice_plus_triples {α : Type} (xs : List α) (weight : α → Nat)
    (cap : ∀ x ∈ xs, weight x ≤ 3) :
    (xs.map weight).sum ≤ 2 * xs.length + (xs.filter (fun x => decide (weight x = 3))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hcap := cap x (List.mem_cons_self ..)
    have h := ih fun y hy => cap y (List.mem_cons_of_mem _ hy)
    by_cases three : weight x = 3 <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        three,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> omega

/-- The exterior contact budget needs only the weaker integral bound
`3 * |D| ≤ |R|` on the triple layer. Every triple has at least four
neighbours incident with at most two triples. -/
private theorem Graph.pentagon_triple_budget {G : Graph n} {C D : G.ShortestOddCycle 5}
    (limits : G.PentagonProfileLimits C D) (out : List (Fin n)) (nd : out.Nodup)
    (freshA : ∀ x ∈ out, ∀ i, x ≠ C.cycle i) (freshB : ∀ x ∈ out, ∀ i, x ≠ D.cycle i)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (split : (List.finRange n).Perm
      (out ++ ((List.finRange 5).map C.cycle ++ (List.finRange 5).map D.cycle))) :
    let rim := (List.finRange 5).map C.cycle ++ (List.finRange 5).map D.cycle
    let count := G.degreeIn rim
    3 * (out.filter (fun x => decide (count x = 3))).length ≤ out.length := by
  classical
  let rim := (List.finRange 5).map C.cycle ++ (List.finRange 5).map D.cycle
  let count := G.degreeIn rim
  let triples := out.filter (fun x => decide (count x = 3))
  let rest := out.filter (fun x => decide (count x ≠ 3))
  let isLow (v : Fin n) := decide (G.degreeIn triples v ≤ 2)
  let low := rest.filter isLow
  let high := rest.filter (fun v => !isLow v)
  have both (x : Fin n) :
      count x = G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x := by
    unfold count rim
    rw [G.degreeIn_append,G.cycle_degree_eq_contacts,G.cycle_degree_eq_contacts]
  have tMem (x : Fin n) : x ∈ triples ↔ x ∈ out ∧ count x = 3 := by simp [triples]
  have rMem (x : Fin n) : x ∈ rest ↔ x ∈ out ∧ count x ≠ 3 := by simp [rest]
  have tOut : triples ⊆ out := fun x hx => ((tMem x).mp hx).1
  have rOut : rest ⊆ out := fun x hx => ((rMem x).mp hx).1
  have highOut : high ⊆ out := fun x hx => rOut (List.mem_filter.mp hx).1
  have dOf {x : Fin n} (hx : x ∈ triples) :
      3 ≤ G.neighbourCountOn C.cycle x + G.neighbourCountOn D.cycle x := by
    rw [← both]
    exact Nat.le_of_eq ((tMem x).mp hx).2.symm
  have tRest (x : Fin n) (hx : x ∈ triples) (y : Fin n) (hy : y ∈ rest) : x ≠ y := by
    intro e
    apply ((rMem y).mp hy).2
    rw [← e]
    exact ((tMem x).mp hx).2
  have noT (x : Fin n) (hx : x ∈ triples) (y : Fin n) (hy : y ∈ triples) : ¬ G.Adj x y :=
    limits.noTripleEdge _ _ (freshA x (tOut hx)) (freshB x (tOut hx))
      (freshA y (tOut hy)) (freshB y (tOut hy)) (dOf hx) (dOf hy)
  have ndT : triples.Nodup := nd.filter _
  have ndR : rest.Nodup := nd.filter _
  have oneHigh (x : Fin n) (hx : x ∈ triples) : G.degreeIn high x ≤ 1 := by
    apply degree_le_one_of_unique (ndR.filter _)
    intro z hz t ht xz xt
    by_cases zt : z = t
    · exact zt
    have large (y : Fin n) (hy : y ∈ high) : 3 ≤ G.degreeIn triples y := by
      have h := (List.mem_filter.mp hy).2
      change (!isLow y) = true at h
      have hn : ¬ G.degreeIn triples y ≤ 2 := by
        intro small
        have e : isLow y = true := decide_eq_true small
        simp [e] at h
      omega
    obtain ⟨u,hu,zu,uFresh⟩ := G.neighbour_outside_given_list ndT [x] (x := z) (by
      have := large z hz
      simp only [List.length_cons,List.length_nil]
      omega)
    obtain ⟨v,hv,tv,vFresh⟩ := G.neighbour_outside_given_list ndT [x,u] (x := t) (by
      have := large t ht
      simp only [List.length_cons,List.length_nil]
      omega)
    have uv : u ≠ v := fun e => vFresh (by rw [← e]; simp)
    have ux : u ≠ x := fun e => uFresh (by simp [e])
    have vx : v ≠ x := fun e => vFresh (by simp [e])
    obtain ⟨P,cover⟩ := G.path_four_of_alternating_edges uv ux vx zt
      (tRest u hu t (List.mem_filter.mp ht).1)
      (tRest v hv z (List.mem_filter.mp hz).1)
      (G.symmetric zu) xz xt (G.symmetric tv)
    have stays (i : Fin 5) : P.vertex i ∈ out := by
      have sub : [u,z,x,t,v] ⊆ out := by
        intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact tOut hu
        · exact highOut hz
        · exact tOut hx
        · exact highOut ht
        · exact tOut hv
      exact sub (cover i)
    exact (limits.noTripleFourPath P (fun i => freshA _ (stays i))
      (fun i => freshB _ (stays i)) (dOf hu) (dOf hv)).elim
  have lowDegree (x : Fin n) (hx : x ∈ triples) : 4 ≤ G.degreeIn low x := by
    have eq : G.degreeIn (List.finRange n) x = G.degreeIn (out ++ rim) x := split.countP_eq _
    have deg := degree x
    rw [eq,G.degreeIn_append] at deg
    change 8 ≤ G.degreeIn out x + count x at deg
    have three := ((tMem x).mp hx).2
    have restEq : G.degreeIn out x = G.degreeIn rest x := by
      apply degree_eq_filter
      intro y hy edge
      apply decide_eq_true
      intro isTriple
      exact noT x hx y ((tMem y).mpr ⟨hy,isTriple⟩) edge
    have splitRest : G.degreeIn (low ++ high) x = G.degreeIn rest x :=
      (List.filter_append_perm isLow rest).countP_eq _
    rw [G.degreeIn_append] at splitRest
    have h := oneHigh x hx
    omega
  have upperLow (y : Fin n) (hy : y ∈ low) : G.degreeIn triples y ≤ 2 :=
    of_decide_eq_true (List.mem_filter.mp hy).2
  have lower := sum_at_least lowDegree
  have upper := sum_bounded upperLow
  rw [cut_sum_comm G triples low] at lower
  have size := length_union_le ndT (ndR.filter _)
    (show ∀ x ∈ triples, ∀ y ∈ low, x ≠ y from fun x hx y hy => tRest x hx y (List.mem_filter.mp hy).1)
    tOut (show low ⊆ out from fun x hx => rOut (List.mem_filter.mp hx).1)
  change triples.length + low.length ≤ out.length at size
  change 3 * triples.length ≤ out.length
  omega

private theorem Graph.no_maximal_pentagon_pair {G : Graph n}
    (upper : n ≤ 33) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    {C D : G.ShortestOddCycle 5} (disj : ∀ i j, C.cycle i ≠ D.cycle j)
    (limits : G.PentagonProfileLimits C D) : False := by
  classical
  let A := (List.finRange 5).map C.cycle
  let B := (List.finRange 5).map D.cycle
  let out := (List.finRange n).filter (fun x => decide (x ∉ A ++ B))
  have p (x : Fin n) : x ∈ out ↔ x ∉ A ++ B := by simp [out]
  have ndA : A.Nodup := (List.nodup_finRange 5).map _ (fun _ _ h e => h (C.injective e))
  have ndB : B.Nodup := (List.nodup_finRange 5).map _ (fun _ _ h e => h (D.injective e))
  have ndO : out.Nodup := (List.nodup_finRange n).filter _
  have ndAB : (A ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨ndA,ndB,?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact disj i j
  have ndAll : (out ++ (A ++ B)).Nodup := List.nodup_append.mpr
    ⟨ndO,ndAB,fun x hx y hy e => (p x).mp hx (e ▸ hy)⟩
  have all : (List.finRange n).Perm (out ++ (A ++ B)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange n) ndAll).mpr
    intro x
    constructor
    · intro _
      apply List.mem_append.mpr
      by_cases h : x ∈ A ++ B
      · exact Or.inr h
      · exact Or.inl ((p x).mpr h)
    · exact fun _ => List.mem_finRange _
  have len := all.length_eq
  simp only [A,B,List.length_finRange,List.length_append,List.length_map] at len
  have permC : (List.finRange n).Perm ((out ++ B) ++ A) :=
    all.trans ((List.perm_append_comm (l₁ := A) (l₂ := B)).append_left out |>.trans
      (List.Perm.of_eq (List.append_assoc out B A).symm))
  have permD : (List.finRange n).Perm ((out ++ A) ++ B) :=
    all.trans (List.Perm.of_eq (List.append_assoc out A B).symm)
  have lowerC := C.outside_degree_sum_lower (d := 6) (by decide) degree _ permC
  have lowerD := D.outside_degree_sum_lower (d := 6) (by decide) degree _ permD
  change 30 ≤ ((out ++ B).map (G.degreeIn A)).sum at lowerC
  change 30 ≤ ((out ++ A).map (G.degreeIn B)).sum at lowerD
  simp only [List.map_append,List.sum_append] at lowerC lowerD
  rw [cut_sum_comm G B A] at lowerC
  let w := G.pentagonWeight C.cycle D.cycle
  have weight : (A.map (G.degreeIn B)).sum = w := rfl
  rw [weight] at lowerC lowerD
  have width := limits.width
  change w ≤ 5 at width
  have freshC (x : Fin n) (hx : x ∈ out) (i : Fin 5) : x ≠ C.cycle i := fun eq =>
    (p x).mp hx (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,eq.symm⟩))
  have freshD (x : Fin n) (hx : x ∈ out) (i : Fin 5) : x ≠ D.cycle i := fun eq =>
    (p x).mp hx (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,eq.symm⟩))
  have totals :
      (out.map (G.degreeIn (A ++ B))).sum =
        (out.map (G.degreeIn A)).sum + (out.map (G.degreeIn B)).sum := by
    induction out with
    | nil => rfl
    | cons x tail ih =>
      simp only [List.map_cons,List.sum_cons,G.degreeIn_append,ih]
      omega
  let count := G.degreeIn (A ++ B)
  have cap (x : Fin n) (hx : x ∈ out) : count x ≤ if w = 1 ∨ w = 2 then 3 else 2 := by
    unfold count
    rw [G.degreeIn_append,G.cycle_degree_eq_contacts,G.cycle_degree_eq_contacts]
    exact limits.outsideCap x (freshC x hx) (freshD x hx)
  by_cases mid : w = 1 ∨ w = 2
  · have triples := G.pentagon_triple_budget limits out ndO freshC freshD degree all
    have cutUpper := sum_le_twice_plus_triples out count (fun x hx => by
      simpa only [mid,ite_true] using cap x hx)
    change 3 * (out.filter fun x => decide (count x = 3)).length ≤ out.length at triples
    change (out.map (G.degreeIn (A ++ B))).sum ≤
      2 * out.length + (out.filter fun x => decide (count x = 3)).length at cutUpper
    rw [totals] at cutUpper
    omega
  · have cutUpper := sum_bounded (cap := 2) (xs := out) (w := count)
      (fun x hx => by simpa only [mid,ite_false] using cap x hx)
    change (out.map (G.degreeIn (A ++ B))).sum ≤ 2 * out.length at cutUpper
    rw [totals] at cutUpper
    omega

/-- Exclude the entire triangle-free branch of the hereditary reduction.
The argument needs only the upper order bound and so also supplies the
transition at order 23. -/
theorem Graph.contains_triangle_of_minimum_degree_eight {G : Graph n} (upper : n ≤ 33)
    (restricted : DensityRestrictions G) (nonbipartite : ¬ G.Bipartite)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v) : G.ContainsClique 3 := by
  apply Classical.byContradiction
  intro noTriangle
  obtain ⟨c,d,ci,di,cr,dr,disj⟩ :=
    G.disjoint_pentagons_of_triangle_free upper restricted nonbipartite noTriangle degree
  obtain ⟨C,D,maximal⟩ := G.exists_maximal_pentagon_pair noTriangle ci di cr dr disj
  obtain ⟨C',D',M,anchored⟩ := G.anchor_maximal_pentagon_pair noTriangle maximal
  have limits := G.pentagon_profile_limits M anchored noTriangle restricted.noCycle
  exact G.no_maximal_pentagon_pair upper degree M.disjoint limits

/-- The order-23 transition follows directly from the pentagon argument. -/
theorem Graph.contains_triangle_at_order23 {G : Graph 23}
    (restricted : DensityRestrictions G) (nonbipartite : ¬ G.Bipartite)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange 23) v) : G.ContainsClique 3 :=
  G.contains_triangle_of_minimum_degree_eight (by decide) restricted nonbipartite degree

/-- In the last obligation, only the branches that contain a triangle remain. -/
theorem isRamseyNumber33_of_large_triangle_cases
    (exclude_triangle : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) → G.ContainsClique 3 →
      (∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
        (G.induced f).edgeCount ≤ densityBound m) → False) : IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_large_minimal_exclusion
  intro n G n23 upper restricted dense nonbipartite connected long degree minimal
  exact exclude_triangle n G n23 upper restricted dense nonbipartite connected long degree
    (G.contains_triangle_of_minimum_degree_eight upper restricted nonbipartite degree) minimal

#print axioms Graph.contains_triangle_of_minimum_degree_eight
#print axioms Graph.contains_triangle_at_order23
#print axioms isRamseyNumber33_of_large_triangle_cases

end RamseyC9
