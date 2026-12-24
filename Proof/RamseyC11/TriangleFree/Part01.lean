module
import all RamseyC9.TriangleFreeExclusion
import all RamseyC11.LowerBound.Part01
import all RamseyC11.Hereditary.Part01
import all RamseyC11.BlockBounds.Part01

import all RamseyC11.TriangleFree.Part01Segment001


section
-- These odd-cycle facts are the length-independent part of the C9 proof.
-- Local copies keep the frozen C9 package unchanged.
namespace RamseyC9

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

end RamseyC9

namespace RamseyC11

open RamseyC9

private theorem sum_map_add_nat {xs : List α} (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem stable_edgeCountIn {G : Graph n} (xs : List (Fin n))
    (stable : ∀ x∈xs, ∀ y∈xs, ¬ G.Adj x y) : G.edgeCountIn xs=0 := by
  classical
  have z : (xs.map (G.degreeIn xs)).sum = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa using (sum_bounded (xs:=xs) (w:=G.degreeIn xs) (cap:=0) (fun x hx =>
      Nat.le_of_eq (List.countP_eq_zero.mpr (fun y hy e =>
        stable x hx y hy (of_decide_eq_true e)))))
  rw [G.degree_sum] at z
  omega

private theorem exists_maximum_in_list (f : α → Nat) {xs : List α} (ne : xs≠[]) :
    ∃ v∈xs, ∀ x∈xs, f x≤f v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases empty : xs=[]
    · subst xs
      exact ⟨a,by simp,by simp⟩
    obtain ⟨v,hv,large⟩ := ih empty
    by_cases bound : f a≤f v
    · exact ⟨v,List.mem_cons_of_mem _ hv,fun x hx =>
        (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ bound) (large x)⟩
    · refine ⟨a,by simp,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | mem
      · exact Nat.le_refl _
      · exact Nat.le_trans (large x mem) (by omega)

private theorem mul_le_quarter_square (a b : Nat) : a*b ≤ (a+b)*(a+b)/4 := by
  have ordered (a b : Nat) (le : a≤b) : 4*(a*b)≤(a+b)*(a+b) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm k a]
    omega
  have h : 4*(a*b)≤(a+b)*(a+b) := by
    by_cases le : a≤b
    · exact ordered a b le
    · simpa only [Nat.mul_comm b a,Nat.add_comm b a] using ordered b a (by omega)
  omega

private theorem triangle_of_three_edges {G : Graph n} {v x y : Fin n}
    (vx : G.Adj v x) (vy : G.Adj v y) (xy : G.Adj x y) : G.ContainsClique 3 := by
  let P := Graph.SimplePath.one vx
  have fresh (i : Fin 2) : P.vertex i≠y := by
    change (if i.val=0 then v else x)≠y
    split
    · exact fun e => G.loopless v (e.symm ▸ vy)
    · exact fun e => G.loopless x (e.symm ▸ xy)
  let Q := P.snoc y fresh xy
  exact G.clique_three_of_cycle ⟨Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q (G.symmetric vy)⟩

private theorem triangleFree_mantel {G : Graph n} (xs : List (Fin n))
    (noTriangles : ¬ G.ContainsClique 3) : G.edgeCountIn xs≤xs.length*xs.length/4 := by
  classical
  by_cases empty : xs=[]
  · simp [empty,Graph.edgeCountIn]
  obtain ⟨v,hv,large⟩ := exists_maximum_in_list (G.degreeIn xs) empty
  let A := xs.filter (fun u => decide (G.Adj v u))
  let B := xs.filter (fun u => !decide (G.Adj v u))
  have perm : (A++B).Perm xs := List.filter_append_perm _ _
  have stable (x : Fin n) (hx : x∈A) (y : Fin n) (hy : y∈A) : ¬G.Adj x y := by
    intro xy
    have vx : G.Adj v x := of_decide_eq_true (List.mem_filter.mp hx).2
    have vy : G.Adj v y := of_decide_eq_true (List.mem_filter.mp hy).2
    exact noTriangles (triangle_of_three_edges vx vy xy)
  have cap : (B.map (G.degreeIn xs)).sum ≤ G.degreeIn xs v * B.length :=
    sum_bounded (fun w hw => large _ (List.mem_filter.mp hw).1)
  have same : (B.map (G.degreeIn xs)).sum =
      2*G.edgeCountIn B+(B.map (G.degreeIn A)).sum := by
    have eq (x : Fin n) : G.degreeIn xs x=G.degreeIn B x+G.degreeIn A x := by
      rw [Nat.add_comm,←G.degreeIn_append]
      exact perm.symm.countP_eq _
    rw [List.map_congr_left (fun x _ => eq x),sum_map_add_nat,G.degree_sum]
  have count := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_append,stable_edgeCountIn A stable,Nat.zero_add,cut_sum_comm] at count
  have size : A.length+B.length=xs.length := by simpa using perm.length_eq
  have row : A.length=G.degreeIn xs v := List.countP_eq_length_filter.symm
  have square := mul_le_quarter_square A.length B.length
  rw [size,row] at square
  omega

private theorem edgeCountIn_induced_rem (G : Graph n) (xs : List (Fin n)) :
    (G.induced (inList xs)).edgeCount = G.edgeCountIn xs := by
  have map : (List.finRange xs.length).map (inList xs) = xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [inList]
  rw [← (G.induced (inList xs)).edgeCountIn_finRange,G.edgeCountIn_induced,map]

private theorem GirthCycle_cut_edges {G : Graph n} (C : G.ShortestOddCycle g) (large : 5≤g) :
    G.edgeCountIn ((List.finRange g).map C.cycle) ≤ g := by
  let rim := (List.finRange g).map C.cycle
  have degree := sum_bounded (xs:=rim) (w:=G.degreeIn rim) (cap:=2) (by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rw [G.cycle_degree_eq_contacts]
    exact C.rim_degree_le_two large i)
  rw [G.degree_sum] at degree
  simp [rim] at degree
  omega

private theorem oddCycle_has_girth_nine_cap {G : Graph n} (nb : ¬G.Bipartite)
    (nt : ¬G.ContainsClique 3) (order : n≤41)
    (hd : ∀ x, 9≤G.degreeIn (List.finRange n) x) :
    ∃ g, (g=5 ∨ g=7 ∨ g=9) ∧ Nonempty (G.ShortestOddCycle g) := by
  obtain ⟨g,⟨C⟩⟩ := G.shortestOddCycle_of_nonbipartite nb
  have large := C.length_ge_of_triangle_free nt
  have cap := C.degree_le_twice_order (d:=7) large hd
  have odd := C.odd
  exact ⟨g,by omega,⟨C⟩⟩

private def rimContactCompatible (g d : Nat) (extra : Nat) (a b : Fin g) : Prop :=
  (a=b → d+2 ≠ extra ∧ (3≤d+2 → g≤d+2 ∨ (d+2)%2=0)) ∧
  ∀ l : Fin g, 0<l.val → (cycleStep a l.val=b ∨ cycleStep b l.val=a) →
    d+2+l.val ≠ extra ∧ (g≤d+2+l.val ∨ (d+2+l.val)%2=0)

private instance (g d extra : Nat) (a b : Fin g) : Decidable (rimContactCompatible g d extra a b) :=
  inferInstanceAs (Decidable ((_ → _ ∧ (_ → _)) ∧ ∀ _ : Fin g, _ → _ → _ ∧ _))

private theorem rimContactCompatible_of_path {G : Graph n} (C : G.ShortestOddCycle g)
    (avoid : ¬G.HasCycleLength extra) {x y : Fin n}
    (P : G.SimplePath d x y) (pos : 0<d)
    (fresh : ∀ i j, P.vertex i≠C.cycle j) {a b : Fin g}
    (xa : G.Adj x (C.cycle a)) (yb : G.Adj y (C.cycle b)) :
    rimContactCompatible g d extra a b := by
  have bounds (k : Nat) (large : 3≤k) (cyc : G.HasCycleLength k) :
      k≠extra ∧ (g≤k ∨ k%2=0) := by
    refine ⟨fun eq => avoid (eq ▸ cyc),?_⟩
    by_cases even : k%2=0
    · exact Or.inr even
    · exact Or.inl (C.shortest k large (by omega) cyc)
  constructor
  · rintro rfl
    let Q := P.snoc (C.cycle a) (fun i => fresh i a) yb
    have cyc : G.HasCycleLength (d+2) :=
      ⟨Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q (G.symmetric xa)⟩
    obtain ⟨ne,par⟩ := bounds _ (by omega) cyc
    exact ⟨ne,fun _ => par⟩
  · intro l lp routes
    have ne : a≠b := by
      intro same
      subst b
      let first : Fin g := ⟨0,by have := a.isLt; omega⟩
      have zero : cycleStep a first.val=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have fixed : cycleStep a l.val=a := routes.elim id id
      have eq := cycleRotation_injective a (zero.trans fixed.symm)
      have h := congrArg Fin.val eq
      change 0=l.val at h
      omega
    apply bounds _ (by omega)
    rcases routes with e | e
    · exact G.cycle_of_rim_and_exterior C.cycle C.injective C.rim ne.symm lp l.isLt e
        P.reverse (fun i j => fresh i.rev j) yb xa
    · exact G.cycle_of_rim_and_exterior C.cycle C.injective C.rim ne lp l.isLt e P fresh xa yb

private theorem disjoint_shortestNine_doubles {G : Graph n} (C : G.ShortestOddCycle 9)
    (avoid : ¬ContainsC11 G) {x y : Fin n}
    (fx : ∀ i, x≠C.cycle i) (fy : ∀ i, y≠C.cycle i)
    (cx : 2≤G.neighbourCountOn C.cycle x) (cy : 1≤G.neighbourCountOn C.cycle y) :
    ¬G.Adj x y := by
  intro xy
  obtain ⟨a,b,ne,ha,hb⟩ := G.two_neighboursOn_of_two_le C.cycle x cx
  have contact : ∃ c, G.Adj y (C.cycle c) := by
    apply Classical.byContradiction
    intro absent
    have z := (G.neighbourCountOn_eq_zero C.cycle y).mpr (fun i e => absent ⟨i,e⟩)
    omega
  obtain ⟨c,hc⟩ := contact
  have fresh (i : Fin 2) (j : Fin 9) : (Graph.SimplePath.one xy).vertex i≠C.cycle j := by
    change (if i.val=0 then x else y)≠C.cycle j
    split
    · exact fx j
    · exact fy j
  have gaps : b.val=a.val+2 ∨ a.val=b.val+2 ∨ b.val=a.val+7 ∨ a.val=b.val+7 := by
    have different : a.val≠b.val := fun eq => ne (Fin.ext eq)
    by_cases lt : a.val<b.val
    · have g := C.contact_gap fx lt ha hb
      omega
    · have g := C.contact_gap fx (show b.val<a.val by omega) hb ha
      omega
  have certificate : ∀ a b c : Fin 9,
      (b.val=a.val+2 ∨ a.val=b.val+2 ∨ b.val=a.val+7 ∨ a.val=b.val+7) →
        rimContactCompatible 9 1 11 a c → rimContactCompatible 9 1 11 b c → False := by decide
  exact certificate a b c gaps
    (rimContactCompatible_of_path C avoid (Graph.SimplePath.one xy) (by decide) fresh ha hc)
    (rimContactCompatible_of_path C avoid (Graph.SimplePath.one xy) (by decide) fresh hb hc)

private theorem contacts_sum_le_add_doubles {xs : List α} (f : α→Nat)
    (cap : ∀ x∈xs, f x≤2) :
    (xs.map f).sum≤xs.length+(xs.filter fun x => decide (f x=2)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have cx := cap x (by simp)
    have low := ih (fun v hv => cap v (List.mem_cons_of_mem _ hv))
    by_cases eq : f x=2 <;> simp [eq] <;> omega

private theorem independentList_le_sixteen {G : Graph n} (allowed : ¬G.HasIndependentSet 17)
    {xs : List (Fin n)} (nd : xs.Nodup)
    (independent : ∀ x∈xs, ∀ y∈xs, ¬G.Adj x y) : xs.length≤16 := by
  apply Nat.le_of_not_gt
  intro many
  let p (i : Fin 17) : Fin xs.length := ⟨i.val,by have := i.isLt; omega⟩
  have inj : Function.Injective p := fun _ _ eq => Fin.ext (congrArg (fun i : Fin xs.length => i.val) eq)
  exact allowed ⟨inList xs ∘ p,(inList_injective xs nd).comp inj,
    fun i j => independent _ (inList_mem xs (p i)) _ (inList_mem xs (p j))⟩

private theorem no_nine_of_cut {G : Graph n} (C : G.ShortestOddCycle 9)
    (avoid : ¬ContainsC11 G) (independent : ¬G.HasIndependentSet 17)
    (d : Nat) (minimum : ∀ x, d+2≤G.degreeIn (List.finRange n) x)
    (many : n+7<9*d) : False := by
  classical
  obtain ⟨out,nd,fresh,_,perm,size⟩ := Graph.partition_around C.cycle C.injective
  let rim := (List.finRange 9).map C.cycle
  let f := G.degreeIn rim
  let doubles := out.filter (fun x => decide (f x=2))
  have coords {x : Fin n} (mem : x∈doubles) : x∈out ∧ G.neighbourCountOn C.cycle x=2 := by
    obtain ⟨out,eq⟩ := List.mem_filter.mp mem
    exact ⟨out,by rw [←G.cycle_degree_eq_contacts]; exact of_decide_eq_true eq⟩
  have stable : ∀ x∈doubles, ∀ y∈doubles, ¬G.Adj x y := by
    intro x hx y hy
    obtain ⟨ox,cx⟩ := coords hx
    obtain ⟨oy,cy⟩ := coords hy
    exact disjoint_shortestNine_doubles C avoid (fresh x ox) (fresh y oy)
      (by omega) (by omega)
  have bound := independentList_le_sixteen independent (nd.filter _) stable
  change doubles.length≤16 at bound
  have high := contacts_sum_le_add_doubles (xs:=out) f (fun x hx => by
    unfold f rim
    rw [G.cycle_degree_eq_contacts]
    exact C.contacts_le_two (by decide) (fresh x hx))
  have low := C.outside_degree_sum_lower (by decide) minimum out perm
  change d*9≤(out.map f).sum at low
  change (out.map f).sum≤out.length+doubles.length at high
  omega

private theorem adj_ne_vertex {G : Graph n} {a b : Fin n} (ab : G.Adj a b) : a≠b :=
  fun eq => G.loopless a (eq ▸ ab)

private theorem small_path_two {G : Graph n} {a b c : Fin n}
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a≠c) :
    ∃ P : G.SimplePath 2 a c, ∀ i, P.vertex i∈[a,b,c] := by
  let nodes := [a,b,c]
  have nd : nodes.Nodup := by simp [nodes,adj_ne_vertex ab,adj_ne_vertex bc,ac]
  let label (i : Fin 3) := inList nodes i
  refine ⟨⟨label,inList_injective nodes nd,rfl,rfl,?_⟩,fun i => inList_mem nodes i⟩
  intro i
  rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide) i with rfl | rfl
  · exact ab
  · exact bc

private theorem small_path_three {G : Graph n} {a b c d : Fin n}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a≠c) (ad : a≠d) (bd : b≠d) :
    ∃ P : G.SimplePath 3 a d, ∀ i, P.vertex i∈[a,b,c,d] := by
  let nodes := [a,b,c,d]
  have nd : nodes.Nodup := by
    simp [nodes,adj_ne_vertex ab,adj_ne_vertex bc,adj_ne_vertex cd,ac,ad,bd]
  let label (i : Fin 4) := inList nodes i
  refine ⟨⟨label,inList_injective nodes nd,rfl,rfl,?_⟩,fun i => inList_mem nodes i⟩
  intro i
  rcases (show ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 by decide) i with rfl | rfl | rfl
  · exact ab
  · exact bc
  · exact cd

private def DoubleMark {G : Graph n} (C : G.ShortestOddCycle g) (v : Fin n) (j : Fin g) : Prop :=
  G.Adj v (C.cycle (cycleStep j 1)) ∧ G.Adj v (C.cycle (cycleStep j (g-1)))

private def MarkDistanceTwo (i j : Fin g) : Prop :=
  i.val+2=j.val ∨ j.val+2=i.val ∨ i.val+(g-2)=j.val ∨ j.val+(g-2)=i.val

private instance (i j : Fin g) : Decidable (MarkDistanceTwo i j) := by
  unfold MarkDistanceTwo
  infer_instance

private theorem double_mark_of_small_odd_cycle {G : Graph n} (C : G.ShortestOddCycle g)
    (small : g=5 ∨ g=7 ∨ g=9) {v : Fin n} (fresh : ∀ i, v≠C.cycle i)
    (d : 2≤G.neighbourCountOn C.cycle v) : ∃ j, DoubleMark C v j := by
  obtain ⟨a,b,ab,ha,hb⟩ := G.two_neighboursOn_of_two_le C.cycle v d
  have dist : MarkDistanceTwo a b := by
    unfold MarkDistanceTwo
    have neq : a.val≠b.val := fun eq => ab (Fin.ext eq)
    by_cases forward : a.val<b.val
    · have := C.contact_gap fresh forward ha hb
      omega
    · have := C.contact_gap fresh (show b.val<a.val by omega) hb ha
      omega
  have test : ∃ j : Fin g, (cycleStep j 1=a ∧ cycleStep j (g-1)=b) ∨
      (cycleStep j 1=b ∧ cycleStep j (g-1)=a) := by
    rcases small with rfl | rfl | rfl
    · exact (show ∀ a b : Fin 5, MarkDistanceTwo a b → ∃ j : Fin 5,
        (cycleStep j 1=a ∧ cycleStep j 4=b) ∨ (cycleStep j 1=b ∧ cycleStep j 4=a) by decide) a b dist
    · exact (show ∀ a b : Fin 7, MarkDistanceTwo a b → ∃ j : Fin 7,
        (cycleStep j 1=a ∧ cycleStep j 6=b) ∨ (cycleStep j 1=b ∧ cycleStep j 6=a) by decide) a b dist
    · exact (show ∀ a b : Fin 9, MarkDistanceTwo a b → ∃ j : Fin 9,
        (cycleStep j 1=a ∧ cycleStep j 8=b) ∨ (cycleStep j 1=b ∧ cycleStep j 8=a) by decide) a b dist
  obtain ⟨j,⟨r,s⟩ | ⟨r,s⟩⟩ := test
  · exact ⟨j,r.symm ▸ ha,s.symm ▸ hb⟩
  · exact ⟨j,r.symm ▸ hb,s.symm ▸ ha⟩

private def MarkCompatible (g d : Nat) (a b : Fin g) : Prop :=
  rimContactCompatible g d 11 (cycleStep a 1) (cycleStep b 1) ∧
  rimContactCompatible g d 11 (cycleStep a 1) (cycleStep b (g-1)) ∧
  rimContactCompatible g d 11 (cycleStep a (g-1)) (cycleStep b 1) ∧
  rimContactCompatible g d 11 (cycleStep a (g-1)) (cycleStep b (g-1))

private instance (d : Nat) (a b : Fin g) : Decidable (MarkCompatible g d a b) := by
  unfold MarkCompatible
  infer_instance

private theorem markCompatible_of_path {G : Graph n} (C : G.ShortestOddCycle g)
    (avoid : ¬ContainsC11 G) {x y : Fin n} {a b : Fin g}
    (P : G.SimplePath d x y) (pos : 0<d) (fresh : ∀ i j, P.vertex i≠C.cycle j)
    (left : DoubleMark C x a) (right : DoubleMark C y b) : MarkCompatible g d a b :=
  ⟨rimContactCompatible_of_path C avoid P pos fresh left.1 right.1,
   rimContactCompatible_of_path C avoid P pos fresh left.1 right.2,
   rimContactCompatible_of_path C avoid P pos fresh left.2 right.1,
   rimContactCompatible_of_path C avoid P pos fresh left.2 right.2⟩

private theorem no_heptagon_path_three {G : Graph n} (C : G.ShortestOddCycle 7)
    (avoid : ¬ContainsC11 G) {x y : Fin n} (P : G.SimplePath 3 x y)
    (fresh : ∀ i j, P.vertex i≠C.cycle j)
    (dx : 2≤G.neighbourCountOn C.cycle x) (dy : 2≤G.neighbourCountOn C.cycle y) : False := by
  obtain ⟨a,am⟩ := double_mark_of_small_odd_cycle C (by decide) (fun j => P.first ▸ fresh 0 j) dx
  obtain ⟨b,bm⟩ := double_mark_of_small_odd_cycle C (by decide) (fun j => P.last ▸ fresh (Fin.last 3) j) dy
  exact (show ∀ a b : Fin 7, ¬MarkCompatible 7 3 a b by decide) a b
    (markCompatible_of_path C avoid P (by decide) fresh am bm)

private theorem sum_degrees_ge_edges_of_stable_complement {G : Graph n} {xs A B : List (Fin n)}
    (perm : (A++B).Perm xs) (stable : ∀ a∈A, ∀ b∈A, ¬G.Adj a b) :
    G.edgeCountIn xs ≤ (B.map (G.degreeIn xs)).sum := by
  have same : (B.map (G.degreeIn xs)).sum =
      2*G.edgeCountIn B+(B.map (G.degreeIn A)).sum := by
    have eq (x : Fin n) : G.degreeIn xs x=G.degreeIn B x+G.degreeIn A x := by
      rw [Nat.add_comm,←G.degreeIn_append]
      exact perm.symm.countP_eq _
    rw [List.map_congr_left (fun x _ => eq x),sum_map_add_nat,G.degree_sum]
  have count := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_append,stable_edgeCountIn A stable,Nat.zero_add,cut_sum_comm] at count
  omega

private theorem edgeCountIn_le_of_no_three_path {G : Graph n} (xs : List (Fin n)) (nd : xs.Nodup)
    (nt : ¬G.ContainsClique 3)
    (noPath : ∀ x y (P : G.SimplePath 3 x y), (∀ i, P.vertex i∈xs) → False) :
    G.edgeCountIn xs≤xs.length := by
  classical
  let high x := decide (2≤G.degreeIn xs x)
  let A := xs.filter high
  let B := xs.filter (fun x => !high x)
  have perm : (A++B).Perm xs := List.filter_append_perm _ _
  have low : ∀ x∈B, G.degreeIn xs x≤1 := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    simp [high] at h
    omega
  have stable : ∀ x∈A, ∀ y∈A, ¬G.Adj x y := by
    intro x hx y hy xy
    obtain ⟨xo,xHigh⟩ := List.mem_filter.mp hx
    obtain ⟨yo,yHigh⟩ := List.mem_filter.mp hy
    have xDeg : 2≤G.degreeIn xs x := of_decide_eq_true xHigh
    have yDeg : 2≤G.degreeIn xs y := of_decide_eq_true yHigh
    obtain ⟨a,ha,xa,ay⟩ := G.neighbour_outside_given_list nd [y] (x:=x) (show 1 < G.degreeIn xs x by omega)
    obtain ⟨b,hb,yb,bx⟩ := G.neighbour_outside_given_list nd [x] (x:=y) (show 1 < G.degreeIn xs y by omega)
    have ab : a≠b := fun eq => nt (triangle_of_three_edges xa xy (eq.symm ▸ G.symmetric yb))
    obtain ⟨P,member⟩ := small_path_three (G.symmetric xa) xy yb
      (by simpa using ay) ab (by simpa [eq_comm] using bx)
    exact noPath _ _ P (fun i => by
      rcases (show _ ∨ _ ∨ _ ∨ _ from by simpa using member i) with e | e | e | e
      · exact e.symm ▸ ha
      · exact e.symm ▸ xo
      · exact e.symm ▸ yo
      · exact e.symm ▸ hb)
  have bound := sum_degrees_ge_edges_of_stable_complement perm stable
  have cap := sum_bounded (xs:=B) (w:=G.degreeIn xs) (cap:=1) low
  have len := List.length_filter_le (fun x => !high x) xs
  change B.length≤xs.length at len
  omega

private def InCentrePair (j i : Fin 7) : Prop := i=cycleStep j 1 ∨ i=cycleStep j 6

private instance (j i : Fin 7) : Decidable (InCentrePair j i) := by
  unfold InCentrePair
  infer_instance

private theorem shareCentrePair (S : List (Fin 7))
    (each : ∀ a∈S, ∀ b∈S, a=b ∨ MarkDistanceTwo a b) :
    ∃ j, ∀ a∈S, InCentrePair j a := by
  classical
  cases S with
  | nil => exact ⟨0,by simp⟩
  | cons a tail =>
    have hit : a∈a::tail := by simp
    by_cases other : ∃ b∈a::tail, a≠b
    · obtain ⟨b,mem,ne⟩ := other
      have gap := (each a hit b mem).resolve_left ne
      have cert : ∀ a b : Fin 7, MarkDistanceTwo a b →
          ∃ j : Fin 7, ∀ c : Fin 7, (a=c ∨ MarkDistanceTwo a c) →
            (b=c ∨ MarkDistanceTwo b c) → InCentrePair j c := by decide
      obtain ⟨j,ok⟩ := cert a b gap
      exact ⟨j,fun c hc => ok c (each a hit c hc) (each b mem c hc)⟩
    · refine ⟨cycleStep a 1,fun c hc => ?_⟩
      have eq : a=c := Classical.byContradiction (fun ne => other ⟨c,hc,ne⟩)
      subst c
      exact Or.inr (by rw [cycleStep_add,cycleStep_period])

private theorem nodup_filter_partition (l : List α) (p : α→Bool) :
    (l.filter p ++ l.filter (fun x => !p x)).Perm l :=
  List.filter_append_perm _ _

private theorem crossing_degree_le_prod {G : Graph n} (A B : List (Fin n)) :
    (A.map (G.degreeIn B)).sum ≤ A.length*B.length := by
  rw [Nat.mul_comm]
  exact sum_bounded (fun _ _ => List.countP_le_length)

private theorem sum_map_partition {xs : List α} (p : α→Bool) (f : α→Nat) :
    (xs.map f).sum=((xs.filter p).map f).sum+
      ((xs.filter fun x => !p x).map f).sum := by
  have eq := ((nodup_filter_partition xs p).map f).sum_nat
  simpa only [List.map_append,List.sum_append] using eq.symm

private theorem shortestSeven_cross_bound {G : Graph n} (C : G.ShortestOddCycle 7)
    (avoid : ¬ContainsC11 G) (D W : List (Fin n)) (ndD : D.Nodup) (ndW : W.Nodup)
    (freshD : ∀ x∈D, ∀ i, x≠C.cycle i) (freshW : ∀ x∈W, ∀ i, x≠C.cycle i)
    (disj : ∀ x∈D, ∀ y∈W, x≠y)
    (many : ∀ x∈D, 2≤G.neighbourCountOn C.cycle x) :
    (W.map (G.degreeIn D)).sum≤2*D.length+2*W.length := by
  classical
  have choose (x : Fin n) : ∃ i : Fin 7, x∈D → DoubleMark C x i := by
    by_cases h : x∈D
    · obtain ⟨c,mark⟩ := double_mark_of_small_odd_cycle C (by decide) (freshD x h) (many x h)
      exact ⟨c,fun _ => mark⟩
    · exact ⟨0,fun mem => (h mem).elim⟩
  let c (x : Fin n) := Classical.choose (choose x)
  have mark (x : Fin n) (hx : x∈D) : DoubleMark C x (c x) :=
    Classical.choose_spec (choose x) hx
  have groupExists (w : Fin n) (hw : w∈W) :
      ∃ j, ∀ x∈D, G.Adj w x → InCentrePair j (c x) := by
    let N := D.filter (fun x => decide (G.Adj w x))
    have pair : ∀ a∈N.map c, ∀ b∈N.map c, a=b ∨ MarkDistanceTwo a b := by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      by_cases eq : x=y
      · exact Or.inl (congrArg c eq)
      obtain ⟨xd,wx⟩ := List.mem_filter.mp hx
      obtain ⟨yd,wy⟩ := List.mem_filter.mp hy
      obtain ⟨P,loc⟩ := small_path_two (G.symmetric (of_decide_eq_true wx))
        (of_decide_eq_true wy) eq
      have fresh (i j) : P.vertex i≠C.cycle j := by
        have inPath := loc i
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inPath
        rcases inPath with e | e | e
        · exact e.symm ▸ freshD x xd j
        · exact e.symm ▸ freshW w hw j
        · exact e.symm ▸ freshD y yd j
      have cert : ∀ a b : Fin 7, MarkCompatible 7 2 a b → a=b ∨ MarkDistanceTwo a b := by decide
      exact cert _ _ (markCompatible_of_path C avoid P (by decide) fresh (mark _ xd) (mark _ yd))
    obtain ⟨j,ok⟩ := shareCentrePair (N.map c) pair
    exact ⟨j,fun x hx e => ok _ (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true e⟩,rfl⟩)⟩
  have groups (w : Fin n) : ∃ j, w∈W → ∀ x∈D, G.Adj w x → InCentrePair j (c x) := by
    by_cases h : w∈W
    · obtain ⟨j,ok⟩ := groupExists w h
      exact ⟨j,fun _ => ok⟩
    · exact ⟨0,fun mem => (h mem).elim⟩
  let group (w : Fin n) := Classical.choose (groups w)
  have located (w : Fin n) (hw : w∈W) (x : Fin n) (hx : x∈D) (wx : G.Adj w x) :
      InCentrePair (group w) (c x) :=
    Classical.choose_spec (groups w) hw x hx wx
  let large w := decide (3≤G.degreeIn D w)
  let A := W.filter large
  let B := W.filter fun w => !large w
  have groupDist (x : Fin n) (hx : x∈D) {u v : Fin n} (hu : u∈A) (hv : v∈A)
      (xu : G.Adj x u) (xv : G.Adj x v) (ne : u≠v) : group u≠group v := by
    intro ge
    obtain ⟨uw,uBig⟩ := List.mem_filter.mp hu
    obtain ⟨vw,vBig⟩ := List.mem_filter.mp hv
    have dU : 3≤G.degreeIn D u := of_decide_eq_true uBig
    have dV : 3≤G.degreeIn D v := of_decide_eq_true vBig
    obtain ⟨a,ha,ua,ax⟩ := G.neighbour_outside_given_list ndD [x] (x:=u)
      (show 1<G.degreeIn D u by omega)
    obtain ⟨b,hb,vb,both⟩ := G.neighbour_outside_given_list ndD [x,a] (x:=v)
      (show 2<G.degreeIn D v by omega)
    have ax' : a≠x := by simpa using ax
    have bx : b≠x := fun eq => both (by simp [eq])
    have ab : a≠b := fun eq => both (by simp [eq])
    obtain ⟨P,loc⟩ := G.path_four_of_alternating_edges ab ax' bx ne (disj a ha v vw)
      (disj b hb u uw) (G.symmetric ua) xu xv (G.symmetric vb)
    have fresh (i j) : P.vertex i≠C.cycle j := by
      have list := loc i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at list
      rcases list with e | e | e | e | e
      · exact e.symm ▸ freshD a ha j
      · exact e.symm ▸ freshW u uw j
      · exact e.symm ▸ freshD x hx j
      · exact e.symm ▸ freshW v vw j
      · exact e.symm ▸ freshD b hb j
    have pa := located u uw a ha ua
    have pb := located v vw b hb vb
    rw [←ge] at pb
    have test : ∀ j a b : Fin 7, InCentrePair j a → InCentrePair j b →
        ¬MarkCompatible 7 4 a b := by decide
    exact test _ _ _ pa pb (markCompatible_of_path C avoid P (by decide) fresh (mark _ ha) (mark _ hb))
  have col (x : Fin n) (hx : x∈D) : G.degreeIn A x≤2 := by
    let N := A.filter (fun z => decide (G.Adj x z))
    have coords {z : Fin n} (hz : z∈N) : z∈A ∧ G.Adj x z :=
      ⟨(List.mem_filter.mp hz).1,of_decide_eq_true (List.mem_filter.mp hz).2⟩
    have nd : N.Nodup := (ndW.filter _).filter _
    have mapped : (N.map group).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (l:=N) _ nd
      intro u v hu hv ne
      exact groupDist x hx (coords hu).1 (coords hv).1 (coords hu).2 (coords hv).2 ne
    have sub : N.map group ⊆ [cycleStep (c x) 1,cycleStep (c x) 6] := by
      intro j hj
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hj
      obtain ⟨wa,xw⟩ := coords mem
      have ww : w∈W := (List.mem_filter.mp wa).1
      have rt := located w ww x hx (G.symmetric xw)
      have sym : ∀ a b : Fin 7, InCentrePair a b → InCentrePair b a := by decide
      simpa [InCentrePair] using sym _ _ rt
    have len := mapped.length_le_of_subset sub
    rw [Graph.degreeIn,List.countP_eq_length_filter]
    simpa [N] using len
  have little (w : Fin n) (hw : w∈B) : G.degreeIn D w≤2 := by
    have eq := (List.mem_filter.mp hw).2
    simp [large] at eq
    omega
  have st := sum_bounded (xs:=D) (w:=G.degreeIn A) (cap:=2) col
  have bt := sum_bounded (xs:=B) (w:=G.degreeIn D) (cap:=2) little
  have len := List.length_filter_le (fun w => !large w) W
  rw [sum_map_partition large,cut_sum_comm G A D]
  change B.length≤W.length at len
  change (D.map (G.degreeIn A)).sum+(B.map (G.degreeIn D)).sum≤_
  omega

private structure HeptagonLayers {G : Graph n} (C : G.ShortestOddCycle 7) where
  doubles : List (Fin n)
  others : List (Fin n)
  zone : List (Fin n)
  partition : (List.finRange n).Perm
    ((doubles++others)++(List.finRange 7).map C.cycle)
  othersDistinct : others.Nodup
  zoneSubset : zone⊆others
  zoneDistinct : zone.Nodup
  zoneStable : ∀ x∈zone, ∀ y∈zone, ¬G.Adj x y
  doublesEdges : G.edgeCountIn doubles≤doubles.length
  twiceCut : ∀ d, (∀ x, d+2≤G.degreeIn (List.finRange n) x) →
    d*7≤2*doubles.length+others.length
  rimCut : (((doubles++others).map (G.degreeIn ((List.finRange 7).map C.cycle)))).sum ≤
    2*doubles.length+others.length
  crossing : (doubles.map (G.degreeIn others)).sum≤2*doubles.length+2*zone.length
  crossingProduct : (doubles.map (G.degreeIn others)).sum≤doubles.length*zone.length
  exteriorDegrees : ∀ d, (∀ v, d+2≤G.degreeIn (List.finRange n) v) →
    d*doubles.length≤ 2*G.edgeCountIn doubles+(doubles.map (G.degreeIn others)).sum

private theorem heptagon_layers {G : Graph n} (C : G.ShortestOddCycle 7)
    (nt : ¬G.ContainsClique 3) (avoid : ¬ContainsC11 G) : Nonempty (HeptagonLayers C) := by
  classical
  obtain ⟨out,nd,fresh,_,perm,_⟩ := Graph.partition_around C.cycle C.injective
  let rim := (List.finRange 7).map C.cycle
  let f := G.degreeIn rim
  let isDouble v := decide (f v=2)
  let D := out.filter isDouble
  let W := out.filter fun v => !isDouble v
  let Z := W.filter fun y => decide (∃ x∈D, G.Adj y x)
  let p := (nodup_filter_partition out isDouble).append_right rim
  have whole : (List.finRange n).Perm ((D++W)++rim) := perm.trans p.symm
  have freshD (x : Fin n) (h : x∈D) := fresh x (List.mem_filter.mp h).1
  have freshW (x : Fin n) (h : x∈W) := fresh x (List.mem_filter.mp h).1
  have cm (x : Fin n) (hx : x∈D) : G.neighbourCountOn C.cycle x=2 := by
    rw [←G.cycle_degree_eq_contacts]
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have sp (x : Fin n) (hx : x∈D) : f x=2 := by
    rw [show f x=G.neighbourCountOn C.cycle x from G.cycle_degree_eq_contacts C.cycle x]
    exact cm x hx
  have ndD : D.Nodup := nd.filter _
  have ndW : W.Nodup := nd.filter _
  have disj (x : Fin n) (hx : x∈D) (y : Fin n) (hy : y∈W) : x≠y := by
    rintro rfl
    have e := (List.mem_filter.mp hx).2
    have no := (List.mem_filter.mp hy).2
    change isDouble x=true at e
    change (!isDouble x)=true at no
    simp [e] at no
  have zoneSub : Z⊆W := fun _ mem => (List.mem_filter.mp mem).1
  have zoneStable (u : Fin n) (hu : u∈Z) (v : Fin n) (hv : v∈Z) : ¬G.Adj u v := by
    intro uv
    have hu' : ∃ x∈D, G.Adj u x := of_decide_eq_true (List.mem_filter.mp hu).2
    have hv' : ∃ x∈D, G.Adj v x := of_decide_eq_true (List.mem_filter.mp hv).2
    obtain ⟨x,hx,ux⟩ := hu'
    obtain ⟨y,hy,vy⟩ := hv'
    have ne : x≠y := fun eq => nt (triangle_of_three_edges uv ux (eq.symm ▸ vy))
    obtain ⟨P,loc⟩ := small_path_three (G.symmetric ux) uv vy
      (disj x hx v (zoneSub hv)) ne ((disj y hy u (zoneSub hu)).symm)
    have outer (i j) : P.vertex i≠C.cycle j := by
      have info := loc i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at info
      rcases info with e | e | e | e
      · exact e.symm ▸ freshD x hx j
      · exact e.symm ▸ freshW u (zoneSub hu) j
      · exact e.symm ▸ freshW v (zoneSub hv) j
      · exact e.symm ▸ freshD y hy j
    exact no_heptagon_path_three C avoid P outer (by have := cm x hx; omega) (by have := cm y hy; omega)
  have eD : G.edgeCountIn D≤D.length := by
    apply edgeCountIn_le_of_no_three_path D ndD nt
    intro x y P loc
    have hx : x∈D := P.first ▸ loc 0
    have hy : y∈D := P.last ▸ loc (Fin.last 3)
    exact no_heptagon_path_three C avoid P (fun i j => freshD _ (loc i) j)
      (by have := cm x hx; omega) (by have := cm y hy; omega)
  have cutEq (x : Fin n) (hx : x∈D) : G.degreeIn W x=G.degreeIn Z x := by
    exact degree_eq_filter (fun y => decide (∃ d∈D, G.Adj y d))
      (fun y _ adj => decide_eq_true ⟨x,hx,G.symmetric adj⟩)
  have eqCut : (D.map (G.degreeIn W)).sum=(D.map (G.degreeIn Z)).sum :=
    congrArg List.sum (List.map_congr_left cutEq)
  have cutZ := shortestSeven_cross_bound C avoid D Z ndD (ndW.filter _)
    freshD (fun w hw => freshW w (zoneSub hw)) (fun x hx y hy => disj x hx y (zoneSub hy))
    (fun x hx => Nat.le_of_eq (cm x hx).symm)
  have cutP := crossing_degree_le_prod (G:=G) D Z
  have rimCap : ((D++W).map f).sum≤2*D.length+W.length := by
    simp only [List.map_append,List.sum_append]
    have ds := sum_bounded (xs:=D) (w:=f) (cap:=2) (fun x hx => Nat.le_of_eq (sp x hx))
    have ws := sum_bounded (xs:=W) (w:=f) (cap:=1) (fun w hw => by
      have high := C.contacts_le_two (by decide) (freshW w hw)
      rw [←G.cycle_degree_eq_contacts] at high
      change f w≤2 at high
      have bit := (List.mem_filter.mp hw).2
      simp [isDouble] at bit
      omega)
    omega
  refine ⟨⟨D,W,Z,whole,ndW,zoneSub,ndW.filter _,zoneStable,eD,?_,rimCap,?_,?_,?_⟩⟩
  · intro d minimum
    have low := C.outside_degree_sum_lower (by decide) minimum (D++W) whole
    exact Nat.le_trans low rimCap
  · rw [eqCut,cut_sum_comm]
    exact cutZ
  · exact eqCut.symm ▸ cutP
  · intro d minimum
    have deg (x : Fin n) (hx : x∈D) : d≤G.degreeIn D x+G.degreeIn W x := by
      have eq : G.degreeIn (List.finRange n) x=G.degreeIn ((D++W)++rim) x := whole.countP_eq _
      have hd := minimum x
      rw [eq,G.degreeIn_append,G.degreeIn_append] at hd
      have row := sp x hx
      change G.degreeIn rim x=2 at row
      omega
    have sum := sum_at_least (xs:=D) (w:=fun x => G.degreeIn D x+G.degreeIn W x) (cap:=d) deg
    rw [sum_map_add_nat,G.degree_sum] at sum
    exact sum

private theorem no_seven_of_minimum_nine {G : Graph n} (C : G.ShortestOddCycle 7)
    (nt : ¬G.ContainsClique 3) (avoid : ¬ContainsC11 G) (upper : n≤41)
    (degree : ∀ v, 9≤G.degreeIn (List.finRange n) v) : False := by
  obtain ⟨L⟩ := heptagon_layers C nt avoid
  have size := L.partition.length_eq
  simp only [List.length_append,List.length_map,List.length_finRange] at size
  have corner := L.twiceCut 7 degree
  have within := L.doublesEdges
  have degreeD := L.exteriorDegrees 7 degree
  have cut := L.crossing
  have sub := L.zoneDistinct.length_le_of_subset L.zoneSubset
  omega

/-- Every triangle-free counterexample to the hereditary bound has a pentagon. -/
theorem MinimalDensityCounterexample.triangleFree_has_pentagon {G : Graph n}
    (h : MinimalDensityCounterexample G) (nt : ¬G.ContainsClique 3) : G.HasCycleLength 5 := by
  have degree (x : Fin n) : 9≤G.degreeIn (List.finRange n) x :=
    Nat.le_trans (by unfold densityMinDegree; split <;> (try split) <;> omega)
      (h.degree_lower h.order_gt_twenty x)
  obtain ⟨g,casesG,⟨C⟩⟩ := oddCycle_has_girth_nine_cap h.not_bipartite nt h.orderUpper degree
  rcases casesG with rfl | rfl | rfl
  · exact ⟨C.cycle,C.injective,C.rim⟩
  · exact (no_seven_of_minimum_nine C nt h.restrictions.noCycle h.orderUpper degree).elim
  · exact (no_nine_of_cut C h.restrictions.noCycle h.restrictions.noIndependentSet 7 degree
      (by have := h.orderUpper; omega)).elim


private def zarFiveCap (a b : Nat) : Nat :=
  let table : Array (Array Nat) := #[
    #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    #[0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32],
    #[0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48],
    #[0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64],
    #[0, 5, 10, 15, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68],
    #[0, 6, 12, 18, 24, 28, 33, 38, 43, 48, 52, 57, 62, 67, 72, 76, 81],
    #[0, 7, 14, 21, 28, 32, 38, 44, 50, 56, 61, 67, 72, 78, 84, 88, 93],
    #[0, 8, 16, 24, 32, 36, 43, 50, 57, 64, 70, 76, 82, 87, 93, 98, 104],
    #[0, 9, 18, 27, 36, 40, 48, 56, 64, 72, 78, 84, 91, 97, 104, 110, 116],
    #[0, 10, 20, 30, 40, 44, 52, 61, 70, 78, 86, 93, 100, 108, 115, 122, 129],
    #[0, 11, 22, 33, 44, 48, 57, 67, 76, 84, 93, 102, 110, 118, 126, 134, 141],
    #[0, 12, 24, 36, 48, 52, 62, 72, 82, 91, 100, 110, 120, 129, 137, 145, 153],
    #[0, 13, 26, 39, 52, 56, 67, 78, 87, 97, 108, 118, 129, 138, 147, 156, 165],
    #[0, 14, 28, 42, 56, 60, 72, 84, 93, 104, 115, 126, 137, 147, 158, 168, 177],
    #[0, 15, 30, 45, 60, 64, 76, 88, 98, 110, 122, 134, 145, 156, 168, 180, 190],
    #[0, 16, 32, 48, 64, 68, 81, 93, 104, 116, 129, 141, 153, 165, 177, 190, 201]]
  (table[a]?.getD #[])[b]?.getD (a*b)

private theorem zarFiveCap_checked :
    ∀ a b : Fin 17, a.val*b.val≤zarFiveCap a.val b.val ∨
        momentReject a.val b.val (zarFiveCap a.val b.val+1) ∨
        momentReject b.val a.val (zarFiveCap a.val b.val+1) := by decide +kernel

private theorem stableBipartition {G : Graph n} (xs : List (Fin n))
    (bip : (G.induced (inList xs)).Bipartite) :
    ∃ A B : List (Fin n), (A++B).Perm xs ∧
      (∀ x∈A, ∀ y∈A, ¬G.Adj x y) ∧ (∀ x∈B, ∀ y∈B, ¬G.Adj x y) := by
  classical
  obtain ⟨side,ok⟩ := bip
  have lookup (x : Fin n) : x∈xs → ∃ i, inList xs i=x := fun h => exists_inList_of_mem h
  let part (x : Fin n) := if h : x∈xs then side (Classical.choose (lookup x h)) else false
  have across (x : Fin n) (hx : x∈xs) (y : Fin n) (hy : y∈xs) :
      G.Adj x y → part x≠part y := by
    intro edge
    simp only [part,dite_eq_left hx,dite_eq_left hy]
    apply ok _ _
    change G.Adj (inList xs (Classical.choose (lookup x hx))) (inList xs (Classical.choose (lookup y hy)))
    rwa [Classical.choose_spec (lookup x hx),Classical.choose_spec (lookup y hy)]
  refine ⟨xs.filter part,xs.filter (fun x => !part x),List.filter_append_perm _ _,?_,?_⟩
  · intro x hx y hy edge
    obtain ⟨xin,xs⟩ := List.mem_filter.mp hx
    obtain ⟨yin,ys⟩ := List.mem_filter.mp hy
    exact across x xin y yin edge (xs.trans ys.symm)
  · intro x hx y hy edge
    obtain ⟨xin,xs⟩ := List.mem_filter.mp hx
    obtain ⟨yin,ys⟩ := List.mem_filter.mp hy
    have lx : part x=false := by simpa using xs
    have ly : part y=false := by simpa using ys
    exact across x xin y yin edge (lx.trans ly.symm)

private theorem k55_cut_cap {G : Graph n} (A B : List (Fin n))
    (allowed : ¬ContainsInducedK55 G) (ndA : A.Nodup) (ndB : B.Nodup)
    (sA : ∀ x∈A, ∀ y∈A, ¬G.Adj x y) (sB : ∀ x∈B, ∀ y∈B, ¬G.Adj x y)
    (disj : ∀ x∈A, ∀ y∈B, x≠y) (aCap : A.length≤16) (bCap : B.length≤16) :
    (A.map (G.degreeIn B)).sum≤zarFiveCap A.length B.length := by
  let a : Fin 17 := ⟨A.length,by omega⟩
  let b : Fin 17 := ⟨B.length,by omega⟩
  rcases zarFiveCap_checked a b with prod | reject
  · exact Nat.le_trans (crossing_degree_le_prod A B) prod
  apply Nat.le_of_not_gt
  intro dense
  rcases reject with left | right
  · exact no_large_bipartite_moment A B bCap _ dense
      (five_neighbour_moment A B ndA ndB allowed disj sA sB) left
  · rw [cut_sum_comm G A B] at dense
    exact no_large_bipartite_moment B A aCap _ dense
      (five_neighbour_moment B A ndB ndA allowed
        (fun x hx y hy => (disj y hy x hx).symm) sB sA) right

private def stableBipCap (w z : Nat) : Nat :=
  (((List.range 17).flatMap fun a => (List.range 17).filterMap fun i =>
    if a≤w ∧ w-a≤16 ∧ i≤a ∧ i≤z ∧ z-i≤w-a then
      some (min (zarFiveCap a (w-a)) (a*(w-a)-i*(z-i)))
    else none).foldl max 0)

private theorem fold_max_has_bound {l : List Nat} {x : Nat} (hx : x∈l) (a : Nat) :
    x ≤ l.foldl max a := by
  have envelope (l : List Nat) (a : Nat) : a≤l.foldl max a := by
    induction l generalizing a with
    | nil => exact Nat.le_refl _
    | cons q qs ih => exact Nat.le_trans (Nat.le_max_left a q) (ih (max a q))
  induction l generalizing a with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_trans (Nat.le_max_right a x) (envelope bs (max a x))
    · exact ih h (max a b)

private theorem bipartite_with_stable_zone_cap {G : Graph n} (W Z : List (Fin n))
    (nd : W.Nodup) (zs : Z⊆W) (ndZ : Z.Nodup)
    (zStable : ∀ x∈Z, ∀ y∈Z, ¬G.Adj x y)
    (allowed : ¬G.HasIndependentSet 17) (biclique : ¬ContainsInducedK55 G)
    (bip : (G.induced (inList W)).Bipartite) :
    G.edgeCountIn W≤stableBipCap W.length Z.length := by
  classical
  obtain ⟨A,B,part,sA,sB⟩ := stableBipartition W bip
  obtain ⟨ndA,ndB,disj⟩ := List.nodup_append.mp (part.nodup_iff.mpr nd)
  have aCap := independentList_le_sixteen allowed ndA sA
  have bCap := independentList_le_sixteen allowed ndB sB
  let A₀ := A.filter (fun x => decide (x∈Z))
  let A₁ := A.filter (fun x => !decide (x∈Z))
  let B₀ := B.filter (fun x => decide (x∈Z))
  let B₁ := B.filter (fun x => !decide (x∈Z))
  have Acount : A₀.length+A₁.length=A.length := by
    simpa only [List.length_append] using (List.filter_append_perm (fun x => decide (x∈Z)) A).length_eq
  have Bcount : B₀.length+B₁.length=B.length := by
    simpa only [List.length_append] using (List.filter_append_perm (fun x => decide (x∈Z)) B).length_eq
  have Zcount : A₀.length+B₀.length=Z.length := by
    have perm : (A₀++B₀).Perm Z := by
      rw [show A₀++B₀=(A++B).filter (fun x => decide (x∈Z)) by simp [A₀,B₀,List.filter_append]]
      apply (List.perm_ext_iff_of_nodup ((List.nodup_append.mpr ⟨ndA,ndB,disj⟩).filter
        (fun x => decide (x∈Z))) ndZ).mpr
      intro x
      constructor
      · intro hx
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      · intro hx
        exact List.mem_filter.mpr ⟨part.mem_iff.mpr (zs hx),decide_eq_true hx⟩
    simpa using perm.length_eq
  have sizes : A.length+B.length=W.length := by simpa using part.length_eq
  have cut := G.edgeCountIn_eq_cross_sum A B sA sB
  rw [G.edgeCountIn_perm part] at cut
  have rect (x : Fin n) (hx : x∈A₀) : G.degreeIn B x≤B₁.length := by
    have eq : G.degreeIn B x=G.degreeIn B₁ x := degree_eq_filter (fun y => !decide (y∈Z))
      (fun y _ e => by
        have xz : x∈Z := of_decide_eq_true (List.mem_filter.mp hx).2
        have yz : ¬ y∈Z := fun hy => zStable x xz y hy e
        simp [yz])
    exact eq ▸ (List.countP_le_length : G.degreeIn B₁ x≤B₁.length)
  have crossCap : G.edgeCountIn W≤A.length*B.length-A₀.length*B₀.length := by
    have v := (sum_bounded (xs:=A₀) (w:=G.degreeIn B) (cap:=B₁.length) rect)
    have rest : (A₁.map (G.degreeIn B)).sum≤B.length*A₁.length :=
      sum_bounded (fun _ _ => List.countP_le_length)
    rw [sum_map_partition (fun x => decide (x∈Z))] at cut
    change G.edgeCountIn W=(A₀.map (G.degreeIn B)).sum+(A₁.map (G.degreeIn B)).sum at cut
    rw [←Acount,←Bcount] at *
    simp only [Nat.add_mul,Nat.mul_add] at *
    rw [Nat.mul_comm B₁.length A₀.length] at v
    rw [Nat.mul_comm B₀.length A₁.length,Nat.mul_comm B₁.length A₁.length] at rest
    omega
  have sizeCap := k55_cut_cap A B biclique ndA ndB sA sB disj aCap bCap
  have cut' : G.edgeCountIn W=(A.map (G.degreeIn B)).sum := by
    rw [←G.edgeCountIn_perm part, G.edgeCountIn_eq_cross_sum A B sA sB]
  rw [←cut'] at sizeCap
  apply Nat.le_trans (Nat.le_min.mpr ⟨sizeCap,crossCap⟩)
  apply fold_max_has_bound _ 0
  apply List.mem_flatMap.mpr
  refine ⟨A.length,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨A₀.length,List.mem_range.mpr (by omega),?_⟩
  have Asub : W.length-A.length=B.length := by omega
  have Zsub : Z.length-A₀.length=B₀.length := by omega
  simp [Asub,Zsub,bCap,show A.length≤W.length by omega,show A₀.length≤A.length by omega,
    show A₀.length≤Z.length by omega,show B₀.length≤B.length by omega]


private theorem inducedCycle_to_graph {G : Graph n} {f : Fin m→Fin n}
    (inj : Function.Injective f) (h : (G.induced f).HasCycleLength k) : G.HasCycleLength k := by
  obtain ⟨c,ci,cr⟩ := h
  exact ⟨f∘c,inj.comp ci,cr⟩

private theorem induced_no_triangle {G : Graph n} {f : Fin m→Fin n}
    (inj : Function.Injective f) (nt : ¬G.ContainsClique 3) : ¬(G.induced f).ContainsClique 3 := by
  rintro ⟨c,ci,cr⟩
  exact nt ⟨f∘c,inj.comp ci,cr⟩

private def oddCycleMantelCap (g w : Nat) : Nat :=
  g + 2*(w-g) + (w-g)*(w-g)/4

private theorem triangleFree_of_oddCycle_cut_cap {G : Graph n} (nt : ¬G.ContainsClique 3)
    (C : G.ShortestOddCycle g) (small : 5≤g) :
    G.edgeCount≤oddCycleMantelCap g n := by
  obtain ⟨out,_,fresh,_,split,size⟩ := Graph.partition_around C.cycle C.injective
  let rim := (List.finRange g).map C.cycle
  have a := triangleFree_mantel out nt
  have b := GirthCycle_cut_edges C small
  have cross := sum_bounded (xs:=out) (w:=G.degreeIn rim) (cap:=2) (fun x hx => by
    rw [show G.degreeIn rim x=G.neighbourCountOn C.cycle x from G.cycle_degree_eq_contacts C.cycle x]
    exact C.contacts_le_two small (fresh x hx))
  have count := G.edgeCountIn_perm split
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at count
  have e : out.length=n-g := by omega
  rw [e] at a cross
  unfold oddCycleMantelCap
  change G.edgeCount=G.edgeCountIn out+G.edgeCountIn rim+(out.map (G.degreeIn rim)).sum at count
  change G.edgeCountIn rim≤g at b
  omega

private theorem stableZoneMantel {G : Graph n} (W Z : List (Fin n)) (ndW : W.Nodup)
    (ndZ : Z.Nodup) (subset : Z⊆W) (sZ : ∀ x∈Z, ∀ y∈Z, ¬G.Adj x y)
    (nt : ¬G.ContainsClique 3) :
    G.edgeCountIn W≤Z.length*(W.length-Z.length)+(W.length-Z.length)*(W.length-Z.length)/4 := by
  classical
  let yes (v : Fin n) := decide (v∈Z)
  let left := W.filter yes
  let right := W.filter (fun v => !yes v)
  have lp : Z.Perm left := (List.perm_ext_iff_of_nodup ndZ (ndW.filter _)).mpr (by
    intro x
    exact ⟨fun hx => List.mem_filter.mpr ⟨subset hx,decide_eq_true hx⟩,
      fun hx => of_decide_eq_true (List.mem_filter.mp hx).2⟩)
  have partition : (Z++right).Perm W := (lp.append_right right).trans (List.filter_append_perm _ _)
  have size : right.length=W.length-Z.length := by
    have p := partition.length_eq
    simp only [List.length_append] at p
    omega
  have count := G.edgeCountIn_perm partition
  rw [G.edgeCountIn_append,stable_edgeCountIn Z sZ,Nat.zero_add] at count
  have rc := triangleFree_mantel right nt
  have cut := crossing_degree_le_prod (G:=G) Z right
  rw [size] at rc cut
  omega

private def heptagonZoneCap (w z : Nat) : Nat :=
  min (w*w/4) (min (z*(w-z)+(w-z)*(w-z)/4)
    (max (if w<7 then 0 else oddCycleMantelCap 7 w) (stableBipCap w z)))

private theorem heptagon_zone_cap {G : Graph n} (C : G.ShortestOddCycle 7)
    (nt : ¬G.ContainsClique 3) (independent : ¬G.HasIndependentSet 17)
    (biclique : ¬ContainsInducedK55 G) (L : HeptagonLayers C) :
    G.edgeCountIn L.others≤heptagonZoneCap L.others.length L.zone.length := by
  refine Nat.le_min.mpr ⟨triangleFree_mantel L.others nt,Nat.le_min.mpr
    ⟨stableZoneMantel L.others L.zone L.othersDistinct L.zoneDistinct L.zoneSubset L.zoneStable nt,?_⟩⟩
  let H := G.induced (inList L.others)
  have inj := inList_injective L.others L.othersDistinct
  by_cases bip : H.Bipartite
  · exact Nat.le_trans (bipartite_with_stable_zone_cap L.others L.zone L.othersDistinct
      L.zoneSubset L.zoneDistinct L.zoneStable independent biclique bip) (Nat.le_max_right _ _)
  obtain ⟨g,⟨K⟩⟩ := H.shortestOddCycle_of_nonbipartite bip
  have lower := C.shortest g K.lengthGe K.odd (inducedCycle_to_graph inj ⟨K.cycle,K.injective,K.rim⟩)
  have upper : g≤L.others.length := VertexSubset.order_le ⟨g,K.cycle,K.injective⟩
  have cap := triangleFree_of_oddCycle_cut_cap (induced_no_triangle inj nt) K (by omega)
  change (G.induced (inList L.others)).edgeCount≤oddCycleMantelCap g L.others.length at cap
  rw [edgeCountIn_induced_rem] at cap
  have arithmetic : oddCycleMantelCap g L.others.length≤oddCycleMantelCap 7 L.others.length := by
    unfold oddCycleMantelCap
    have le : L.others.length-g≤L.others.length-7 := by omega
    have square := Nat.div_le_div_right (Nat.mul_le_mul le le) (c:=4)
    omega
  have large : ¬L.others.length<7 := by change g≤L.others.length at upper; omega
  rw [ite_eq_right large]
  exact Nat.le_trans cap (Nat.le_trans arithmetic (Nat.le_max_left _ _))

private theorem heptagon_total_edge_cap {G : Graph n} (C : G.ShortestOddCycle 7)
    (L : HeptagonLayers C) {otherCap : Nat} (rest : G.edgeCountIn L.others≤otherCap) :
    G.edgeCount≤7+3*L.doubles.length+L.others.length+
      min (L.doubles.length*L.zone.length) (2*L.doubles.length+2*L.zone.length)+otherCap := by
  have e := G.edgeCountIn_perm L.partition
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,G.edgeCountIn_append] at e
  have cut := Nat.le_min.mpr ⟨L.crossingProduct,L.crossing⟩
  have rim := GirthCycle_cut_edges C (by decide)
  have outer := L.rimCut
  have inD := L.doublesEdges
  omega

private def possibleMinimalOrder (n : Nat) : Prop :=
  n=29 ∨ n=30 ∨ (32≤n ∧ n≤41)

private instance (n : Nat) : Decidable (possibleMinimalOrder n) := by
  unfold possibleMinimalOrder
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem heptagon_remainder_table :
    ∀ n : Fin 42, possibleMinimalOrder n.val → ∀ w : Fin 24, ∀ z : Fin 17,
      w.val≤n.val-12 → z.val≤w.val →
      7*(densityMinDegree n.val-4)≤2*(n.val-12-w.val)+w.val →
      let d := n.val-12-w.val
      7+3*d+w.val+min (d*z.val) (2*d+2*z.val)+heptagonZoneCap w.val z.val <
        densityBound n.val+1-5-2*(n.val-5) := by decide +kernel

private theorem no_nonbipartite_pentagon_remainder_without_pentagon {G : Graph n}
    (n₀ : Nat) (order : possibleMinimalOrder n₀) (eq : n=n₀-5)
    (degree : ∀ v, densityMinDegree n₀-2≤G.degreeIn (List.finRange n) v)
    (dense : densityBound n₀+1-5-2*n≤G.edgeCount)
    (nt : ¬G.ContainsClique 3) (avoid : ¬ContainsC11 G) (independent : ¬G.HasIndependentSet 17)
    (biclique : ¬ContainsInducedK55 G) (nonbip : ¬G.Bipartite) (noFive : ¬G.HasCycleLength 5) : False := by
  have nUpper : n₀≤41 := by unfold possibleMinimalOrder at order; omega
  have md : 9≤densityMinDegree n₀ := by unfold densityMinDegree; split <;> (try split) <;> omega
  have mdEq : densityMinDegree n₀-4+2=densityMinDegree n₀-2 := by omega
  have minR (v : Fin n) : densityMinDegree n₀-4+2≤G.degreeIn (List.finRange n) v := mdEq ▸ degree v
  obtain ⟨g,⟨C⟩⟩ := G.shortestOddCycle_of_nonbipartite nonbip
  have large := C.length_ge_of_triangle_free nt
  have odd := C.odd
  have notFive : g≠5 := by rintro rfl; exact noFive ⟨C.cycle,C.injective,C.rim⟩
  have bound := C.degree_le_twice_order large minR
  have scale := Nat.mul_le_mul_right g (show 7≤densityMinDegree n₀-4+2 by omega)
  have candidates : g=7 ∨ g=9 := by omega
  rcases candidates with rfl | rfl
  · obtain ⟨L⟩ := heptagon_layers C nt avoid
    have sizes := L.partition.length_eq
    simp only [List.length_finRange,List.length_append,List.length_map] at sizes
    have rim := L.twiceCut (densityMinDegree n₀-4) minR
    have inW := heptagon_zone_cap C nt independent biclique L
    have e := heptagon_total_edge_cap C L inW
    have under := L.zoneDistinct.length_le_of_subset L.zoneSubset
    have zcap := independentList_le_sixteen independent L.zoneDistinct L.zoneStable
    have wcap : L.others.length≤23 := by omega
    have test := heptagon_remainder_table ⟨n₀,by omega⟩ order ⟨_,by omega⟩ ⟨_,by omega⟩
      (by change L.others.length≤n₀-12; omega) under
      (by change 7*(densityMinDegree n₀-4)≤2*(n₀-12-L.others.length)+L.others.length
          rw [show n₀-12-L.others.length=L.doubles.length by omega,Nat.mul_comm 7]; exact rim)
    change 7+3*(n₀-12-L.others.length)+L.others.length+
      min ((n₀-12-L.others.length)*L.zone.length) (2*(n₀-12-L.others.length)+2*L.zone.length)+
      heptagonZoneCap L.others.length L.zone.length<densityBound n₀+1-5-2*(n₀-5) at test
    rw [show n₀-12-L.others.length=L.doubles.length by omega,←eq] at test
    omega
  · exact no_nine_of_cut C avoid independent _ minR (by omega)


private theorem bipMarked_peel {G : Graph n} (A B : List (Fin n))
    (an : A.Nodup) (bn : B.Nodup) (disj : ∀ a∈A, ∀ b∈B, a≠b)
    (ne : A≠[]) (d : Nat) (degree : ∀ a∈A, d≤G.degreeIn B a)
    (noSix : ∀ a∈A, ∀ b∈A, ∀ P : G.SimplePath 6 a b,
      (∀ i, P.vertex i∈A++B) → False) :
    ∃ A' B' : List (Fin n), A'.Nodup ∧ B'.Nodup ∧ A'⊆A ∧ B'⊆B ∧
      A.length≤A'.length+3 ∧ B'.length+(d-2)≤B.length ∧
      ∀ a∈A', d≤G.degreeIn B' a := by
  classical
  let Fits (k : Nat) {x y : Fin n} (P : G.SimplePath (2*k) x y) :=
    ∀ i, if i.val%2=0 then P.vertex i∈A else P.vertex i∈B
  let Candidate (k : Nat) := k≤2 ∧ ∃ x y, ∃ P : G.SimplePath (2*k) x y, Fits k P
  have start : Candidate 0 := by
    obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil A ne
    refine ⟨by decide,a,a,Graph.SimplePath.single G a,?_⟩
    intro i
    have isZero : i.val=0 := by have := i.isLt; omega
    simpa [Graph.SimplePath.single,isZero] using ma
  obtain ⟨k,⟨small,x,y,P,fit⟩,maximal⟩ :=
    exists_maximal_nat_of_bound Candidate 2 ⟨0,start⟩ (fun _ h => h.1)
  have even (i : Fin (2*k+1)) (p : i.val%2=0) : P.vertex i∈A := by
    have h := fit i
    change (if i.val%2=0 then P.vertex i∈A else P.vertex i∈B) at h
    rwa [ite_eq_left p] at h
  have odd (i : Fin (2*k+1)) (p : i.val%2≠0) : P.vertex i∈B := by
    have h := fit i
    change (if i.val%2=0 then P.vertex i∈A else P.vertex i∈B) at h
    rwa [ite_eq_right p] at h
  have yA : y∈A := P.last ▸ even (Fin.last (2*k)) (by simp)
  let usedA := (List.finRange (k+1)).map fun i => P.vertex ⟨2*i.val,by have := i.isLt; omega⟩
  let usedB := (List.finRange k).map fun i => P.vertex ⟨2*i.val+1,by have := i.isLt; omega⟩
  have onA (i : Fin (2*k+1)) (a : P.vertex i∈A) : P.vertex i∈usedA := by
    have p : i.val%2=0 := by
      apply Classical.byContradiction
      intro h
      exact disj _ a _ (odd i h) rfl
    refine List.mem_map.mpr ⟨⟨i.val/2,by have := i.isLt; omega⟩,List.mem_finRange _,?_⟩
    apply congrArg P.vertex
    apply Fin.ext
    dsimp
    omega
  have onB (i : Fin (2*k+1)) (b : P.vertex i∈B) : P.vertex i∈usedB := by
    have p : i.val%2≠0 := fun eq => disj _ (even i eq) _ b rfl
    refine List.mem_map.mpr ⟨⟨i.val/2,by have := i.isLt; omega⟩,List.mem_finRange _,?_⟩
    apply congrArg P.vertex
    apply Fin.ext
    dsimp
    omega
  let removeA (a : Fin n) := decide (a∈usedA)
  let removeB (b : Fin n) := decide (G.Adj y b ∧ b∉usedB)
  let A' := A.filter fun a => !removeA a
  let B' := B.filter fun b => !removeB b
  have aSub : A'⊆A := fun _ h => (List.mem_filter.mp h).1
  have bSub : B'⊆B := fun _ h => (List.mem_filter.mp h).1
  have cardA : A.length≤A'.length+3 := by
    have len := (List.filter_append_perm removeA A).length_eq
    have cover : A.filter removeA ⊆ usedA := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
    have nd : (A.filter removeA).Nodup := an.filter _
    have cap := nd.length_le_of_subset cover
    have u : usedA.length=k+1 := by simp [usedA]
    rw [List.length_append] at len
    change (A.filter removeA).length+A'.length=A.length at len
    omega
  have cardB : B'.length+(d-2)≤B.length := by
    let close (v : Fin n) := decide (G.Adj y v)
    let nb := B.filter close
    have nbCard : d≤nb.length := by
      have dy := degree y yA
      rw [Graph.degreeIn,List.countP_eq_length_filter] at dy
      exact dy
    let yes (b : Fin n) := decide (b∈usedB)
    have narrow : nb.filter yes ⊆ usedB := by
      intro v hv
      have eq := (List.mem_filter.mp hv).2
      change decide (v∈usedB)=true at eq
      exact of_decide_eq_true eq
    have nd : (nb.filter yes).Nodup := (bn.filter _).filter _
    have cap := nd.length_le_of_subset narrow
    have u : usedB.length=k := by simp [usedB]
    have eq : nb.filter (fun b => !yes b) = B.filter removeB := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro v _
      by_cases adj : G.Adj y v <;> by_cases mem : v∈usedB <;> simp [yes,close,removeB,adj,mem]
    have p := (List.filter_append_perm yes nb).length_eq
    rw [List.length_append,eq] at p
    have q := (List.filter_append_perm removeB B).length_eq
    rw [List.length_append] at q
    change (B.filter removeB).length+B'.length=B.length at q
    omega
  refine ⟨A',B',an.filter _,bn.filter _,aSub,bSub,cardA,cardB,fun a ha => ?_⟩
  have degreeEq : G.degreeIn B a=G.degreeIn B' a := by
    apply degree_eq_filter (fun v => !removeB v)
    intro v hv av
    cases removed : removeB v with
    | false => simp
    | true =>
      exfalso
      obtain ⟨yv,notB⟩ := (of_decide_eq_true removed : G.Adj y v ∧ v∉usedB)
      have notA : a∉usedA := by
        have eq := (List.mem_filter.mp ha).2
        simpa [removeA] using eq
      let Q := P.snoc v (fun i e => notB (e ▸ onB i (e.symm ▸ hv))) yv
      have fresh (i : Fin (2*k+2)) : Q.vertex i≠a := by
        induction i using Fin.lastCases with
        | last => simpa [Q,Graph.SimplePath.snoc] using (disj a (aSub ha) v hv).symm
        | cast i =>
          simpa only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc] using
            (show P.vertex i≠a from fun same => notA (same ▸ onA i (same.symm ▸ aSub ha)))
      let R := Q.snoc a fresh (G.symmetric av)
      have extend : ∀ i : Fin (2*k+3),
          if i.val%2=0 then R.vertex i∈A else R.vertex i∈B := by
        intro i
        change Fin (2*k+3) at i
        change (if i.val%2=0 then R.vertex i∈A else R.vertex i∈B)
        induction i using Fin.lastCases with
        | last =>
          have eq : (Fin.last (2*k+2)).val%2=0 := by simp
          simpa [eq,R,Graph.SimplePath.snoc] using aSub ha
        | cast i =>
          simp only [R,Graph.SimplePath.snoc,Fin.lastCases_castSucc,Fin.val_castSucc]
          induction i using Fin.lastCases with
          | last =>
            have eq : (Fin.last (2*k+1)).val%2≠0 := by simp
            simpa [eq,Q,Graph.SimplePath.snoc] using hv
          | cast j => simpa only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc,Fin.val_castSucc] using fit j
      by_cases next : k+1≤2
      · have upper := maximal (k+1) (show Candidate (k+1) from ⟨next,x,a,R,extend⟩)
        omega
      have eq : k=2 := by omega
      subst k
      have xA : x∈A := P.first ▸ even 0 (by decide)
      apply noSix x xA a (aSub ha) R
      intro i
      have mem := extend i
      change (if i.val%2=0 then R.vertex i∈A else R.vertex i∈B) at mem
      split at mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem
  exact degreeEq ▸ degree a (aSub ha)

private theorem marked_le_six {G : Graph n} (A B : List (Fin n)) (an : A.Nodup) (bn : B.Nodup)
    (disj : ∀ a∈A, ∀ b∈B, a≠b) (bCap : B.length≤16)
    (degree : ∀ a∈A, 7≤G.degreeIn B a)
    (noSix : ∀ a∈A, ∀ b∈A, ∀ P : G.SimplePath 6 a b,
      (∀ i, P.vertex i∈A++B) → False) : A.length≤6 := by
  apply Nat.le_of_not_gt
  intro large
  have nonempty (xs : List (Fin n)) (pos : 0<xs.length) : xs≠[] := by rintro rfl; simp at pos
  obtain ⟨A₁,B₁,an₁,bn₁,a₁,b₁,cutA,cutB,deg₁⟩ :=
    bipMarked_peel A B an bn disj (nonempty A (by omega)) 7 degree noSix
  obtain ⟨A₂,B₂,_,_,_,_,cutA',cutB',deg₂⟩ :=
    bipMarked_peel A₁ B₁ an₁ bn₁ (fun a ha b hb => disj a (a₁ ha) b (b₁ hb))
      (nonempty A₁ (by omega)) 7 deg₁ (fun a ha b hb P loc =>
        noSix a (a₁ ha) b (a₁ hb) P (fun i =>
          (List.mem_append.mp (loc i)).elim (fun h => List.mem_append_left _ (a₁ h))
            (fun h => List.mem_append_right _ (b₁ h))))
  have nz : 0<A₂.length := by omega
  have cap := degreeIn_le_length G B₂ (A₂[0]'nz)
  have min := deg₂ _ (List.getElem_mem nz)
  omega


private theorem list_vertex_outside {α : Type} [DecidableEq α] {L : List α}
    (nd : L.Nodup) (F : List α) (count : F.length<L.length) : ∃ x∈L, x∉F := by
  apply Classical.byContradiction
  intro no
  have le := nd.length_le_of_subset (show L⊆F from fun v hv =>
    Classical.byContradiction (fun n => no ⟨v,hv,n⟩))
  omega

private theorem common_neighbours_lb {G : Graph n} (B : List (Fin n)) (x y : Fin n) :
    G.degreeIn B x+G.degreeIn B y ≤ B.length+
      (B.filter (fun v => by classical exact decide (G.Adj x v ∧ G.Adj y v))).length := by
  classical
  induction B with
  | nil => simp [Graph.degreeIn]
  | cons v B ih =>
    by_cases a : G.Adj x v <;> by_cases b : G.Adj y v
    all_goals
      simp only [Graph.degreeIn,List.countP_cons,List.filter_cons,List.length_cons,
        a,b,decide_true,decide_false,true_and,false_and,and_false,ite_true,ite_false,
        Bool.false_eq_true] at *
      omega

private theorem cut_row_bound (a b h : Fin 17) (aa : 3≤a.val) (hh : h.val≤3)
    (ha : h.val≤a.val) :
    h.val*b.val+(a.val-h.val)*(b.val-5) ≤ 3*b.val+(a.val-3)*(b.val-5) := by
  have t : ∀ a b h : Fin 17, 3≤a.val → h.val≤3 → h.val≤a.val →
    h.val*b.val+(a.val-h.val)*(b.val-5) ≤ 3*b.val+(a.val-3)*(b.val-5) := by decide +kernel
  exact t a b h aa hh ha

private theorem dense_cut_connects_by_six {G : Graph n} (A B : List (Fin n))
    (ndA : A.Nodup) (ndB : B.Nodup) (ne : ∀ x∈A, ∀ y∈B, x≠y)
    (aCap : A.length≤16) (bCap : B.length≤16) (aLo : 3≤A.length) (bLo : 11≤B.length)
    (degree : ∀ a∈A, 7≤G.degreeIn B a)
    (edgeFloor : 3*B.length+(A.length-3)*(B.length-5)<(A.map (G.degreeIn B)).sum)
    {x y : Fin n} (hx : x∈A) (hy : y∈A) (xy : x≠y) :
    ∃ P : G.SimplePath 6 x y, ∀ i, P.vertex i∈A++B := by
  classical
  let high (v : Fin n) := decide (B.length-4≤G.degreeIn B v)
  let U := A.filter high
  let V := A.filter fun v => !high v
  have many : 4≤U.length := by
    apply Nat.le_of_not_gt
    intro small
    change U.length<4 at small
    have len := (List.filter_append_perm high A).length_eq
    change (U++V).length=A.length at len
    simp only [List.length_append] at len
    have nd : U.length≤A.length := List.length_filter_le _ _
    have top : (U.map (G.degreeIn B)).sum≤B.length*U.length :=
      sum_bounded (fun _ _ => List.countP_le_length)
    have low : (V.map (G.degreeIn B)).sum≤(B.length-5)*V.length := by
      apply sum_bounded
      intro v mem
      have q := (List.mem_filter.mp mem).2
      simp [high] at q
      omega
    have ltU : U.length<17 := by omega
    have cap := cut_row_bound ⟨A.length,by omega⟩ ⟨B.length,by omega⟩
      ⟨U.length,ltU⟩ aLo (show U.length≤3 by omega) nd
    change U.length*B.length+(A.length-U.length)*(B.length-5)≤
      3*B.length+(A.length-3)*(B.length-5) at cap
    rw [show A.length-U.length=V.length by omega,Nat.mul_comm U.length B.length,
      Nat.mul_comm V.length (B.length-5)] at cap
    rw [sum_map_partition high] at edgeFloor
    change _<(U.map (G.degreeIn B)).sum+(V.map (G.degreeIn B)).sum at edgeFloor
    omega
  have ndU : U.Nodup := ndA.filter _
  obtain ⟨a,ua,avoidA⟩ := list_vertex_outside ndU [x,y] (by simp; omega)
  obtain ⟨b,ub,avoidB⟩ := list_vertex_outside ndU [x,y,a] (by simp; omega)
  have ha := (List.mem_filter.mp ua).1
  have hb := (List.mem_filter.mp ub).1
  have da : B.length-4≤G.degreeIn B a := of_decide_eq_true (List.mem_filter.mp ua).2
  have db : B.length-4≤G.degreeIn B b := of_decide_eq_true (List.mem_filter.mp ub).2
  have common (p q : Fin n) (F : List (Fin n)) (f : F.length≤2)
      (h : B.length+3≤G.degreeIn B p+G.degreeIn B q) :
      ∃ v∈B, G.Adj p v ∧ G.Adj q v ∧ v∉F := by
    let V := B.filter (fun v => decide (G.Adj p v ∧ G.Adj q v))
    have result := common_neighbours_lb (G:=G) B p q
    change _≤ B.length+V.length at result
    have enough : F.length<V.length := by omega
    have nodup : V.Nodup := ndB.filter _
    obtain ⟨v,mem,miss⟩ := list_vertex_outside nodup F enough
    obtain ⟨b,good⟩ := List.mem_filter.mp mem
    obtain ⟨p,q⟩ := of_decide_eq_true good
    exact ⟨v,b,p,q,miss⟩
  have dx := degree x hx
  have dy := degree y hy
  obtain ⟨s,hs,xs,as',_⟩ := common x a [] (by simp) (by omega)
  obtain ⟨t,ht,at',bt,ts⟩ := common a b [s] (by simp) (by omega)
  obtain ⟨u,hu,bu,yu,ut⟩ := common b y [s,t] (by simp) (by omega)
  have ax : a≠x := fun e => avoidA (by simp [e])
  have ay : a≠y := fun e => avoidA (by simp [e])
  have bx : b≠x := fun e => avoidB (by simp [e])
  have by' : b≠y := fun e => avoidB (by simp [e])
  have ba : b≠a := fun e => avoidB (by simp [e])
  have ts' : t≠s := fun e => ts (by simp [e])
  have us : u≠s := fun e => ut (by simp [e])
  have ut' : u≠t := fun e => ut (by simp [e])
  let nodes := [x,s,a,t,b,u,y]
  have nd : nodes.Nodup := by
    simp [nodes,xy,ax.symm,ay,bx.symm,by',ba.symm,ts'.symm,us.symm,ut'.symm,
      ne x hx s hs,ne x hx t ht,ne x hx u hu,ne a ha t ht,ne a ha u hu,ne b hb u hu,
      (ne a ha s hs).symm,(ne b hb s hs).symm,(ne y hy s hs).symm,
      (ne b hb t ht).symm,(ne y hy t ht).symm,(ne y hy u hu).symm]
  let label (i : Fin 7) := inList nodes i
  refine ⟨⟨label,inList_injective nodes nd,rfl,rfl,?_⟩,?_⟩
  · intro i
    rcases (show ∀ i : Fin 6, i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by decide) i with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact xs
    · exact G.symmetric as'
    · exact at'
    · exact G.symmetric bt
    · exact bu
    · exact G.symmetric yu
  · intro i
    change inList nodes i ∈ A++B
    have mem := inList_mem nodes i
    simp only [nodes,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e | e | e | e | e | e | e
    · exact e.symm ▸ List.mem_append_left _ hx
    · exact e.symm ▸ List.mem_append_right _ hs
    · exact e.symm ▸ List.mem_append_left _ ha
    · exact e.symm ▸ List.mem_append_right _ ht
    · exact e.symm ▸ List.mem_append_left _ hb
    · exact e.symm ▸ List.mem_append_right _ hu
    · exact e.symm ▸ List.mem_append_left _ hy

private theorem no_pentagon_six {G : Graph n} (C : G.ShortestOddCycle 5)
    (avoid : ¬ContainsC11 G) {x y : Fin n} (P : G.SimplePath 6 x y)
    (outer : ∀ i j, P.vertex i≠C.cycle j)
    (dx : 2≤G.neighbourCountOn C.cycle x) (dy : 2≤G.neighbourCountOn C.cycle y) : False := by
  obtain ⟨a,ha⟩ := double_mark_of_small_odd_cycle C (by decide)
    (fun j => P.first ▸ outer 0 j) dx
  obtain ⟨b,hb⟩ := double_mark_of_small_odd_cycle C (by decide)
    (fun j => P.last ▸ outer (Fin.last 6) j) dy
  exact (show ∀ a b : Fin 5, ¬MarkCompatible 5 6 a b by decide) a b
    (markCompatible_of_path C avoid P (by decide) outer ha hb)


private theorem bipartite_pentagon_table :
    ∀ n : Fin 42, possibleMinimalOrder n.val → ∀ a b : Fin 17,
      a.val+b.val=n.val-5 →
      densityBound n.val+1-5-(n.val-5)-12≤zarFiveCap a.val b.val →
      3≤a.val ∧ 11≤b.val ∧
      3*b.val+(a.val-3)*(b.val-5)<densityBound n.val+1-5-(n.val-5)-12 ∧
      zarFiveCap a.val b.val<densityBound n.val+1-5-(n.val-5)-2 := by decide +kernel

private theorem length_le_one_of_eq {α : Type} {L : List α}
    (nd : L.Nodup) (equal : ∀ x∈L, ∀ y∈L, x=y) : L.length≤1 := by
  cases L with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have e := equal x (by simp) y (by simp)
      exact ((List.nodup_cons.mp nd).1 (by simp [e])).elim

private theorem no_bipartite_pentagon_remainder {G : Graph n}
    (h : MinimalDensityCounterexample G) (order : possibleMinimalOrder n)
    (C : G.ShortestOddCycle 5) (out : List (Fin n)) (nd : out.Nodup)
    (fresh : ∀ x∈out, ∀ i, x≠C.cycle i)
    (split : (List.finRange n).Perm (out++(List.finRange 5).map C.cycle))
    (bip : (G.induced (inList out)).Bipartite) : False := by
  classical
  let rim := (List.finRange 5).map C.cycle
  let d (x : Fin n) := G.degreeIn rim x
  let tagged (x : Fin n) := decide (d x=2)
  let D := out.filter tagged
  have cont (x : Fin n) (mem : x∈out) : d x≤2 := by
    change G.degreeIn ((List.finRange 5).map C.cycle) x≤2
    rw [G.cycle_degree_eq_contacts]
    exact C.contacts_le_two (by decide) (fresh x mem)
  have size : out.length=n-5 := by
    have p := split.length_eq
    simp only [List.length_finRange,List.length_append,List.length_map] at p
    omega
  have minOut (x : Fin n) (hx : x∈out) : 7≤G.degreeIn out x := by
    have floor := h.degree_lower h.order_gt_twenty x
    have md : 9≤densityMinDegree n := by unfold densityMinDegree; split <;> (try split) <;> omega
    rw [show G.degreeIn (List.finRange n) x=G.degreeIn (out++rim) x from split.countP_eq _,
      G.degreeIn_append] at floor
    have ct := cont x hx
    change G.degreeIn rim x≤2 at ct
    omega
  have outer := contacts_sum_le_add_doubles (xs:=out) d cont
  change (out.map (G.degreeIn rim)).sum≤out.length+D.length at outer
  have within := GirthCycle_cut_edges C (by decide)
  change G.edgeCountIn rim≤5 at within
  have total := G.edgeCountIn_perm split
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at total
  change G.edgeCount=G.edgeCountIn out+G.edgeCountIn rim+(out.map (G.degreeIn rim)).sum at total
  have dense := h.dense
  have bottom : densityBound n+1-5-(n-5)-D.length≤G.edgeCountIn out := by omega
  obtain ⟨A,B,part,sA,sB⟩ := stableBipartition out bip
  obtain ⟨ndA,ndB,disj⟩ := List.nodup_append.mp (part.nodup_iff.mpr nd)
  have sizes : A.length+B.length=n-5 := by simpa only [List.length_append,size] using part.length_eq
  have aCap := independentList_le_sixteen h.restrictions.noIndependentSet ndA sA
  have bCap := independentList_le_sixteen h.restrictions.noIndependentSet ndB sB
  let A' := A.filter tagged
  let B' := B.filter tagged
  have dSize : A'.length+B'.length=D.length := by
    have e := (part.filter tagged).length_eq
    rw [List.filter_append,List.length_append] at e
    exact e
  have aSub : A⊆out := fun _ e => part.mem_iff.mp (List.mem_append_left _ e)
  have bSub : B⊆out := fun _ e => part.mem_iff.mp (List.mem_append_right _ e)
  have degree (X Y : List (Fin n)) (eq : (X++Y).Perm out)
      (sX : ∀ x∈X, ∀ y∈X, ¬G.Adj x y) : ∀ a∈X, 7≤G.degreeIn Y a := by
    intro x hx
    have p := minOut x (eq.mem_iff.mp (List.mem_append_left _ hx))
    rw [←show G.degreeIn (X++Y) x=G.degreeIn out x from eq.countP_eq _,
      G.degreeIn_append] at p
    have no : G.degreeIn X x=0 := List.countP_eq_zero.mpr (fun y hy e => sX x hx y hy (of_decide_eq_true e))
    rwa [no,Nat.zero_add] at p
  have da := degree A B part sA
  have db := degree B A (List.perm_append_comm.trans part) sB
  have noSix (X Y : List (Fin n)) (xSub : X⊆out) (ySub : Y⊆out)
      (a : Fin n) (ha : a∈X.filter tagged) (b : Fin n) (hb : b∈X.filter tagged)
      (P : G.SimplePath 6 a b) (loc : ∀ i, P.vertex i∈X++Y) : False := by
    have atLeast {v : Fin n} (mem : v∈X.filter tagged) : 2≤G.neighbourCountOn C.cycle v := by
      have e : G.degreeIn rim v=2 := of_decide_eq_true (List.mem_filter.mp mem).2
      change G.degreeIn ((List.finRange 5).map C.cycle) v=2 at e
      rw [G.cycle_degree_eq_contacts] at e
      omega
    exact no_pentagon_six C h.restrictions.noCycle P (fun i j =>
      fresh _ ((List.mem_append.mp (loc i)).elim (fun e => xSub e) (fun e => ySub e)) j)
      (atLeast ha) (atLeast hb)
  have aMark : A'⊆A := fun _ e => (List.mem_filter.mp e).1
  have bMark : B'⊆B := fun _ e => (List.mem_filter.mp e).1
  have maxA : A'.length≤6 := by
    apply marked_le_six A' B (ndA.filter _) ndB
      (fun a ha b hb => disj a (aMark ha) b hb) bCap (fun a ha => da a (aMark ha))
    intro a ha b hb P loc
    exact noSix A B aSub bSub a ha b hb P (fun i =>
      (List.mem_append.mp (loc i)).elim (fun e => List.mem_append_left _ (aMark e))
        (List.mem_append_right _))
  have maxB : B'.length≤6 := by
    apply marked_le_six B' A (ndB.filter _) ndA
      (fun b hb a ha => (disj a ha b (bMark hb)).symm) aCap (fun b hb => db b (bMark hb))
    intro a ha b hb P loc
    exact noSix B A bSub aSub a ha b hb P (fun i =>
      (List.mem_append.mp (loc i)).elim (fun e => List.mem_append_left _ (bMark e))
        (List.mem_append_right _))
  have count := G.edgeCountIn_eq_cross_sum A B sA sB
  rw [G.edgeCountIn_perm part] at count
  have cap := k55_cut_cap A B h.restrictions.noBiclique ndA ndB sA sB disj aCap bCap
  have floor : densityBound n+1-5-(n-5)-12≤G.edgeCountIn out := by omega
  have classify (a b : Nat) (aCap : a≤16) (bCap : b≤16) (size : a+b=n-5)
      (upper : G.edgeCountIn out≤zarFiveCap a b) :
      3≤a ∧ 11≤b ∧ 3*b+(a-3)*(b-5)<G.edgeCountIn out ∧
        zarFiveCap a b<densityBound n+1-5-(n-5)-2 := by
    have table := bipartite_pentagon_table ⟨n,by have := h.orderUpper; omega⟩ order
      ⟨a,by omega⟩ ⟨b,by omega⟩ size (Nat.le_trans floor upper)
    exact ⟨table.1,table.2.1,Nat.lt_of_lt_of_le table.2.2.1 floor,table.2.2.2⟩
  have classified := classify A.length B.length aCap bCap sizes (count.symm ▸ cap)
  have reverseCount : G.edgeCountIn out=(B.map (G.degreeIn A)).sum :=
    (cut_sum_comm G A B) ▸ count
  have reverseCap := k55_cut_cap B A h.restrictions.noBiclique ndB ndA sB sA
    (fun b hb a ha => (disj a ha b hb).symm) bCap aCap
  have classified' := classify B.length A.length bCap aCap (by omega) (reverseCount.symm ▸ reverseCap)
  have oneA : A'.length≤1 := by
    apply length_le_one_of_eq (ndA.filter _)
    intro a ha b hb
    apply Classical.byContradiction
    intro different
    obtain ⟨P,loc⟩ := dense_cut_connects_by_six A B ndA ndB disj aCap bCap
      classified.1 classified.2.1 da (count ▸ classified.2.2.1) (aMark ha) (aMark hb) different
    exact noSix A B aSub bSub a ha b hb P loc
  have oneB : B'.length≤1 := by
    apply length_le_one_of_eq (ndB.filter _)
    intro a ha b hb
    apply Classical.byContradiction
    intro different
    obtain ⟨P,loc⟩ := dense_cut_connects_by_six B A ndB ndA
      (fun b hb a ha => (disj a ha b hb).symm) bCap aCap
      classified'.1 classified'.2.1 db (reverseCount ▸ classified'.2.2.1) (bMark ha) (bMark hb) different
    exact noSix B A bSub aSub a ha b hb P loc
  have c := classified.2.2.2
  rw [count] at bottom
  omega

/-- The pentagon certificate forces two vertex-disjoint pentagons
in a triangle-free minimal counterexample, including orders 29 and 32. -/
theorem MinimalDensityCounterexample.triangleFree_has_disjoint_pentagons {G : Graph n}
    (h : MinimalDensityCounterexample G) (nt : ¬G.ContainsClique 3) :
    ∃ c d : Fin 5→Fin n, Function.Injective c ∧ (∀ i, G.Adj (c i) (c (cycleStep i 1))) ∧
      Function.Injective d ∧ (∀ i, G.Adj (d i) (d (cycleStep i 1))) ∧ ∀ i j, c i≠d j := by
  classical
  have five := h.triangleFree_has_pentagon nt
  obtain ⟨g,⟨C⟩⟩ := G.shortestOddCycle_of_nonbipartite h.not_bipartite
  have low := C.length_ge_of_triangle_free nt
  have high := C.shortest 5 (by decide) (by decide) five
  have e : g=5 := by omega
  subst g
  have order : possibleMinimalOrder n := h.remaining_order
  obtain ⟨out,nd,fresh,_,split,size⟩ := Graph.partition_around C.cycle C.injective
  let R := G.induced (inList out)
  by_cases bip : R.Bipartite
  · exact (no_bipartite_pentagon_remainder h order C out nd fresh split bip).elim
  have eq : out.length=n-5 := by omega
  have inj := inList_injective out nd
  have restriction := h.restrictions.induced (inList out) inj
  have oldDegree (v : Fin out.length) : densityMinDegree n-2≤R.degreeIn (List.finRange out.length) v := by
    have low := h.degree_lower h.order_gt_twenty (inList out v)
    have outV := inList_mem out v
    rw [show G.degreeIn (List.finRange n) (inList out v)=
      G.degreeIn (out++(List.finRange 5).map C.cycle) (inList out v) from split.countP_eq _,
      G.degreeIn_append,G.cycle_degree_eq_contacts] at low
    have rim := C.contacts_le_two (by decide) (fresh _ outV)
    change densityMinDegree n-2≤(G.induced (inList out)).degreeIn (List.finRange out.length) v
    have mapped : (List.finRange out.length).map (inList out)=out := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [inList]
    rw [G.degreeIn_induced,mapped]
    omega
  have dense : densityBound n+1-5-2*out.length≤R.edgeCount := by
    have cap := GirthCycle_cut_edges C (by decide)
    let rim := (List.finRange 5).map C.cycle
    have upper := sum_bounded (xs:=out) (w:=G.degreeIn rim) (cap:=2) (fun x hx => by
      change G.degreeIn ((List.finRange 5).map C.cycle) x≤2
      rw [G.cycle_degree_eq_contacts]
      exact C.contacts_le_two (by decide) (fresh x hx))
    have total := G.edgeCountIn_perm split
    rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at total
    change G.edgeCount=G.edgeCountIn out+G.edgeCountIn rim+(out.map (G.degreeIn rim)).sum at total
    change G.edgeCountIn rim≤5 at cap
    change _≤(G.induced (inList out)).edgeCount
    rw [edgeCountIn_induced_rem]
    have hd := h.dense
    omega
  have pent : R.HasCycleLength 5 := Classical.byContradiction (fun no =>
    no_nonbipartite_pentagon_remainder_without_pentagon n order eq oldDegree dense
      (induced_no_triangle inj nt) restriction.noCycle restriction.noIndependentSet restriction.noBiclique bip no)
  obtain ⟨d,di,dr⟩ := pent
  exact ⟨C.cycle,inList out∘d,C.injective,C.rim,inj.comp di,dr,
    fun i j => (fresh _ (inList_mem out (d j)) i).symm⟩


open PentagonPairProfiles

private def markWord (a b c d e : Bool) (i : Fin 5) : Bool :=
  if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e

private theorem legal_pentagon_mark :
    ∀ a b c d e : Bool,
      ((List.finRange 5).countP (markWord a b c d e))≤2 →
      ((List.finRange 5).all fun i => !(markWord a b c d e i &&
        markWord a b c d e (cycleStep i 1)))=true →
      ∃ p : Fin 11, ∀ i, markAt p i=markWord a b c d e i := by decide

private theorem pentagon_mark_exact {G : Graph n} (C : G.ShortestOddCycle 5)
    (nt : ¬G.ContainsClique 3) {x : Fin n} (fresh : ∀ j, x≠C.cycle j) :
    ∃ p : Fin 11, ∀ i, markAt p i=G.neighbourProfile C.cycle x i := by
  classical
  let f := G.neighbourProfile C.cycle x
  let w := markWord (f 0) (f 1) (f 2) (f 3) (f 4)
  have eq : w=f := by
    funext i
    rcases (show ∀ i : Fin 5, i=0∨i=1∨i=2∨i=3∨i=4 by decide) i with rfl|rfl|rfl|rfl|rfl <;> rfl
  have count := C.contacts_le_two (by decide) fresh
  rw [G.neighbourCountOn_eq_countP] at count
  have good : ((List.finRange 5).all fun i => !(f i && f (cycleStep i 1)))=true := by
    apply List.all_eq_true.mpr
    intro i _
    cases a : f i <;> cases b : f (cycleStep i 1) <;> try rfl
    exact (nt (triangle_of_three_edges (of_decide_eq_true a)
      (of_decide_eq_true b) (C.rim i))).elim
  obtain ⟨p,h⟩ := legal_pentagon_mark _ _ _ _ _ (eq.symm ▸ count) (eq.symm ▸ good)
  exact ⟨p,fun i => (h i).trans (congrFun eq i)⟩

private theorem mark_count_of_exact {G : Graph n} (c : Fin 5→Fin n) (x : Fin n) (p : Fin 11)
    (e : ∀ i, markAt p i=G.neighbourProfile c x i) : G.neighbourCountOn c x=weight p := by
  rw [G.neighbourCountOn_eq_countP,weight_eq_count]
  congr 1
  exact (funext e).symm

private def makeShortestPentagon {G : Graph n} (nt : ¬G.ContainsClique 3)
    (c : Fin 5→Fin n) (inj : Function.Injective c) (rim : ∀ i, G.Adj (c i) (c (cycleStep i 1))) :
    G.ShortestOddCycle 5 :=
  ⟨by decide,by decide,c,inj,rim,fun k low odd hc => by
    by_cases eq : k=3
    · subst k
      exact (nt (G.clique_three_of_cycle hc)).elim
    · omega⟩

private noncomputable def pentagonWeight {G : Graph n} (c d : Fin 5→Fin n) : Nat :=
  (((List.finRange 5).map c).map (G.degreeIn ((List.finRange 5).map d))).sum

private structure MaximalPentagonPair {G : Graph n} (C D : G.ShortestOddCycle 5) : Prop where
  disjoint : ∀ i j, C.cycle i≠D.cycle j
  maximal : ∀ (c d : Fin 5→Fin n), Function.Injective c → Function.Injective d →
    (∀ i, G.Adj (c i) (c (cycleStep i 1))) → (∀ i, G.Adj (d i) (d (cycleStep i 1))) →
    (∀ i j, c i≠d j) → pentagonWeight (G:=G) c d≤pentagonWeight (G:=G) C.cycle D.cycle

private theorem MaximalPentagonPair.swap {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : MaximalPentagonPair C D) : MaximalPentagonPair D C :=
  ⟨fun i j => (M.disjoint j i).symm,fun c d ci di cr dr dj => by
    have eq : pentagonWeight (G:=G) D.cycle C.cycle=pentagonWeight (G:=G) C.cycle D.cycle :=
      cut_sum_comm G _ _
    rw [eq]
    exact M.maximal c d ci di cr dr dj⟩

private theorem exists_maximal_pentagon_pair {G : Graph n} (nt : ¬G.ContainsClique 3)
    {c₀ d₀ : Fin 5→Fin n} (ci : Function.Injective c₀) (di : Function.Injective d₀)
    (cr : ∀ i, G.Adj (c₀ i) (c₀ (cycleStep i 1))) (dr : ∀ i, G.Adj (d₀ i) (d₀ (cycleStep i 1)))
    (disj : ∀ i j, c₀ i≠d₀ j) :
    ∃ C D : G.ShortestOddCycle 5, MaximalPentagonPair C D := by
  let P (w : Nat) := ∃ c d : Fin 5→Fin n, Function.Injective c ∧ Function.Injective d ∧
    (∀ i, G.Adj (c i) (c (cycleStep i 1))) ∧ (∀ i, G.Adj (d i) (d (cycleStep i 1))) ∧
    (∀ i j, c i≠d j) ∧ pentagonWeight (G:=G) c d=w
  have cap (c d : Fin 5→Fin n) : pentagonWeight (G:=G) c d≤25 := by
    exact sum_bounded (cap:=5) (xs:=(List.finRange 5).map c)
      (w:=G.degreeIn ((List.finRange 5).map d)) (fun _ _ => List.countP_le_length)
  have bound (w : Nat) : P w → w≤25 := by
    rintro ⟨c,d,_,_,_,_,_,rfl⟩
    exact cap c d
  obtain ⟨w,⟨c,d,ci,di,cr,dr,disj,wEq⟩,top⟩ :=
    exists_maximal_nat_of_bound P 25
      ⟨pentagonWeight (G:=G) c₀ d₀,⟨c₀,d₀,ci,di,cr,dr,disj,rfl⟩⟩ bound
  exact ⟨makeShortestPentagon nt c ci cr,makeShortestPentagon nt d di dr,
    ⟨disj,fun c' d' c'i d'i c'r d'r fresh => wEq ▸
      top _ ⟨c',d',c'i,d'i,c'r,d'r,fresh,rfl⟩⟩⟩

private theorem pair_profile_normalized {G : Graph n} (nt : ¬G.ContainsClique 3)
    {C D : G.ShortestOddCycle 5} (M : MaximalPentagonPair C D) :
    ∃ (j : Fin catalogue.size) (C' D' : G.ShortestOddCycle 5),
      MaximalPentagonPair C' D' ∧ ∀ i k, markAt (row catalogue[j].code i) k =
        G.neighbourProfile D'.cycle (C'.cycle i) k := by
  classical
  have marks (i : Fin 5) := pentagon_mark_exact D nt (M.disjoint i)
  let p (i : Fin 5) := Classical.choose (marks i)
  let q := encode p
  have exactRow (i k : Fin 5) : markAt (row q i) k=G.neighbourProfile D.cycle (C.cycle i) k := by
    rw [row_encode]
    exact Classical.choose_spec (marks i) k
  have validCut : valid q=true := by
    apply List.all_eq_true.mpr
    intro i _
    apply markDisjoint_checked
    apply List.all_eq_true.mpr
    intro j _
    cases ai : markAt (row q i) j <;> cases bj : markAt (row q (cycleStep i 1)) j <;> try rfl
    rw [exactRow] at ai bj
    exact (nt (triangle_of_three_edges (G.symmetric (of_decide_eq_true ai))
      (G.symmetric (of_decide_eq_true bj)) (C.rim i))).elim
  obtain ⟨j,a,b,eq⟩ := find_profile q (encode_lt p) validCut
  let c := C.cycle∘rimInv a
  let d := D.cycle∘rimIso b
  have preserved (cycle : G.ShortestOddCycle 5) (f : Fin 5→Fin 5)
      (allows : ∀ i k, rimEdge i k → rimEdge (f i) (f k)) :
      ∀ i, G.Adj (cycle.cycle (f i)) (cycle.cycle (f (cycleStep i 1))) := by
    intro i
    rcases allows i (cycleStep i 1) (Or.inl rfl) with e | e
    · exact e ▸ cycle.rim (f i)
    · exact G.symmetric (e ▸ cycle.rim (f (cycleStep i 1)))
  have cr := preserved C (rimInv a) (fun i k e => by
    have t := (rimIso_adj_iff a (rimInv a i) (rimInv a k)).1
    simp only [rimIso_inv] at t
    exact t e)
  have dr := preserved D (rimIso b) (fun i k => (rimIso_adj_iff b i k).2)
  have sameRim (cycle : Fin 5→Fin n) (f : Fin 5→Fin 5) (fi : Function.Injective f)
      (onto : ∀ i, ∃ k, f k=i) :
      ((List.finRange 5).map (cycle∘f)).Perm ((List.finRange 5).map cycle) := by
    rw [←List.map_map]
    apply List.Perm.map
    have nd : ((List.finRange 5).map f).Nodup := by
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange 5).imp (fun ne eq => ne (fi eq))
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    constructor
    · intro _
      exact List.mem_finRange x
    · intro _
      obtain ⟨i,e⟩ := onto x
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩
  have permC := sameRim C.cycle (rimInv a) (rimInv_injective a) (fun i => ⟨rimIso a i,rimInv_iso a i⟩)
  have permD := sameRim D.cycle (rimIso b) (rimIso_injective b) (fun i => ⟨rimInv b i,rimIso_inv b i⟩)
  have weights : pentagonWeight (G:=G) c d=pentagonWeight (G:=G) C.cycle D.cycle := by
    unfold pentagonWeight
    rw [(permC.map _).sum_nat]
    congr 1
    apply List.map_congr_left
    intro x _
    exact permD.countP_eq _
  refine ⟨j,makeShortestPentagon nt c (C.injective.comp (rimInv_injective a)) cr,
    makeShortestPentagon nt d (D.injective.comp (rimIso_injective b)) dr,
    ⟨fun i k => M.disjoint (rimInv a i) (rimIso b k),?_⟩,?_⟩
  · intro u v ui vi ur vr fresh
    change _≤pentagonWeight (G:=G) c d
    rw [weights]
    exact M.maximal u v ui vi ur vr fresh
  · intro i k
    have original := exactRow (rimInv a i) (rimIso b k)
    rw [eq,orbitCode,row_encode,rimIso_inv,markImage_at] at original
    exact original

private def pairLabels {n : Nat} (a b : Fin 5→Fin n) : Fin 10→Fin n :=
  Fin.addCases (m:=5) (n:=5) (motive:=fun _ => Fin n) a b

private theorem pairLabels_injective {a b : Fin 5→Fin n}
    (ai : Function.Injective a) (bi : Function.Injective b) (disj : ∀ i j, a i≠b j) :
    Function.Injective (pairLabels a b) := by
  intro i j
  change Fin (5+5) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [pairLabels,Fin.addCases_left,Fin.addCases_right]
  · exact fun e => congrArg _ (ai e)
  · exact fun e => (disj _ _ e).elim
  · exact fun e => (disj _ _ e.symm).elim
  · exact fun e => congrArg _ (bi e)

private theorem pair_edge_preserved {G : Graph n} {a b : Fin 5→Fin n} {q : Nat}
    (ra : ∀ i, G.Adj (a i) (a (cycleStep i 1))) (rb : ∀ i, G.Adj (b i) (b (cycleStep i 1)))
    (exactRow : ∀ i j, markAt (row q i) j=G.neighbourProfile b (a i) j) :
    ∀ i j, coreEdge q i j=true → G.Adj (pairLabels a b i) (pairLabels a b j) := by
  classical
  intro i j
  change Fin (5+5) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [coreEdge,pairLabels,Fin.addCases_left,Fin.addCases_right]
  · intro e
    rcases of_decide_eq_true e with h | h
    · exact h ▸ ra _
    · exact G.symmetric (h ▸ ra _)
  · intro e
    rw [exactRow] at e
    exact of_decide_eq_true e
  · intro e
    rw [exactRow] at e
    exact G.symmetric (of_decide_eq_true e)
  · intro e
    rcases of_decide_eq_true e with h | h
    · exact h ▸ rb _
    · exact G.symmetric (h ▸ rb _)


private theorem double_mark_index :
    ∀ (p : Fin 11), weight p=2 →
      let m : Fin 5 := ⟨(p.val-6)%5,by omega⟩
      markAt p (cycleStep m 1)=true ∧ markAt p (cycleStep m 4)=true := by decide

private theorem update_sum_row {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    {a : α} (mem : a∈xs) (f : α→Nat) (b : Nat) :
    (xs.map fun i => if i=a then b else f i).sum+f a=(xs.map f).sum+b := by
  have eq := List.perm_cons_erase mem
  rw [(eq.map f).sum_nat,(eq.map fun i => if i=a then b else f i).sum_nat]
  have rest : (xs.erase a).map (fun i => if i=a then b else f i)=(xs.erase a).map f := by
    apply List.map_congr_left
    intro i hi
    have e : i≠a := fun same => (List.Nodup.not_mem_erase nd) (same ▸ hi)
    simp [e]
  simp [rest]
  omega

private theorem MaximalPentagonPair.swap_bound {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : MaximalPentagonPair C D) {x : Fin n}
    (xC : ∀ i, x≠C.cycle i) (xD : ∀ i, x≠D.cycle i) (m : Fin 5) (double : DoubleMark C x m) :
    G.neighbourCountOn D.cycle x ≤ G.neighbourCountOn D.cycle (C.cycle m) := by
  classical
  let c (i : Fin 5) := if i=m then x else C.cycle i
  have ci : Function.Injective c := by
    intro i j e
    by_cases im : i=m <;> by_cases jm : j=m
    · exact im.trans jm.symm
    · exact (xC j (by simpa [c,im,jm] using e)).elim
    · exact (xC i (by simpa [c,im,jm] using e.symm)).elim
    · exact C.injective (by simpa [c,im,jm] using e)
  have rim (i : Fin 5) : G.Adj (c i) (c (cycleStep i 1)) := by
    have check : ∀ i : Fin 5, cycleStep i 1≠i := by decide
    by_cases im : i=m
    · have ne' : cycleStep m 1≠m := check m
      simpa [c,im,ne'] using double.1
    · by_cases nextM : cycleStep i 1=m
      · have r : i=cycleStep m 4 := (show ∀ i m : Fin 5, cycleStep i 1=m →
            i=cycleStep m 4 by decide) i m nextM
        unfold c
        rw [ite_eq_right im,ite_eq_left nextM,r]
        exact G.symmetric double.2
      · simpa [c,im,nextM] using C.rim i
  have fresh (i j : Fin 5) : c i≠D.cycle j := by
    by_cases im : i=m
    · simpa [c,im] using xD j
    · simpa [c,im] using M.disjoint i j
  let f (i : Fin 5) := G.neighbourCountOn D.cycle (C.cycle i)
  have top := M.maximal c D.cycle ci D.injective rim D.rim fresh
  have balance := update_sum_row (List.finRange 5) (List.nodup_finRange 5)
    (List.mem_finRange m) f (G.neighbourCountOn D.cycle x)
  have count (v : Fin 5→Fin n) :
      pentagonWeight (G:=G) v D.cycle =
        ((List.finRange 5).map fun i => G.neighbourCountOn D.cycle (v i)).sum := by
    unfold pentagonWeight
    rw [List.map_map]
    rfl
  rw [count,count] at top
  have replaced : ((List.finRange 5).map fun i => G.neighbourCountOn D.cycle (c i)).sum =
      ((List.finRange 5).map fun i => if i=m then G.neighbourCountOn D.cycle x else f i).sum := by
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases e : i=m <;> simp [c,e,f]
  rw [replaced] at top
  change _≤((List.finRange 5).map f).sum at top
  change G.neighbourCountOn D.cycle x≤f m
  omega

private structure PentagonAttachment {G : Graph n} (C D : G.ShortestOddCycle 5)
    (q : Nat) (x : Fin n) where
  mark : Mark
  exactLeft : ∀ i, markAt mark.1 i=G.neighbourProfile C.cycle x i
  exactRight : ∀ i, markAt mark.2 i=G.neighbourProfile D.cycle x i
  allowed : mark∈marks q

private theorem PentagonAttachment.edges {G : Graph n} {C D : G.ShortestOddCycle 5}
    {q : Nat} {x : Fin n} (p : PentagonAttachment C D q x) :
    ∀ i, attach p.mark i=true → G.Adj x (pairLabels C.cycle D.cycle i) := by
  classical
  intro i
  change Fin (5+5) at i
  induction i using Fin.addCases <;>
    simp only [attach,pairLabels,Fin.addCases_left,Fin.addCases_right]
  · intro e
    rw [p.exactLeft] at e
    exact of_decide_eq_true e
  · intro e
    rw [p.exactRight] at e
    exact of_decide_eq_true e

private theorem PentagonAttachment.degree {G : Graph n} {C D : G.ShortestOddCycle 5}
    {q : Nat} {x : Fin n} (p : PentagonAttachment C D q x) :
    G.degreeIn (((List.finRange 5).map C.cycle)++((List.finRange 5).map D.cycle)) x=total p.mark := by
  rw [G.degreeIn_append,G.cycle_degree_eq_contacts,G.cycle_degree_eq_contacts,
    mark_count_of_exact _ _ _ p.exactLeft,mark_count_of_exact _ _ _ p.exactRight]
  rfl

private theorem pair_fresh {G : Graph n} {C D : G.ShortestOddCycle 5}
    {x : Fin n} (xC : ∀ i, x≠C.cycle i) (xD : ∀ i, x≠D.cycle i) :
    ∀ i, x≠pairLabels C.cycle D.cycle i := by
  intro i
  change Fin (5+5) at i
  induction i using Fin.addCases
  · simpa only [pairLabels,Fin.addCases_left] using xC _
  · simpa only [pairLabels,Fin.addCases_right] using xD _

private theorem pentagonAttachment_exists {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : MaximalPentagonPair C D) (nt : ¬G.ContainsClique 3) (avoid : ¬ContainsC11 G)
    {q : Nat} (exactRow : ∀ i j, markAt (row q i) j=G.neighbourProfile D.cycle (C.cycle i) j)
    {x : Fin n} (xC : ∀ i, x≠C.cycle i) (xD : ∀ i, x≠D.cycle i) :
    Nonempty (PentagonAttachment C D q x) := by
  classical
  obtain ⟨l,le⟩ := pentagon_mark_exact C nt xC
  obtain ⟨r,re⟩ := pentagon_mark_exact D nt xD
  let p : Mark := (l,r)
  have left (m : Fin 5) : G.neighbourCountOn D.cycle (C.cycle m)=weight (row q m) :=
    mark_count_of_exact _ _ _ (exactRow m)
  have right (m : Fin 5) : G.neighbourCountOn C.cycle (D.cycle m)=
      (List.finRange 5).countP (fun i => markAt (row q i) m) := by
    rw [G.neighbourCountOn_eq_countP]
    congr 1
    funext i
    rw [exactRow]
    unfold Graph.neighbourProfile
    by_cases adj : G.Adj (D.cycle m) (C.cycle i)
    · simp [adj,G.symmetric adj]
    · have rev : ¬G.Adj (C.cycle i) (D.cycle m) := fun e => adj (G.symmetric e)
      simp [adj,rev]
  have exactHalf {E : G.ShortestOddCycle 5} {k : Fin 11}
      (e : ∀ i, markAt k i=G.neighbourProfile E.cycle x i) (w : weight k=2) :
      DoubleMark E x ⟨(k.val-6)%5,by omega⟩ := by
    have pattern := double_mark_index k w
    dsimp only at pattern
    constructor
    · apply of_decide_eq_true
      change G.neighbourProfile E.cycle x _=true
      rw [←e]
      exact pattern.1
    · apply of_decide_eq_true
      change G.neighbourProfile E.cycle x _=true
      rw [←e]
      exact pattern.2
  have capL : (weight l != 2 || decide (weight r≤weight (row q ⟨(l.val-6)%5,by omega⟩)))=true := by
    by_cases w : weight l=2
    · have e := M.swap_bound xC xD _ (exactHalf le w)
      rw [left,mark_count_of_exact _ _ _ re] at e
      simp [w,e]
    · simp [w]
  have capR : (weight r != 2 || decide (weight l≤(List.finRange 5).countP
      (fun i => markAt (row q i) ⟨(r.val-6)%5,by omega⟩)))=true := by
    by_cases w : weight r=2
    · have e := M.swap.swap_bound xD xC _ (exactHalf re w)
      rw [right,mark_count_of_exact _ _ _ le] at e
      simp [w,e]
    · simp [w]
  let F := pairLabels C.cycle D.cycle
  have inj := pairLabels_injective C.injective D.injective M.disjoint
  have keep := pair_edge_preserved C.rim D.rim exactRow
  have att : ∀ i, attach p i=true → G.Adj x (F i) := by
    intro i
    change Fin (5+5) at i
    induction i using Fin.addCases <;>
      simp only [attach,p,F,pairLabels,Fin.addCases_left,Fin.addCases_right]
    · intro hit
      rw [le] at hit
      exact of_decide_eq_true hit
    · intro hit
      rw [re] at hit
      exact of_decide_eq_true hit
  have noConn (k : Nat) (pos : 0<k) (no : ¬G.HasCycleLength (0+2+k)) :
      markedConnection (coreEdge q) (attach p) (attach p) k=false := by
    cases check : markedConnection (coreEdge q) (attach p) (attach p) k
    · rfl
    · exact (no (G.has_cycle_of_marked_connection_and_exterior F inj keep
          (Graph.SimplePath.single G x) (fun i j => by
            have eq : i=0 := Fin.ext (by have := i.isLt; omega)
            subst i
            exact pair_fresh xC xD j)
          (attach p) (attach p) att att pos check)).elim
  have no1 := noConn 1 (by decide) (fun c => nt (G.clique_three_of_cycle c))
  have no9 := noConn 9 (by decide) avoid
  have mem : p∈marks q := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨l,List.mem_finRange l,List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩⟩,?_⟩
    simp only [admitted,p,capL,capR]
    change (true && true && !(markedConnection (coreEdge q) (attach p) (attach p) 1) &&
      !(markedConnection (coreEdge q) (attach p) (attach p) 9)) = true
    rw [no1,no9]
    rfl
  exact ⟨⟨p,le,re,mem⟩⟩


private theorem checked_attach_cap {s : Profile} (ok : check s=true) {p : Mark} (mem : p∈marks s.code) :
    total p≤s.maxAttach := by
  have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact of_decide_eq_true (List.all_eq_true.mp good p mem)

private theorem checked_block {s : Profile} (ok : check s=true) {p q : Mark}
    (hp : p∈highMarks s.code) (hq : q∈highMarks s.code) (i : Fin 4)
    (flag : s.forbidden.testBit i.val=true) : blocked s.code p q (i.val+1)=true := by
  have lengths := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have test := List.all_eq_true.mp lengths i.val (List.mem_range.mpr i.isLt)
  simp only [flag,Bool.not_true,Bool.false_or] at test
  exact List.all_eq_true.mp (List.all_eq_true.mp test p hp) q hq

private theorem checked_bridge {s : Profile} (ok : check s=true) (b : crossEdges s.code=1) :
    (∀ p∈highMarks s.code, ∀ q∈highMarks s.code, orientation p=orientation q →
      blocked s.code p q 1=true ∧ blocked s.code p q 4=true) ∧
    (∀ p∈highMarks s.code, ∀ q∈highMarks s.code, ∀ r∈highMarks s.code,
      orientation p=orientation q → orientation p≠orientation r →
      PentagonPairProfiles.tableHasCycle (mixingEdge s.code p q r) 11=true) := by
  have good := (Bool.and_eq_true_iff.mp ok).2
  simp only [b, bne_self_eq_false,Bool.false_or] at good
  obtain ⟨paths,cycles⟩ := Bool.and_eq_true_iff.mp good
  constructor
  · intro p hp q hq same
    have e := List.all_eq_true.mp (List.all_eq_true.mp paths p hp) q hq
    simpa [same, Bool.and_eq_true_iff] using e
  · intro p hp q hq r hr same different
    have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cycles p hp) q hq) r hr
    have diff : orientation q≠orientation r := fun d => different (same.trans d)
    simpa [same,different,diff] using e

private theorem no_exterior_path_of_blocked {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : MaximalPentagonPair C D) (nt : ¬G.ContainsClique 3) (avoid : ¬ContainsC11 G)
    {q : Nat} (exactRow : ∀ i j, markAt (row q i) j=G.neighbourProfile D.cycle (C.cycle i) j)
    {x y : Fin n} (px : PentagonAttachment C D q x) (py : PentagonAttachment C D q y)
    {d : Nat} (dp : 0<d) (dhi : d≤4) (P : G.SimplePath d x y)
    (fresh : ∀ i j, P.vertex i≠pairLabels C.cycle D.cycle j)
    (test : blocked q px.mark py.mark d=true) : False := by
  classical
  let f := pairLabels C.cycle D.cycle
  have inj := pairLabels_injective C.injective D.injective M.disjoint
  have preserve := pair_edge_preserved C.rim D.rim exactRow
  rcases Bool.or_eq_true_iff.mp test with tri | c
  · obtain ⟨d1,marked⟩ := Bool.and_eq_true_iff.mp tri
    have eq : d=1 := of_decide_eq_true d1
    subst d
    obtain ⟨i,_,both⟩ := List.any_eq_true.mp marked
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
    have rr : attach py.mark i=true := (Bool.and_eq_true_iff.mp right).2
    have xy := P.consecutive 0
    rw [show P.vertex ((0 : Fin 1).castSucc)=x from P.first,
      show P.vertex ((0 : Fin 1).succ)=y from P.last] at xy
    exact nt (triangle_of_three_edges (px.edges i left) xy (G.symmetric (py.edges i rr)))
  · have cycle := G.has_cycle_of_marked_connection_and_exterior f inj preserve P fresh
      (attach px.mark) (attach py.mark) px.edges py.edges (show 0<9-d by omega) c
    rw [show d+2+(9-d)=11 by omega] at cycle
    exact avoid cycle

private theorem no_exterior_triple_of_mixed {G : Graph n} {C D : G.ShortestOddCycle 5}
    (M : MaximalPentagonPair C D) (avoid : ¬ContainsC11 G)
    {q : Nat} (exactRow : ∀ i j, markAt (row q i) j=G.neighbourProfile D.cycle (C.cycle i) j)
    {x y z : Fin n} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (px : PentagonAttachment C D q x) (py : PentagonAttachment C D q y) (pz : PentagonAttachment C D q z)
    (freshX : ∀ i, x≠pairLabels C.cycle D.cycle i)
    (freshY : ∀ i, y≠pairLabels C.cycle D.cycle i)
    (freshZ : ∀ i, z≠pairLabels C.cycle D.cycle i)
    (test : PentagonPairProfiles.tableHasCycle (mixingEdge q px.mark py.mark pz.mark) 11=true) : False := by
  classical
  let f := pairLabels C.cycle D.cycle
  let t (i : Fin 3) := if i=0 then x else if i=1 then y else z
  let v := Fin.addCases (m:=10) (n:=3) (motive:=fun _ => Fin n) f t
  have ndT : Function.Injective t := by
    intro i j e
    have s : ∀ i : Fin 3, i=0∨i=1∨i=2 := by decide
    rcases s i with rfl|rfl|rfl <;> rcases s j with rfl|rfl|rfl <;>
      simp [t,xy,xz,yz,xy.symm,xz.symm,yz.symm] at e ⊢
  have separate (i : Fin 10) (j : Fin 3) : f i≠t j := by
    rcases (show ∀ j : Fin 3, j=0∨j=1∨j=2 by decide) j with rfl|rfl|rfl
    · exact (freshX i).symm
    · exact (freshY i).symm
    · exact (freshZ i).symm
  have inj := pairLabels_injective C.injective D.injective M.disjoint
  have vi : Function.Injective v := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [v,Fin.addCases_left,Fin.addCases_right]
    · exact fun e => congrArg _ (inj e)
    · exact fun e => (separate _ _ e).elim
    · exact fun e => (separate _ _ e.symm).elim
    · exact fun e => congrArg _ (ndT e)
  have matchEdge (i : Fin 3) (j : Fin 10)
      (p : attach (if i=0 then px.mark else if i=1 then py.mark else pz.mark) j=true) :
      G.Adj (t i) (f j) := by
    rcases (show ∀ i : Fin 3, i=0∨i=1∨i=2 by decide) i with rfl|rfl|rfl
    · exact px.edges _ p
    · exact py.edges _ p
    · exact pz.edges _ p
  have keeps (i j : Fin 13) (e : mixingEdge q px.mark py.mark pz.mark i j=true) : G.Adj (v i) (v j) := by
    change Fin (10+3) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [mixingEdge,v,Fin.addCases_left,Fin.addCases_right] at e ⊢
    · exact pair_edge_preserved C.rim D.rim exactRow _ _ e
    · exact G.symmetric (matchEdge _ _ e)
    · exact matchEdge _ _ e
    · contradiction
  exact avoid (PentagonPairProfiles.tableHasCycle_sound v vi keeps (by decide) test)


private def NoExteriorPath {G : Graph n} (D R : List (Fin n)) (d : Nat) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ P : G.SimplePath d x y, (∀ i, P.vertex i∈R) → False

private theorem noPath_stable {G : Graph n} {D R : List (Fin n)} (sub : D⊆R)
    (no : NoExteriorPath (G:=G) D R 1) : ∀ x∈D, ∀ y∈D, ¬G.Adj x y := by
  intro x hx y hy e
  apply no x hx y hy (Graph.SimplePath.one e)
  intro i
  rcases (show ∀ i : Fin 2, i=0∨i=1 by decide) i with rfl|rfl
  · exact sub hx
  · exact sub hy

private theorem noPath_two_degree {G : Graph n} {D R : List (Fin n)} (nd : D.Nodup)
    (sub : D⊆R) (no : NoExteriorPath (G:=G) D R 2) (v : Fin n) (hv : v∈R) :
    G.degreeIn D v≤1 := by
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨x,hx,vx,_⟩ := G.neighbour_outside_given_list nd [] (x:=v) (by simpa using (show 0<G.degreeIn D v by omega))
  obtain ⟨y,hy,vy,yx⟩ := G.neighbour_outside_given_list nd [x] (x:=v) (by simpa using e)
  have ne : x≠y := by simpa [eq_comm] using yx
  obtain ⟨p,mem⟩ := small_path_two (G.symmetric vx) vy ne
  apply no x hx y hy p
  intro i
  have eq := mem i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at eq
  rcases eq with e | e | e
  · exact e.symm ▸ sub hx
  · exact e.symm ▸ hv
  · exact e.symm ▸ sub hy

private theorem noPath_four_cross {G : Graph n} {D W R : List (Fin n)} (ndD : D.Nodup) (ndW : W.Nodup)
    (dSub : D⊆R) (wSub : W⊆R) (sep : ∀ x∈D, ∀ y∈W, x≠y)
    (no : NoExteriorPath (G:=G) D R 4) :
    (D.map (G.degreeIn W)).sum ≤ D.length+2*W.length := by
  classical
  let high (v : Fin n) := decide (3≤G.degreeIn D v)
  let A := W.filter high
  let B := W.filter fun v => !high v
  have capA (v : Fin n) (hv : v∈D) : G.degreeIn A v≤1 := by
    apply Nat.le_of_not_gt
    intro e
    obtain ⟨a,ha,va,_⟩ := G.neighbour_outside_given_list (ndW.filter high) [] (x:=v) (by simpa using (show 0<G.degreeIn A v by omega))
    obtain ⟨b,hb,vb,ba⟩ := G.neighbour_outside_given_list (ndW.filter high) [a] (x:=v) (by simpa using e)
    have aW := (List.mem_filter.mp ha).1
    have bW := (List.mem_filter.mp hb).1
    have da : 3≤G.degreeIn D a := of_decide_eq_true (List.mem_filter.mp ha).2
    have db : 3≤G.degreeIn D b := of_decide_eq_true (List.mem_filter.mp hb).2
    obtain ⟨x,hx,ax,xv⟩ := G.neighbour_outside_given_list ndD [v] (x:=a) (by simp; omega)
    obtain ⟨y,hy,by',yx⟩ := G.neighbour_outside_given_list ndD [v,x] (x:=b) (by simp; omega)
    obtain ⟨P,loc⟩ := G.path_four_of_alternating_edges
      (fun eq => yx (by simp [eq])) (by simpa using xv) (fun eq => yx (by simp [eq]))
      (by simpa [eq_comm] using ba) (sep x hx b bW) (sep y hy a aW)
      (G.symmetric ax) va vb (G.symmetric by')
    apply no x hx y hy P
    intro i
    have m := loc i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with e|e|e|e|e
    · exact e.symm ▸ dSub hx
    · exact e.symm ▸ wSub aW
    · exact e.symm ▸ dSub hv
    · exact e.symm ▸ wSub bW
    · exact e.symm ▸ dSub hy
  have capB (v : Fin n) (hv : v∈B) : G.degreeIn D v≤2 := by
    have e := (List.mem_filter.mp hv).2
    simp [high] at e
    omega
  rw [cut_sum_comm G D W,sum_map_partition high,cut_sum_comm G A D]
  change (D.map (G.degreeIn A)).sum+(B.map (G.degreeIn D)).sum≤_
  have first := sum_bounded (cap:=1) capA
  have second := sum_bounded (cap:=2) capB
  have len : B.length≤W.length := List.length_filter_le _ _
  omega

private theorem noPath_four_edge_cap {G : Graph n} (D : List (Fin n)) (nd : D.Nodup)
    (no : NoExteriorPath (G:=G) D D 4) : G.edgeCountIn D≤3*D.length := by
  induction inner : D.length using Nat.strongRecOn generalizing D with
  | ind l ih =>
    classical
    by_cases empty : D=[]
    · simp [empty,Graph.edgeCountIn]
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil D empty
    let candidate (d : Nat) := d≤3 ∧ ∃ (x y : Fin n) (P : G.SimplePath d x y), ∀ i, P.vertex i∈D
    have start : candidate 0 := ⟨by omega,v,v,Graph.SimplePath.single G v,fun _ => hv⟩
    obtain ⟨d,⟨small,x,y,P,inD⟩,maximal⟩ :=
      exists_maximal_nat_of_bound candidate 3 ⟨0,start⟩ (fun _ e => e.1)
    have yD : y∈D := P.last ▸ inD (Fin.last d)
    have xD : x∈D := P.first ▸ inD 0
    have subset : (D.filter fun z => decide (G.Adj y z))⊆P.vertexList := by
      intro z hz
      obtain ⟨zD,adj⟩ := List.mem_filter.mp hz
      apply Classical.byContradiction
      intro absent
      let Q := P.snoc z (fun i eq => absent ((P.mem_vertexList z).mpr ⟨i,eq⟩)) (of_decide_eq_true adj)
      have cover (i : Fin (d+2)) : Q.vertex i∈D := by
        induction i using Fin.lastCases with
        | last => simpa [Q,Graph.SimplePath.snoc] using zD
        | cast i => simpa only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc] using inD i
      by_cases len : d+1≤3
      · have := maximal (d+1) ⟨len,x,z,Q,cover⟩
        omega
      have eq : d=3 := by omega
      subst d
      exact no x xD z zD Q cover
    have degree : G.degreeIn D y≤3 := by
      let adj := D.filter (fun z => decide (G.Adj y z))
      have eq : G.degreeIn adj y=G.degreeIn D y := by
        unfold Graph.degreeIn
        simp only [List.countP_eq_length_filter]
        rw [List.filter_eq_self.mpr (fun v hv => (List.mem_filter.mp hv).2)]
      have bound := G.degreeIn_le_of_subset (nd.filter _) subset y
      rw [eq] at bound
      have cap := G.degreeIn_le_pred_length ((P.mem_vertexList y).mpr ⟨Fin.last d,P.last⟩)
      have plen : P.vertexList.length=d+1 := by simp [Graph.SimplePath.vertexList]
      omega
    have perm := List.perm_cons_erase yD
    let U := D.erase y
    have sub : U⊆D := fun _ h => List.mem_of_mem_erase h
    have nud := List.nodup_cons.mp (perm.nodup_iff.mp nd)
    have ul : U.length<l := by
      have eq := perm.length_eq
      change D.length=U.length+1 at eq
      omega
    have bound := ih U.length ul U nud.2 (fun a ha b hb P loc =>
      no a (sub ha) b (sub hb) P (fun i => sub (loc i))) rfl
    have count := G.edgeCountIn_perm perm
    have cut : G.degreeIn U y≤G.degreeIn D y := by
      have eq : G.degreeIn D y=G.degreeIn (y::U) y := perm.countP_eq _
      rw [eq,show y::U=[y]++U from rfl,G.degreeIn_append]
      omega
    change G.edgeCountIn D=G.edgeCountIn ([y]++U) at count
    rw [G.edgeCountIn_append,stable_edgeCountIn [y] (by
        intro x hx z hz
        have a : x=y := by simpa using hx
        have b : z=y := by simpa using hz
        subst x; subst z
        exact G.loopless y)] at count
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add] at count
    omega


private structure PairBudget where
  bridgeCount : Nat
  attachmentCap : Nat
  flags : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

private def Profile.budget (s : Profile) : PairBudget :=
  ⟨crossEdges s.code,s.maxAttach,s.forbidden⟩

private def pairBudgets : List PairBudget :=
  (catalogue.toList.map fun p => Profile.budget p).eraseDups

private def PairBudget.highEdges (s : PairBudget) (h : Nat) : Nat :=
  if s.flags.testBit 0 || (s.bridgeCount==1 && decide (2<h)) then 0 else
  min (h*h/4) (min (if s.flags.testBit 1 then h/2 else h*h/4)
    (if s.flags.testBit 3 then 3*h else h*h/4))

private def PairBudget.between (s : PairBudget) (h w : Nat) : Nat :=
  min (h*w) (min (if s.flags.testBit 1 then w else h*w)
    (if s.flags.testBit 3 || (s.bridgeCount==1 && decide (2<h)) then h+2*w else h*w))

private def hereditaryOrMantel (m : Nat) : Nat :=
  if m<20 then m*m/4 else min (m*m/4) (densityBound m)

private def PairBudget.contacts (s : PairBudget) (h w : Nat) : Nat :=
  s.attachmentCap*h+min 2 s.attachmentCap*w

private def PairBudget.exception (s : PairBudget) (n h : Nat) : Prop :=
  n=41 ∧ s.attachmentCap=4 ∧
    s.flags.testBit 0=true ∧ s.flags.testBit 1=true ∧ s.flags.testBit 3=true ∧
    ((s.flags.testBit 2=true ∧ 2≤h ∧ h≤3 ∧ s.bridgeCount≤8) ∨
      (h=3 ∧ s.bridgeCount≤6))

private instance (s : PairBudget) (n h : Nat) : Decidable (s.exception n h) := by
  unfold PairBudget.exception
  infer_instance

private def PairBudget.checkNumerical (s : PairBudget) (n h : Nat) : Prop :=
  let r := n-10
  let w := r-h
  let e := 10+s.bridgeCount
  let cut := s.contacts h w
  s.attachmentCap≤4 ∧ s.bridgeCount≤10 ∧
    (possibleMinimalOrder n → h≤r →
      (s.attachmentCap<3 → h=0) →
      (s.bridgeCount=1 → 2<h → (densityMinDegree n-2)*h≤2*r) →
      10*densityMinDegree n≤2*e+cut →
      densityBound n<e+cut+hereditaryOrMantel r →
      (densityMinDegree n-s.attachmentCap)*h≤2*s.highEdges h+s.between h w →
      e+cut+min (hereditaryOrMantel r)
          (s.highEdges h+s.between h w+hereditaryOrMantel w)≤densityBound n ∨
          s.exception n h)

private instance (s : PairBudget) (n h : Nat) : Decidable (s.checkNumerical n h) := by
  unfold PairBudget.checkNumerical
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem pair_budgets_checked :
    pairBudgets.all (fun s => (List.finRange 42).all fun n =>
      (List.finRange 32).all fun h => decide (s.checkNumerical n.val h.val))=true := by decide +kernel

private theorem profile_budget_checked (j : Fin catalogue.size) (n : Fin 42) (h : Fin 32) :
    (Profile.budget catalogue[j]).checkNumerical n.val h.val := by
  have mem : Profile.budget catalogue[j]∈pairBudgets := by
    unfold pairBudgets
    apply List.mem_eraseDups.mpr
    apply List.mem_map.mpr
    exact ⟨_,Array.getElem_mem_toList j.isLt,rfl⟩
  have check := List.all_eq_true.mp pair_budgets_checked _ mem
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp check n (List.mem_finRange n)) h (List.mem_finRange h))

private theorem rem_cap {G : Graph n} (h : MinimalDensityCounterexample G)
    (nt : ¬G.ContainsClique 3) (W : List (Fin n)) (nd : W.Nodup) (smaller : W.length<n) :
    G.edgeCountIn W≤hereditaryOrMantel W.length := by
  have m := triangleFree_mantel W nt
  unfold hereditaryOrMantel
  split
  · exact m
  · refine Nat.le_min.mpr ⟨m,?_⟩
    have budget := h.induced_bound (inList W) (inList_injective W nd) (by omega) smaller
    rw [edgeCountIn_induced_rem] at budget
    exact budget


private structure PairResidual {G : Graph n} where
  high : List (Fin n)
  low : List (Fin n)
  distinct : (high++low).Nodup
  budget : PairBudget
  exception : budget.exception n high.length
  size : high.length+low.length=n-10
  noTwo : NoExteriorPath (G:=G) high (high++low) 2
  noThree : budget.flags.testBit 2=true → NoExteriorPath (G:=G) high (high++low) 3
  noFour : NoExteriorPath (G:=G) high (high++low) 4
  degrees : ∀ x∈high, 5≤G.degreeIn low x
  total : G.edgeCount ≤ 10+budget.bridgeCount+budget.contacts high.length low.length+
    (high.map (G.degreeIn low)).sum+G.edgeCountIn low

private theorem pair_residual {G : Graph n} (h : MinimalDensityCounterexample G)
    (nt : ¬G.ContainsClique 3) {C D : G.ShortestOddCycle 5} (M : MaximalPentagonPair C D)
    (j : Fin catalogue.size)
    (exactRow : ∀ i k, markAt (row catalogue[j].code i) k =
      G.neighbourProfile D.cycle (C.cycle i) k) : Nonempty (PairResidual (G:=G)) := by
  classical
  let s := catalogue[j]
  let b := Profile.budget s
  let a := (List.finRange 5).map C.cycle
  let d := (List.finRange 5).map D.cycle
  let core := a++d
  let f := pairLabels C.cycle D.cycle
  have fInj := pairLabels_injective C.injective D.injective M.disjoint
  obtain ⟨R,ndR,fresh,_,split,sizeR⟩ := Graph.partition_around f fInj
  have ndCore : core.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact (List.nodup_finRange 5).imp (fun ne eq => ne (C.injective eq))
    · apply List.pairwise_map.mpr
      exact (List.nodup_finRange 5).imp (fun ne eq => ne (D.injective eq))
    · intro u hu v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv
      exact M.disjoint i k
  have corePerm : ((List.finRange 10).map f).Perm core := by
    have nd : ((List.finRange 10).map f).Nodup := by
      apply List.pairwise_map.mpr
      exact (List.nodup_finRange 10).imp (fun ne eq => ne (fInj eq))
    apply (List.perm_ext_iff_of_nodup nd ndCore).mpr
    intro x
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      change Fin (5+5) at i
      induction i using Fin.addCases with
      | left i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,by simp only [f,pairLabels,Fin.addCases_left]⟩)
      | right i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,by simp only [f,pairLabels,Fin.addCases_right]⟩)
    · intro hx
      apply List.mem_map.mpr
      rcases List.mem_append.mp hx with ha | hd
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact ⟨Fin.castAdd 5 i,List.mem_finRange _,by simp only [f,pairLabels,Fin.addCases_left]⟩
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hd
        exact ⟨Fin.natAdd 5 k,List.mem_finRange _,by simp only [f,pairLabels,Fin.addCases_right]⟩
  have whole := split.trans (List.Perm.append_left R corePerm)
  have existsAtt (x : Fin n) (rx : x∈R) : Nonempty (PentagonAttachment C D s.code x) :=
    pentagonAttachment_exists M nt h.restrictions.noCycle exactRow
      (fun i => by simpa only [f,pairLabels,Fin.addCases_left] using fresh x rx (Fin.castAdd 5 i))
      (fun i => by simpa only [f,pairLabels,Fin.addCases_right] using fresh x rx (Fin.natAdd 5 i))
  let p (x : Fin n) (rx : x∈R) := Classical.choice (existsAtt x rx)
  let isHigh (x : Fin n) := decide (3≤G.degreeIn core x)
  let A := R.filter isHigh
  let B := R.filter (fun x => !isHigh x)
  have partition : (A++B).Perm R := List.filter_append_perm _ _
  have dim : A.length+B.length=n-10 := by
    have l := partition.length_eq
    simp only [List.length_append] at l
    omega
  have highSub : A⊆R := fun _ e => (List.mem_filter.mp e).1
  have lowSub : B⊆R := fun _ e => (List.mem_filter.mp e).1
  have locations : A++B⊆R := fun _ e => partition.mem_iff.mp e
  have nd : (A++B).Nodup := partition.nodup_iff.mpr ndR
  obtain ⟨ndA,ndB,sep⟩ := List.nodup_append.mp nd
  have chk : check s=true := catalogue_checked j
  have amt (x : Fin n) (hx : x∈R) : G.degreeIn core x≤b.attachmentCap := by
    rw [show G.degreeIn core x=total (p x hx).mark from (p x hx).degree]
    exact checked_attach_cap chk (p x hx).allowed
  have highMark (x : Fin n) (hx : x∈A) : (p x (highSub hx)).mark∈highMarks s.code := by
    apply List.mem_filter.mpr
    refine ⟨(p x (highSub hx)).allowed,decide_eq_true ?_⟩
    rw [←(p x (highSub hx)).degree]
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have pathBlock (k : Fin 4) (flag : b.flags.testBit k.val=true) :
      NoExteriorPath (G:=G) A (A++B) (k.val+1) := by
    intro x hx y hy P loc
    exact no_exterior_path_of_blocked M nt h.restrictions.noCycle exactRow
      (p x (highSub hx)) (p y (highSub hy)) (by omega) (by omega) P
      (fun i l => fresh _ (locations (loc i)) l) (checked_block chk (highMark x hx) (highMark y hy) k flag)
  let orient (x : Fin n) (hx : x∈A) := orientation (p x (highSub hx)).mark
  have oneBridgeSame (be : b.bridgeCount=1) (many : 2<A.length)
      (x : Fin n) (hx : x∈A) (y : Fin n) (hy : y∈A) : orient x hx=orient y hy := by
    apply Classical.byContradiction
    intro different
    have xy : x≠y := fun e => by subst y; exact different rfl
    obtain ⟨z,hz,ne⟩ := list_vertex_outside ndA [x,y] (by simpa using many)
    have xz : x≠z := fun e => ne (by simp [e])
    have yz : y≠z := fun e => ne (by simp [e])
    have contradict (x y z : Fin n) (hx : x∈A) (hy : y∈A) (hz : z∈A)
        (xy : x≠y) (xz : x≠z) (yz : y≠z)
        (same : orient x hx=orient y hy) (diff : orient x hx≠orient z hz) : False := by
      have e := (checked_bridge chk be).2 _ (highMark x hx) _ (highMark y hy) _ (highMark z hz) same diff
      exact no_exterior_triple_of_mixed M h.restrictions.noCycle exactRow xy xz yz
        (p x (highSub hx)) (p y (highSub hy)) (p z (highSub hz))
        (fresh x (highSub hx)) (fresh y (highSub hy)) (fresh z (highSub hz)) e
    by_cases same : orient x hx=orient z hz
    · exact contradict x z y hx hz hy xz xy yz.symm same different
    have sameYZ : orient y hy=orient z hz := by
      cases ex : orient x hx <;> cases ey : orient y hy <;> cases ez : orient z hz <;>
        simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false]
    exact contradict y z x hy hz hx yz xy.symm xz.symm sameYZ (fun eq => different eq.symm)
  have bridgePaths (be : b.bridgeCount=1) (many : 2<A.length) :
      NoExteriorPath (G:=G) A (A++B) 1 ∧ NoExteriorPath (G:=G) A (A++B) 4 := by
    constructor
    · intro x hx y hy P loc
      have both := (checked_bridge chk be).1 _ (highMark x hx) _ (highMark y hy) (oneBridgeSame be many x hx y hy)
      exact no_exterior_path_of_blocked M nt h.restrictions.noCycle exactRow (p x (highSub hx)) (p y (highSub hy))
        (by decide) (by decide) P (fun i l => fresh _ (locations (loc i)) l) both.1
    · intro x hx y hy P loc
      have both := (checked_bridge chk be).1 _ (highMark x hx) _ (highMark y hy) (oneBridgeSame be many x hx y hy)
      exact no_exterior_path_of_blocked M nt h.restrictions.noCycle exactRow (p x (highSub hx)) (p y (highSub hy))
        (by decide) (by decide) P (fun i l => fresh _ (locations (loc i)) l) both.2
  have optionalNo1 (cond : (b.flags.testBit 0 || (b.bridgeCount==1 && decide (2<A.length)))=true) :
      NoExteriorPath (G:=G) A (A++B) 1 := by
    rcases Bool.or_eq_true_iff.mp cond with flag | bridge
    · exact pathBlock 0 flag
    · obtain ⟨be,large⟩ := Bool.and_eq_true_iff.mp bridge
      exact (bridgePaths (eq_of_beq be) (of_decide_eq_true large)).1
  have optionalNo4 (cond : (b.flags.testBit 3 || (b.bridgeCount==1 && decide (2<A.length)))=true) :
      NoExteriorPath (G:=G) A (A++B) 4 := by
    rcases Bool.or_eq_true_iff.mp cond with flag | bridge
    · exact pathBlock 3 flag
    · obtain ⟨be,large⟩ := Bool.and_eq_true_iff.mp bridge
      exact (bridgePaths (eq_of_beq be) (of_decide_eq_true large)).2
  let δ := densityMinDegree n
  have deg (v : Fin n) : δ≤G.degreeIn (List.finRange n) v := h.degree_lower h.order_gt_twenty v
  have low (x : Fin n) (hx : x∈A) :
      δ-b.attachmentCap≤G.degreeIn A x+G.degreeIn B x := by
    have full := deg x
    have pts := whole.trans (List.Perm.append_right core partition.symm)
    rw [show G.degreeIn (List.finRange n) x=G.degreeIn ((A++B)++core) x from pts.countP_eq _,
      G.degreeIn_append,G.degreeIn_append] at full
    have cap := amt x (highSub hx)
    omega
  have edgeLow : (δ-b.attachmentCap)*A.length≤2*G.edgeCountIn A+(A.map (G.degreeIn B)).sum := by
    have s := sum_at_least (cap:=δ-b.attachmentCap) low
    rw [sum_map_add_nat,G.degree_sum] at s
    exact s
  have wCore : G.edgeCountIn core≤10+b.bridgeCount := by
    have e := G.edgeCountIn_append a d
    have e1 := GirthCycle_cut_edges C (by decide)
    have e2 := GirthCycle_cut_edges D (by decide)
    have count : (a.map (G.degreeIn d)).sum=b.bridgeCount := by
      change _=crossEdges s.code
      unfold crossEdges
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      change G.degreeIn ((List.finRange 5).map D.cycle) (C.cycle i)=weight (row s.code i)
      rw [G.cycle_degree_eq_contacts]
      exact mark_count_of_exact _ _ _ (exactRow i)
    change G.edgeCountIn a≤5 at e1
    change G.edgeCountIn d≤5 at e2
    change G.edgeCountIn core=G.edgeCountIn a+G.edgeCountIn d+(a.map (G.degreeIn d)).sum at e
    omega
  have cutA := sum_bounded (xs:=A) (w:=G.degreeIn core) (cap:=b.attachmentCap)
    (fun x hx => amt x (highSub hx))
  have cutB := sum_bounded (xs:=B) (w:=G.degreeIn core) (cap:=min 2 b.attachmentCap) (by
    intro x hx
    have cap := amt x (lowSub hx)
    have little := (List.mem_filter.mp hx).2
    simp [isHigh] at little
    omega)
  have cut : (R.map (G.degreeIn core)).sum≤b.contacts A.length B.length := by
    have e := (partition.map (G.degreeIn core)).sum_nat
    rw [List.map_append,List.sum_append] at e
    unfold PairBudget.contacts
    omega
  have coreDegree := sum_at_least (xs:=core) (w:=G.degreeIn (List.finRange n)) (cap:=δ) (fun x _ => deg x)
  have coreLen : core.length=10 := by simp [core,a,d]
  have rows : (core.map (G.degreeIn (List.finRange n))).sum =
      (R.map (G.degreeIn core)).sum+2*G.edgeCountIn core := by
    have eq (x : Fin n) : G.degreeIn (List.finRange n) x=G.degreeIn R x+G.degreeIn core x := by
      rw [←G.degreeIn_append]
      exact whole.countP_eq _
    rw [List.map_congr_left (fun x _ => eq x),sum_map_add_nat,G.degree_sum,cut_sum_comm G core R]
  rw [rows,coreLen,Nat.mul_comm] at coreDegree
  have coreFloor : 10*δ≤2*(10+b.bridgeCount)+b.contacts A.length B.length := by omega
  have E := G.edgeCountIn_perm whole
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at E
  have eR : G.edgeCountIn R=G.edgeCountIn A+G.edgeCountIn B+(A.map (G.degreeIn B)).sum := by
    rw [←G.edgeCountIn_perm partition,G.edgeCountIn_append]
  have mR := rem_cap h nt R ndR (by omega)
  have mB := rem_cap h nt B ndB (by omega)
  have fR : densityBound n<(10+b.bridgeCount)+b.contacts A.length B.length+hereditaryOrMantel (n-10) := by
    have big := h.dense
    rw [show R.length=n-10 by omega] at mR
    omega
  have highCap : G.edgeCountIn A≤b.highEdges A.length := by
    unfold PairBudget.highEdges
    split
    next condition =>
      have stable := noPath_stable (fun _ e => List.mem_append_left _ e) (optionalNo1 condition)
      exact (stable_edgeCountIn A stable).symm ▸ Nat.le_refl 0
    next =>
      have m := triangleFree_mantel A nt
      refine Nat.le_min.mpr ⟨m,Nat.le_min.mpr ⟨?_,?_⟩⟩
      · split
        next f =>
          have d (x : Fin n) (mem : x∈A) : G.degreeIn A x≤1 :=
            noPath_two_degree ndA (fun _ e => List.mem_append_left _ e) (pathBlock 1 f)
              x (List.mem_append_left _ mem)
          have e := sum_bounded (cap:=1) d
          rw [G.degree_sum] at e
          omega
        · exact m
      · split
        next f =>
          exact noPath_four_edge_cap A ndA (fun x hx y hy P loc =>
            pathBlock 3 f x hx y hy P (fun i => List.mem_append_left _ (loc i)))
        · exact m
  have between : (A.map (G.degreeIn B)).sum≤b.between A.length B.length := by
    unfold PairBudget.between
    have prod := crossing_degree_le_prod (G:=G) A B
    refine Nat.le_min.mpr ⟨prod,Nat.le_min.mpr ⟨?_,?_⟩⟩
    · split
      next f =>
        rw [cut_sum_comm]
        have e := sum_bounded (xs:=B) (cap:=1) (fun x hx =>
          noPath_two_degree ndA (fun _ e => List.mem_append_left _ e) (pathBlock 1 f) x (List.mem_append_right _ hx))
        omega
      · exact prod
    · split
      next cond =>
        exact noPath_four_cross ndA ndB (fun _ e => List.mem_append_left _ e)
          (fun _ e => List.mem_append_right _ e) sep (optionalNo4 cond)
      · exact prod
  have bridgeBudget (be : b.bridgeCount=1) (large : 2<A.length) : (δ-2)*A.length≤2*(n-10) := by
    have e : G.edgeCountIn A=0 := stable_edgeCountIn A
      (noPath_stable (fun _ e => List.mem_append_left _ e) (bridgePaths be large).1)
    have cap := noPath_four_cross ndA ndB (fun _ e => List.mem_append_left _ e)
      (fun _ e => List.mem_append_right _ e) sep (bridgePaths be large).2
    -- The one-bridge profiles all have at most three attachments.
    have one : b.attachmentCap=3 := by
      have cert : (catalogue.toList.map Profile.budget).all
          (fun b => b.bridgeCount != 1 || b.attachmentCap==3)=true := by decide +kernel
      have mem : b∈catalogue.toList.map Profile.budget := List.mem_map.mpr
        ⟨s,Array.getElem_mem_toList j.isLt,rfl⟩
      have test := List.all_eq_true.mp cert b mem
      simpa [be] using test
    rw [one,e] at edgeLow
    have minimum : 3≤δ := by dsimp [δ,densityMinDegree]; split <;> (try split) <;> omega
    have calcEq : (δ-2)*A.length=(δ-3)*A.length+A.length := by
      rw [show δ-2=δ-3+1 by omega,Nat.add_mul,Nat.one_mul]
    rw [calcEq]
    omega
  have impossibleLess (less : b.attachmentCap<3) : A.length=0 := by
    by_cases nil : A=[]
    · simp [nil]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nil
    have e : 3≤G.degreeIn core x := of_decide_eq_true (List.mem_filter.mp hx).2
    have cap := amt x (highSub hx)
    omega
  have order : possibleMinimalOrder n := h.remaining_order
  have limit := h.orderUpper
  have numeric := profile_budget_checked j ⟨n,by omega⟩ ⟨A.length,by omega⟩
  have wEq : n-10-A.length=B.length := by omega
  have rEq : n-10=R.length := by omega
  change b.checkNumerical n A.length at numeric
  obtain ⟨_,_,test⟩ := numeric
  have verdict := test order (by omega) impossibleLess bridgeBudget
  rw [wEq] at verdict
  have forced : (densityMinDegree n-b.attachmentCap)*A.length≤
      2*b.highEdges A.length+b.between A.length B.length := by
    change (δ-b.attachmentCap)*A.length≤_
    omega
  have result := verdict coreFloor fR forced
  rcases result with bound | exc
  · have high := h.dense
    have combined : G.edgeCountIn R≤b.highEdges A.length+b.between A.length B.length+
          hereditaryOrMantel B.length := by omega
    have cap := Nat.le_min.mpr ⟨mR,combined⟩
    omega
  · have ⟨ord,k,one,two,four,_⟩ := exc
    have stable := noPath_stable (fun _ e => List.mem_append_left _ e) (pathBlock 0 one)
    have eA := stable_edgeCountIn A stable
    have noDegree (v : Fin n) (hv : v∈A) : G.degreeIn A v=0 :=
      List.countP_eq_zero.mpr (fun z hz e => stable v hv z hz (of_decide_eq_true e))
    refine ⟨⟨A,B,nd,b,exc,dim,pathBlock 1 two,fun e => pathBlock 2 e,
      pathBlock 3 four,?_,?_⟩⟩
    · intro v hv
      have d := low v hv
      rw [noDegree v hv,k] at d
      have δEq : δ=9 := by simp [δ,ord,densityMinDegree]
      omega
    · omega


private noncomputable def neighboursInSome {G : Graph n} (X Y : List (Fin n)) : List (Fin n) :=
  X.filter fun x => by classical exact decide (0<G.degreeIn Y x)

private theorem mem_neighboursInSome {G : Graph n} {X Y : List (Fin n)} {x : Fin n} :
    x∈neighboursInSome (G:=G) X Y ↔ x∈X ∧ ∃ y∈Y, G.Adj x y := by
  classical
  unfold neighboursInSome
  rw [List.mem_filter]
  constructor
  · rintro ⟨hx,pos⟩
    refine ⟨hx,?_⟩
    have pos' : 0<G.degreeIn Y x := of_decide_eq_true pos
    rw [Graph.degreeIn,List.countP_eq_length_filter] at pos'
    let NS := Y.filter fun y => decide (G.Adj x y)
    have nzero : NS≠[] := by
      intro e
      change 0<NS.length at pos'
      simp [e] at pos'
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil NS nzero
    exact ⟨y,(List.mem_filter.mp hy).1,of_decide_eq_true (List.mem_filter.mp hy).2⟩
  · rintro ⟨hx,y,hy,xy⟩
    refine ⟨hx,decide_eq_true ?_⟩
    rw [Graph.degreeIn,List.countP_eq_length_filter]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,decide_eq_true xy⟩)

private theorem exclusive_sizes {α : Type} (X A B : List α) (na : A.Nodup) (nb : B.Nodup)
    (Ain : A⊆X) (Bin : B⊆X) (apart : ∀ x∈A, x∉B) : A.length+B.length≤X.length := by
  have nd := List.nodup_append.mpr ⟨na,nb,fun a ha b hb e => apart a ha (e.symm ▸ hb)⟩
  have subset : A++B⊆X := fun _ h => (List.mem_append.mp h).elim (fun e => Ain e) (fun e => Bin e)
  simpa using nd.length_le_of_subset subset

private theorem crossing_support_cap {G : Graph n} (X Y : List (Fin n)) :
    (X.map (G.degreeIn Y)).sum ≤
      (neighboursInSome (G:=G) X Y).length*(neighboursInSome (G:=G) Y X).length := by
  classical
  let xSupport := neighboursInSome (G:=G) X Y
  let ySupport := neighboursInSome (G:=G) Y X
  let tested (x : Fin n) := decide (0<G.degreeIn Y x)
  rw [sum_map_partition tested]
  change (xSupport.map (G.degreeIn Y)).sum+(List.map (G.degreeIn Y)
    (X.filter fun x => !tested x)).sum≤_
  have off : (List.map (G.degreeIn Y) (X.filter fun x => !tested x)).sum≤0 := by
    have bound := sum_bounded (xs:=X.filter fun x => !tested x) (w:=G.degreeIn Y) (cap:=0) (by
      intro v hv
      have e := (List.mem_filter.mp hv).2
      simpa [tested] using e)
    simpa using bound
  have cap := sum_bounded (xs:=xSupport) (w:=G.degreeIn Y) (cap:=ySupport.length) (by
    intro x hx
    have eq : G.degreeIn Y x=G.degreeIn ySupport x := degree_eq_filter _ (by
      intro y hy xy
      have xx := (mem_neighboursInSome.mp hx).1
      exact decide_eq_true (show 0<G.degreeIn X y by
        rw [Graph.degreeIn,List.countP_eq_length_filter]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨xx,decide_eq_true (G.symmetric xy)⟩)))
    rw [eq]
    exact List.countP_le_length)
  change _≤xSupport.length*ySupport.length
  rw [Nat.mul_comm]
  omega

private theorem ordered_product_bound {a b c ab ac ba bc ca cb : Nat}
    (hb : b≤a) (hc : c≤a) (sa : ab+ac≤a) (sb : ba+bc≤b) (sc : ca+cb≤c) :
    ab*ba+ac*ca+bc*cb≤max (a*b) (a*c) := by
  rcases Nat.le_total ca ba with le | le
  · have p : ab*ba+ac*ca≤a*ba := by
      calc
        _ ≤ ab*ba+ac*ba := Nat.add_le_add_left (Nat.mul_le_mul_left ac le) _
        _ = (ab+ac)*ba := (Nat.add_mul _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right ba sa
    have q : bc*cb≤(b-ba)*a := Nat.mul_le_mul (by omega) (by omega)
    calc
      _ ≤ a*ba+(b-ba)*a := Nat.add_le_add p q
      _ = a*b := by rw [Nat.mul_comm (b-ba) a,←Nat.mul_add,show ba+(b-ba)=b by omega]
      _ ≤ _ := Nat.le_max_left _ _
  · have p : ab*ba+ac*ca≤a*ca := by
      calc
        _ ≤ ab*ca+ac*ca := Nat.add_le_add_right (Nat.mul_le_mul_left ab le) _
        _ = (ab+ac)*ca := (Nat.add_mul _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right ca sa
    have q : bc*cb≤a*(c-ca) := Nat.mul_le_mul (by omega) (by omega)
    calc
      _ ≤ a*ca+a*(c-ca) := Nat.add_le_add p q
      _ = a*c := by rw [←Nat.mul_add,show ca+(c-ca)=c by omega]
      _ ≤ _ := Nat.le_max_right _ _

private theorem pair_product_bound {a b c ab ac ba bc ca cb : Nat}
    (sa : ab+ac≤a) (sb : ba+bc≤b) (sc : ca+cb≤c) :
    ab*ba+ac*ca+bc*cb≤max (a*b) (max (a*c) (b*c)) := by
  by_cases ha : b≤a ∧ c≤a
  · exact Nat.le_trans (ordered_product_bound ha.1 ha.2 sa sb sc)
      (Nat.max_le.mpr ⟨Nat.le_max_left ..,Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)⟩)
  by_cases hb : a≤b ∧ c≤b
  · have cap := ordered_product_bound (ab:=ba) (ac:=bc) (ba:=ab) (bc:=ac) (ca:=cb) (cb:=ca)
      hb.1 hb.2 sb sa (by omega)
    rw [Nat.mul_comm ba ab,Nat.mul_comm b a] at cap
    exact Nat.le_trans (by omega : ab*ba+ac*ca+bc*cb≤max (a*b) (b*c))
      (Nat.max_le.mpr ⟨Nat.le_max_left ..,Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩)
  have hc : a≤c ∧ b≤c := by omega
  have cap := ordered_product_bound (ab:=ca) (ac:=cb) (ba:=ac) (bc:=ab) (ca:=bc) (cb:=ba)
    hc.1 hc.2 sc (by omega) (by omega)
  rw [Nat.mul_comm ca ac,Nat.mul_comm cb bc,Nat.mul_comm c a,Nat.mul_comm c b] at cap
  exact Nat.le_trans (by omega : ab*ba+ac*ca+bc*cb≤max (a*c) (b*c)) (Nat.le_max_right ..)

private theorem three_group_edges {G : Graph n} (A B C : List (Fin n))
    (na : A.Nodup) (nb : B.Nodup) (nc : C.Nodup)
    (sA : ∀ x∈A, ∀ y∈A, ¬G.Adj x y) (sB : ∀ x∈B, ∀ y∈B, ¬G.Adj x y)
    (sC : ∀ x∈C, ∀ y∈C, ¬G.Adj x y)
    (exA : ∀ x∈neighboursInSome (G:=G) A B, x∉neighboursInSome (G:=G) A C)
    (exB : ∀ x∈neighboursInSome (G:=G) B A, x∉neighboursInSome (G:=G) B C)
    (exC : ∀ x∈neighboursInSome (G:=G) C A, x∉neighboursInSome (G:=G) C B) :
    G.edgeCountIn (A++B++C)≤max (A.length*B.length) (max (A.length*C.length) (B.length*C.length)) := by
  have support (X Y Z : List (Fin n)) (nd : X.Nodup)
      (ex : ∀ x∈neighboursInSome (G:=G) X Y, x∉neighboursInSome (G:=G) X Z) :
      (neighboursInSome (G:=G) X Y).length+(neighboursInSome (G:=G) X Z).length≤X.length :=
    exclusive_sizes X _ _ (nd.filter _) (nd.filter _)
      (fun _ e => (mem_neighboursInSome.mp e).1) (fun _ e => (mem_neighboursInSome.mp e).1) ex
  have cap := pair_product_bound (support A B C na exA) (support B A C nb exB) (support C A B nc exC)
  have ab := crossing_support_cap (G:=G) A B
  have ac := crossing_support_cap (G:=G) A C
  have bc := crossing_support_cap (G:=G) B C
  rw [G.edgeCountIn_append,G.edgeCountIn_append,stable_edgeCountIn A sA,
    stable_edgeCountIn B sB,stable_edgeCountIn C sC,List.map_append,List.sum_append]
  omega


private theorem triple_group_arithmetic :
    ∀ a b c : Fin 29, 5≤a.val → 5≤b.val → 5≤c.val →
      27≤a.val+b.val+c.val → a.val+b.val+c.val≤28 →
      max (a.val*b.val) (max (a.val*c.val) (b.val*c.val))+
        (a.val+b.val+c.val)*(28-(a.val+b.val+c.val))≤148 := by decide +kernel

private theorem no_pair_residual {G : Graph n} (h : MinimalDensityCounterexample G)
    (nt : ¬G.ContainsClique 3) (L : PairResidual (G:=G)) : False := by
  classical
  let A := L.high
  let B := L.low
  obtain ⟨ndA,ndB,sep⟩ := List.nodup_append.mp L.distinct
  obtain ⟨order,k,_,_,_,cases⟩ := L.exception
  have sizes := L.size
  change A.length+B.length=n-10 at sizes
  let Z := neighboursInSome (G:=G) B A
  let F := B.filter fun v => !decide (0<G.degreeIn A v)
  have split : (Z++F).Perm B := List.filter_append_perm _ _
  have ndZ : Z.Nodup := ndB.filter _
  have locZ : Z⊆B := fun _ e => (List.mem_filter.mp e).1
  have parts : Z.length+F.length=B.length := by simpa using split.length_eq
  have crossing : (A.map (G.degreeIn B)).sum=Z.length := by
    rw [cut_sum_comm G A B,←(split.map (G.degreeIn A)).sum_nat,List.map_append,List.sum_append]
    have ones : (Z.map (G.degreeIn A)).sum=Z.length := by
      have exact (v : Fin n) (hv : v∈Z) : G.degreeIn A v=1 := by
        have deg := noPath_two_degree ndA (fun _ e => List.mem_append_left _ e) L.noTwo v
          (List.mem_append_right _ (locZ hv))
        change G.degreeIn A v≤1 at deg
        have pos : 0<G.degreeIn A v := of_decide_eq_true (List.mem_filter.mp hv).2
        omega
      rw [show Z.map (G.degreeIn A)=Z.map (fun _ => (1:Nat)) from List.map_congr_left exact]
      change (Z.map (Function.const (Fin n) 1)).sum=Z.length
      simp [List.map_const,List.sum_replicate_nat]
    have zeros : (F.map (G.degreeIn A)).sum=0 := by
      have zero (v : Fin n) (hv : v∈F) : G.degreeIn A v=0 := by
        have eq := (List.mem_filter.mp hv).2
        simpa using eq
      rw [show F.map (G.degreeIn A)=F.map (fun _ => (0:Nat)) from List.map_congr_left zero]
      change (F.map (Function.const (Fin n) 0)).sum=0
      simp [List.map_const,List.sum_replicate_nat]
    simp [ones,zeros]
  have cap := rem_cap h nt B ndB (by omega)
  have total := L.total
  change G.edgeCount≤10+L.budget.bridgeCount+L.budget.contacts A.length B.length+
    (A.map (G.degreeIn B)).sum+G.edgeCountIn B at total
  rw [crossing] at total
  unfold PairBudget.contacts at total
  rw [k] at total
  simp only [show min 2 4=2 by decide] at total
  have violation := h.dense
  have f : densityBound n=273 := by rw [order]; decide
  rw [f] at violation
  have unique (x y : Fin n) (hx : x∈A) (hy : y∈A) (v : Fin n) (hv : v∈B)
      (xv : G.Adj x v) (yv : G.Adj y v) : x=y := by
    apply Classical.byContradiction
    intro different
    obtain ⟨P,loc⟩ := small_path_two xv (G.symmetric yv) different
    apply L.noTwo x hx y hy P
    intro i
    have mem := loc i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e
    · exact e.symm ▸ List.mem_append_left _ hx
    · exact e.symm ▸ List.mem_append_right _ hv
    · exact e.symm ▸ List.mem_append_left _ hy
  rcases cases with ⟨flag,ha,hb,bcap⟩ | ⟨three,bcap⟩
  · have stableZ (u : Fin n) (hu : u∈Z) (v : Fin n) (hv : v∈Z) : ¬G.Adj u v := by
      intro uv
      obtain ⟨uB,x,xA,ux⟩ := mem_neighboursInSome.mp hu
      obtain ⟨vB,y,yA,vy⟩ := mem_neighboursInSome.mp hv
      have xy : x≠y := fun e => nt (triangle_of_three_edges (G.symmetric ux) (e.symm ▸ G.symmetric vy) uv)
      obtain ⟨P,loc⟩ := small_path_three (G.symmetric ux) uv vy (sep x xA v vB) xy (sep y yA u uB).symm
      apply L.noThree flag x xA y yA P
      intro i
      have mem := loc i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e|e|e
      · exact e.symm ▸ List.mem_append_left _ xA
      · exact e.symm ▸ List.mem_append_right _ uB
      · exact e.symm ▸ List.mem_append_right _ vB
      · exact e.symm ▸ List.mem_append_left _ yA
    have zsmall := independentList_le_sixteen h.restrictions.noIndependentSet ndZ stableZ
    change 2≤A.length at ha
    change A.length≤3 at hb
    have lim : A.length=2 ∨ A.length=3 := by omega
    rcases lim with p|p
    · have len : B.length=29 := by omega
      rw [len] at cap
      have num : hereditaryOrMantel 29=172 := by decide
      rw [num] at cap
      omega
    · have len : B.length=28 := by omega
      rw [len] at cap
      have num : hereditaryOrMantel 28=163 := by decide
      rw [num] at cap
      omega
  · have p : A.length=3 := three
    have len : B.length=28 := by omega
    rw [len] at cap
    have num : hereditaryOrMantel 28=163 := by decide
    rw [num] at cap
    by_cases few : Z.length≤26
    · omega
    have ff : F.length≤1 := by omega
    have exactThree : ∃ x y z, A=[x,y,z] := by
      refine ⟨A[0]'(by omega),A[1]'(by omega),A[2]'(by omega),?_⟩
      apply List.ext_getElem
      · simp [p]
      · intro i hi hj
        have st : i=0 ∨ i=1 ∨ i=2 := by omega
        rcases st with rfl|rfl|rfl <;> rfl
    obtain ⟨x,y,z,aEq⟩ := exactThree
    have hx : x∈A := by simp [aEq]
    have hy : y∈A := by simp [aEq]
    have hz : z∈A := by simp [aEq]
    have ndTri : [x,y,z].Nodup := aEq ▸ ndA
    have xy : x≠y := fun e => (List.nodup_cons.mp ndTri).1 (by simp [e])
    have xz : x≠z := fun e => (List.nodup_cons.mp ndTri).1 (by simp [e])
    have yz : y≠z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp ndTri).2).1 (by simp [e])
    let group (v : Fin n) := B.filter fun u => decide (G.Adj v u)
    have co (a : Fin n) (u : Fin n) (hu : u∈group a) : u∈B ∧ G.Adj a u :=
      ⟨(List.mem_filter.mp hu).1,of_decide_eq_true (List.mem_filter.mp hu).2⟩
    have gn (a : Fin n) : (group a).Nodup := ndB.filter _
    have gsz (a : Fin n) (ha : a∈A) : 5≤(group a).length := by
      have d := L.degrees a ha
      rw [Graph.degreeIn,List.countP_eq_length_filter] at d
      exact d
    have differentGroups (a b : Fin n) (ha : a∈A) (hb : b∈A) (ne : a≠b)
        (u : Fin n) (hu : u∈group a) (v : Fin n) (hv : v∈group b) : u≠v := by
      intro e
      subst v
      exact ne (unique a b ha hb u (co a u hu).1 (co a u hu).2 (co b u hv).2)
    have partZ : (group x++group y++group z).Perm Z := by
      have xyd : (group x++group y).Nodup := List.nodup_append.mpr
        ⟨gn x,gn y,differentGroups x y hx hy xy⟩
      have xyz : (group x++group y++group z).Nodup := List.nodup_append.mpr
        ⟨xyd,gn z,fun u hu v hv =>
          (List.mem_append.mp hu).elim (fun m => differentGroups x z hx hz xz u m v hv)
            (fun m => differentGroups y z hy hz yz u m v hv)⟩
      apply (List.perm_ext_iff_of_nodup xyz ndZ).mpr
      intro v
      have forward (a : Fin n) (ha : a∈A) (e : v∈group a) : v∈Z :=
        mem_neighboursInSome.mpr ⟨(co a v e).1,a,ha,G.symmetric (co a v e).2⟩
      constructor
      · intro hv
        rcases List.mem_append.mp hv with ht|ht
        · exact (List.mem_append.mp ht).elim (forward x hx) (forward y hy)
        · exact forward z hz ht
      · intro hv
        obtain ⟨hb,a,ha,va⟩ := mem_neighboursInSome.mp hv
        rw [aEq] at ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl|rfl
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hb,decide_eq_true (G.symmetric va)⟩))
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hb,decide_eq_true (G.symmetric va)⟩))
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hb,decide_eq_true (G.symmetric va)⟩)
    have stable (a : Fin n) : ∀ u∈group a, ∀ v∈group a, ¬G.Adj u v :=
      fun u hu v hv e => nt (triangle_of_three_edges (co a u hu).2 (co a v hv).2 e)
    have separate (a b c : Fin n) (hb : b∈A) (hc : c∈A) (bc : b≠c) :
        ∀ u∈neighboursInSome (G:=G) (group a) (group b),
          u∉neighboursInSome (G:=G) (group a) (group c) := by
      intro v vb vc
      obtain ⟨vg,u,ug,vu⟩ := mem_neighboursInSome.mp vb
      obtain ⟨_,w,wg,vw⟩ := mem_neighboursInSome.mp vc
      have vB := (co a v vg).1
      have uB := (co b u ug).1
      have wB := (co c w wg).1
      obtain ⟨P,loc⟩ := G.path_four_of_alternating_edges bc (sep b hb v vB)
        (sep c hc v vB) (differentGroups b c hb hc bc u ug w wg)
        (sep b hb w wB) (sep c hc u uB) (co b u ug).2 vu vw (co c w wg).2
      apply L.noFour b hb c hc P
      intro i
      have e := loc i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with e|e|e|e|e
      · exact e.symm ▸ List.mem_append_left _ hb
      · exact e.symm ▸ List.mem_append_right _ uB
      · exact e.symm ▸ List.mem_append_right _ vB
      · exact e.symm ▸ List.mem_append_right _ wB
      · exact e.symm ▸ List.mem_append_left _ hc
    have bound := three_group_edges (group x) (group y) (group z) (gn x) (gn y) (gn z)
      (stable x) (stable y) (stable z) (separate x y z hy hz yz)
      (separate y x z hx hz xz) (separate z x y hx hy xy)
    rw [G.edgeCountIn_perm partZ] at bound
    have eq := partZ.length_eq
    simp only [List.length_append] at eq
    have arithmetic := triple_group_arithmetic ⟨(group x).length,by omega⟩ ⟨(group y).length,by omega⟩
      ⟨(group z).length,by omega⟩ (gsz x hx) (gsz y hy) (gsz z hz)
      (by change 27≤(group x).length+(group y).length+(group z).length; omega)
      (by change (group x).length+(group y).length+(group z).length≤28; omega)
    have ef := triangleFree_mantel F nt
    have empty : G.edgeCountIn F=0 := by
      have small : F.length=0 ∨ F.length=1 := by omega
      rcases small with e|e <;> simp [e] at ef <;> omega
    have eB := G.edgeCountIn_perm split
    rw [G.edgeCountIn_append,empty,Nat.add_zero] at eB
    have c := crossing_degree_le_prod (G:=G) Z F
    change max ((group x).length*(group y).length)
        (max ((group x).length*(group z).length) ((group y).length*(group z).length))+
        ((group x).length+(group y).length+(group z).length)*
          (28-((group x).length+(group y).length+(group z).length))≤148 at arithmetic
    rw [eq,show 28-Z.length=F.length by omega] at arithmetic
    omega

/-- A minimal counterexample of any surviving order contains a triangle. -/
theorem MinimalDensityCounterexample.contains_triangle {G : Graph n}
    (h : MinimalDensityCounterexample G) : G.ContainsClique 3 := by
  apply Classical.byContradiction
  intro nt
  obtain ⟨c,d,ci,cr,di,dr,cd⟩ := h.triangleFree_has_disjoint_pentagons nt
  obtain ⟨C,D,M⟩ := exists_maximal_pentagon_pair nt ci di cr dr cd
  obtain ⟨j,C',D',M',exactRow⟩ := pair_profile_normalized nt M
  obtain ⟨L⟩ := pair_residual h nt M' j exactRow
  exact no_pair_residual h nt L

end RamseyC11
end
