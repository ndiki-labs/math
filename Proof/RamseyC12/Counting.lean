module
import all RamseyC12.Graph

namespace RamseyC12

/-- Count neighbours in an explicitly enumerated list. -/
def Graph.degreeIn (G : Graph n) (xs : List (Fin n)) (x : Fin n) : Nat :=
  xs.countP (G.adj x)

def Graph.degree (G : Graph n) (x : Fin n) : Nat :=
  G.degreeIn (List.finRange n) x

/-- Orient an edge towards the later vertex in an arbitrary list. -/
def Graph.edgeCountIn (G : Graph n) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => G.degreeIn xs x + G.edgeCountIn xs

theorem Graph.edgeCountIn_perm (G : Graph n) {xs ys : List (Fin n)}
    (h : xs.Perm ys) : G.edgeCountIn xs = G.edgeCountIn ys := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    unfold Graph.edgeCountIn
    rw [ih]
    exact congrArg (· + _) (h.countP_eq _)
  | swap x y l =>
    simp only [Graph.edgeCountIn, Graph.degreeIn, List.countP_cons, G.symm x y]
    omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem Graph.edgeCountIn_erase (G : Graph n) {xs : List (Fin n)}
    {x : Fin n} (hx : x ∈ xs) :
    G.edgeCountIn xs = G.edgeCountIn (xs.erase x) + G.degreeIn xs x := by
  have perm := List.perm_cons_erase hx
  have hd := perm.countP_eq (G.adj x)
  simp only [List.countP_cons, G.loopless x, Bool.false_eq_true, ite_false, Nat.add_zero] at hd
  rw [G.edgeCountIn_perm perm]
  change G.degreeIn (xs.erase x) x + G.edgeCountIn (xs.erase x) =
    G.edgeCountIn (xs.erase x) + G.degreeIn xs x
  unfold Graph.degreeIn
  rw [hd]
  omega

theorem Graph.edgeCountIn_finRange (G : Graph n) :
    G.edgeCountIn (List.finRange n) = G.edgeCount := by
  let row (xs : List (Fin n)) (u : Fin n) :=
    ((xs.filter fun v => decide (u < v)).map fun v => (u, v)).countP
      (fun e => G.adj e.1 e.2)
  have rows (xs : List (Fin n)) (hxs : xs.Pairwise (· < ·)) :
      G.edgeCountIn xs = (xs.map (row xs)).sum := by
    induction xs with
    | nil => rfl
    | cons u rest ih =>
      obtain ⟨hu, hn⟩ := List.pairwise_cons.mp hxs
      have hrow : row (u :: rest) u = G.degreeIn rest u := by
        unfold row Graph.degreeIn
        rw [List.filter_cons_of_neg (by simp), List.countP_map]
        have hrest : (rest.filter fun v => decide (u < v)) = rest :=
          List.filter_eq_self.mpr fun v hv => decide_eq_true (hu v hv)
        rw [hrest]
        rfl
      have hrows : rest.map (row (u :: rest)) = rest.map (row rest) := by
        apply List.map_congr_left
        intro v hv
        unfold row
        rw [List.filter_cons_of_neg (by
          exact fun h => Nat.lt_asymm (hu v hv) (of_decide_eq_true h))]
      simp only [Graph.edgeCountIn, List.map_cons, List.sum_cons, hrow, hrows, ih hn]
  simpa [row, Graph.edgeCount, pairs, List.countP_eq_length_filter,
    List.filter_flatMap, List.length_flatMap, Function.comp_def] using
    rows (List.finRange n) (List.pairwise_lt_finRange n)

theorem Graph.edgeCountIn_induced (G : Graph n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (xs : List (Fin m)) :
    (G.induced f hf).edgeCountIn xs = G.edgeCountIn (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Graph.edgeCountIn, ih, Graph.degreeIn, List.countP_map]
    rfl

/-- Any enumerated subset determines an induced graph of exactly its order. -/
theorem Graph.induced_from_list (G : Graph n) (xs : List (Fin n))
    (hxs : xs.Nodup) :
    ∃ (f : Fin xs.length → Fin n) (hf : Function.Injective f),
      (G.induced f hf).edgeCount = G.edgeCountIn xs := by
  let f (i : Fin xs.length) := xs[i.val]
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (hxs.eq_of_getElem_eq _ _ h)
  have hmap : (List.finRange xs.length).map f = xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [f]
  refine ⟨f, hf, ?_⟩
  rw [← Graph.edgeCountIn_finRange, Graph.edgeCountIn_induced, hmap]

/-- Delete any specified vertex and partition all edges exactly. -/
theorem Graph.exists_vertex_deletion (G : Graph n) (x : Fin n) :
    ∃ (f : Fin (n - 1) → Fin n) (hf : Function.Injective f),
      (∀ i, f i ≠ x) ∧
      G.edgeCount = (G.induced f hf).edgeCount + G.degree x := by
  let xs := (List.finRange n).erase x
  have hlen : xs.length = n - 1 := by simp [xs, List.length_erase_of_mem]
  have hnodup : xs.Nodup := (List.nodup_finRange n).erase x
  let f (i : Fin (n - 1)) := xs[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (hnodup.eq_of_getElem_eq _ _ h)
  have hmap : (List.finRange (n - 1)).map f = xs := by
    apply List.ext_getElem
    · simpa using hlen.symm
    · intro i hi hj
      simp [f]
  refine ⟨f, hf, ?_, ?_⟩
  · intro i h
    have hmem : x ∈ xs := h ▸ (List.getElem_mem (by rw [hlen]; exact i.isLt))
    exact (List.nodup_finRange n).not_mem_erase hmem
  · rw [← G.edgeCountIn_finRange, ← (G.induced f hf).edgeCountIn_finRange,
      Graph.edgeCountIn_induced, hmap]
    exact G.edgeCountIn_erase (List.mem_finRange x)

def pairBudget : Nat → Nat
  | 0 => 0
  | n + 1 => pairBudget n + n

theorem Graph.edgeCountIn_le_pairBudget (G : Graph n) (xs : List (Fin n)) :
    G.edgeCountIn xs ≤ pairBudget xs.length := by
  induction xs with
  | nil => simp [Graph.edgeCountIn, pairBudget]
  | cons x xs ih =>
    have hd : G.degreeIn xs x ≤ xs.length := List.countP_le_length
    simp only [Graph.edgeCountIn, List.length_cons, pairBudget]
    omega

theorem pairBudget_double (n : Nat) : 2 * pairBudget n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; decide
    have h : n * (n - 1) = n * n - n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hge : n ≤ n * n := by
      calc n = n * 1 := by omega
           _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
    simp only [pairBudget, Nat.mul_add, Nat.succ_sub_one, Nat.succ_mul]
    omega

theorem pairBudget_eq (n : Nat) : pairBudget n = n * (n - 1) / 2 := by
  have := pairBudget_double n
  omega

theorem Graph.edgeCount_le_complete (G : Graph n) :
    G.edgeCount ≤ n * (n - 1) / 2 := by
  rw [← G.edgeCountIn_finRange]
  have h := G.edgeCountIn_le_pairBudget (List.finRange n)
  simpa [pairBudget_eq] using h

end RamseyC12
