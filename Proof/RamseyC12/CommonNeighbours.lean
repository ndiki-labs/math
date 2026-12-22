module
import all RamseyC12.Wedges
import all RamseyC12.PrivateCuts

namespace RamseyC12

/-- Sum a symmetric pair statistic over each unordered pair exactly once. -/
def pairSum (xs : List α) (f : α → α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (rest.map (f x)).sum + pairSum rest f

theorem sum_map_zero (xs : List α) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih

theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_sum_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [sum_map_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [sum_map_add]

theorem pairSum_sum_comm (xs : List α) (ys : List β) (f : β → α → α → Nat) :
    pairSum xs (fun u v => (ys.map fun y => f y u v).sum) =
      (ys.map fun y => pairSum xs (f y)).sum := by
  induction xs with
  | nil => simp [pairSum, sum_map_zero]
  | cons x xs ih =>
    simp only [pairSum, ih]
    rw [sum_map_sum_comm, ← sum_map_add]

theorem pairSum_double (xs : List α) (f : α → α → Nat)
    (symm : ∀ x y, f x y = f y x) (diag : ∀ x, f x x = 0) :
    (xs.map fun x => (xs.map (f x)).sum).sum = 2 * pairSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have row : (xs.map fun y => f y x).sum = (xs.map (f x)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      exact symm y x
    simp only [List.map_cons, List.sum_cons, diag, Nat.zero_add, pairSum]
    rw [sum_map_add, row, ih]
    omega

theorem pairSum_add (xs : List α) (f g : α → α → Nat) :
    pairSum xs (fun x y => f x y + g x y) = pairSum xs f + pairSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pairSum, sum_map_add, ih]; omega

theorem pairSum_pairSum_comm (xs : List α) (ys : List β)
    (f : α → α → β → β → Nat) :
    pairSum xs (fun u v => pairSum ys (f u v)) =
      pairSum ys (fun x y => pairSum xs (fun u v => f u v x y)) := by
  induction xs with
  | nil =>
    have zero : pairSum ys (fun _ _ => 0) = 0 := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [pairSum, sum_map_zero, ih]
    exact zero.symm
  | cons u xs ih =>
    simp only [pairSum, ih]
    rw [← pairSum_sum_comm, ← pairSum_add]

theorem sum_indicator (xs : List α) (p : α → Bool) :
    (xs.map fun x => if p x then 1 else 0).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.countP_cons, ih]; split <;> omega

theorem pairSum_indicator (xs : List α) (p : α → Bool) :
    pairSum xs (fun x y => if p x && p y then 1 else 0) =
      pairBudget (xs.countP p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairSum, List.countP_cons]
    cases hx : p x
    · simpa [hx, sum_map_zero] using ih
    · simp only [Bool.true_and, sum_indicator, ih, ↓reduceIte]
      change xs.countP p + pairBudget (xs.countP p) = pairBudget (Nat.succ (xs.countP p))
      rw [pairBudget]
      omega

def Graph.commonDegree (G : Graph n) (u v : Fin n) : Nat :=
  (List.finRange n).countP (fun x => G.adj u x && G.adj v x)

def Graph.commonPairCount (G : Graph n) : Nat :=
  pairSum (List.finRange n) (fun u v => pairBudget (G.commonDegree u v))

/-- Every two-edge wedge has a unique unordered pair of endpoints. -/
theorem Graph.common_degree_sum (G : Graph n) :
    pairSum (List.finRange n) G.commonDegree = G.wedgeCount := by
  unfold Graph.commonDegree
  have eq : (fun u v => (List.finRange n).countP (fun x => G.adj u x && G.adj v x)) =
      (fun u v => ((List.finRange n).map fun x => if G.adj u x && G.adj v x then 1 else 0).sum) := by
    funext u v
    exact (sum_indicator _ _).symm
  rw [eq]
  rw [pairSum_sum_comm]
  unfold Graph.wedgeCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  have eq : (fun u v => if G.adj u x && G.adj v x then 1 else 0) =
      (fun u v => if G.adj x u && G.adj x v then 1 else 0) := by
    funext u v
    rw [G.symm u x, G.symm v x]
  rw [eq]
  exact pairSum_indicator (List.finRange n) (G.adj x)

theorem pairBudget_convex (j : Nat) : 6 * j ≤ pairBudget j + 21 := by
  have small : ∀ j : Fin 7, 6 * j.val ≤ pairBudget j.val + 21 := by decide
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : j + 1 < 7
    · exact small ⟨j + 1, h⟩
    · simp only [pairBudget]
      omega

theorem Graph.commonDegree_zero_of_edge (G : Graph n) (tri : G.TriangleFree)
    (u v : Fin n) (uv : G.adj u v = true) : G.commonDegree u v = 0 := by
  unfold Graph.commonDegree
  apply List.countP_eq_zero.mpr
  intro x hx
  intro both
  obtain ⟨ux, vx⟩ := Bool.and_eq_true_iff.mp both
  have xu := (G.symm x u).trans ux
  have absent := tri u v x uv vx
  rw [absent] at xu
  contradiction

theorem pairSum_convex (G : Graph n) (tri : G.TriangleFree) (xs : List (Fin n)) :
    6 * pairSum xs G.commonDegree + 21 * G.edgeCountIn xs ≤
      pairSum xs (fun u v => pairBudget (G.commonDegree u v)) + 21 * pairBudget xs.length := by
  have row (u : Fin n) (ys : List (Fin n)) :
      6 * (ys.map (G.commonDegree u)).sum + 21 * G.degreeIn ys u ≤
        (ys.map fun v => pairBudget (G.commonDegree u v)).sum + 21 * ys.length := by
    induction ys with
    | nil => simp [Graph.degreeIn]
    | cons v ys ih =>
      have h : 6 * G.commonDegree u v + (if G.adj u v then 21 else 0) ≤
          pairBudget (G.commonDegree u v) + 21 := by
        cases edge : G.adj u v
        · simpa [edge] using pairBudget_convex (G.commonDegree u v)
        · simp [G.commonDegree_zero_of_edge tri u v edge, pairBudget]
      simp only [List.map_cons, List.sum_cons, Graph.degreeIn, List.countP_cons,
        List.length_cons, Nat.mul_add] at *
      split at h <;> split <;> simp_all <;> omega
  induction xs with
  | nil => simp [pairSum, Graph.edgeCountIn, pairBudget]
  | cons x xs ih =>
    have h := row x xs
    simp only [pairSum, Graph.edgeCountIn, List.length_cons, pairBudget, Nat.mul_add]
    omega

/-- Integer convexity on the common-neighbour counts, with adjacent endpoint
pairs removed using triangle-freeness. -/
theorem Graph.common_pair_lower (G : Graph n) (tri : G.TriangleFree) :
    6 * G.wedgeCount + 21 * G.edgeCount ≤ G.commonPairCount + 21 * pairBudget n := by
  have h := pairSum_convex G tri (List.finRange n)
  simpa only [G.common_degree_sum, G.edgeCountIn_finRange, List.length_finRange,
    Graph.commonPairCount] using h

end RamseyC12
