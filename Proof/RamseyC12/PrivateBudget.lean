module
import all RamseyC12.FourCycles

namespace RamseyC12

theorem sum_map_le (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem pairSum_le (xs : List α) (f g : α → α → Nat)
    (h : ∀ u ∈ xs, ∀ v ∈ xs, f u v ≤ g u v) : pairSum xs f ≤ pairSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons u xs ih =>
    have row := sum_map_le xs (f u) (g u) (fun v hv => h u (by simp) v (by simp [hv]))
    have tail := ih (fun v hv w hw => h v (by simp [hv]) w (by simp [hw]))
    simp only [pairSum]
    omega

theorem pairSum_mul (xs : List α) (c : Nat) (f : α → α → Nat) :
    pairSum xs (fun u v => c * f u v) = c * pairSum xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [pairSum, sum_map_mul, ih, Nat.mul_add]

theorem Graph.weighted_degree_sum (G : Graph n) (xs : List (Fin n)) (w : Fin n → Nat) :
    pairSum xs (fun u v => if G.adj u v then w u + w v else 0) =
      (xs.map fun u => w u * G.degreeIn xs u).sum := by
  have row (u : Fin n) (ys : List (Fin n)) :
      (ys.map fun v => if G.adj u v then w u + w v else 0).sum =
      w u * G.degreeIn ys u + (ys.map fun v => if G.adj u v then w v else 0).sum := by
    induction ys with
    | nil => simp [Graph.degreeIn]
    | cons v ys ih =>
      simp only [List.map_cons, List.sum_cons, Graph.degreeIn, List.countP_cons] at *
      cases G.adj u v <;> simp [Nat.mul_add, ih] <;> omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have col : (xs.map fun y => w y * G.degreeIn (x :: xs) y).sum =
        (xs.map fun y => w y * G.degreeIn xs y).sum +
          (xs.map fun y => if G.adj x y then w y else 0).sum := by
      have eq : (fun y => w y * G.degreeIn (x :: xs) y) =
          (fun y => w y * G.degreeIn xs y + if G.adj x y then w y else 0) := by
        funext y
        simp only [Graph.degreeIn, List.countP_cons, G.symm y x]
        cases G.adj x y <;> simp [Nat.mul_add]
      rw [eq, sum_map_add]
    have self : G.degreeIn (x :: xs) x = G.degreeIn xs x := by
      simp [Graph.degreeIn, G.loopless]
    simp only [pairSum, row, ih, List.map_cons, List.sum_cons, col, self]
    omega

theorem Graph.degree_weighted_edges (G : Graph n) :
    pairSum (List.finRange n) (fun u v => if G.adj u v then G.degree u + G.degree v else 0) =
      ((List.finRange n).map fun u => G.degree u * G.degree u).sum :=
  G.weighted_degree_sum (List.finRange n) G.degree

/-- Exact graph-theoretic input still required from the bipartite path bound.
The private parts have orders d(u)-1 and d(v)-1, so its bound is
4(d(u)+d(v)-10), written without truncated subtraction. -/
def Graph.PrivateCutBudget (G : Graph n) : Prop :=
  ∀ u v, G.adj u v = true →
    (G.privateCut u v).edgeCount + 40 ≤ 4 * (G.degree u + G.degree v)

theorem Graph.private_edge_upper (G : Graph n) (budget : G.PrivateCutBudget) :
    G.privateEdgeSum + 40 * G.edgeCount ≤
      4 * ((List.finRange n).map fun u => G.degree u * G.degree u).sum := by
  let xs := List.finRange n
  let left (u v : Fin n) := if G.adj u v then (G.privateCut u v).edgeCount + 40 else 0
  let right (u v : Fin n) := if G.adj u v then 4 * (G.degree u + G.degree v) else 0
  have upper : pairSum xs left ≤ pairSum xs right := by
    apply pairSum_le
    intro u hu v hv
    cases edge : G.adj u v
    · simp [left, right, edge]
    · simpa [left, right, edge] using budget u v edge
  have leftEq : left = (fun u v =>
      (if G.adj u v then (G.privateCut u v).edgeCount else 0) +
      40 * (if G.adj u v then 1 else 0)) := by
    funext u v
    cases edge : G.adj u v <;> simp [left, edge]
  have rightEq : right = (fun u v => 4 * (if G.adj u v then G.degree u + G.degree v else 0)) := by
    funext u v
    cases edge : G.adj u v <;> simp [right, edge]
  rw [leftEq, rightEq, pairSum_add, pairSum_mul, pairSum_mul] at upper
  have edges : pairSum xs (fun u v => if G.adj u v then 1 else 0) = G.edgeCount := by
    rw [← G.edgeCountIn_pairSum, G.edgeCountIn_finRange]
  rw [edges, G.degree_weighted_edges] at upper
  exact upper

/-- Double counting plus the private-cut bound gives precisely the upper
moment budget used by the numerical contradiction. -/
theorem Graph.wedge_upper_of_private_budget (G : Graph n) (tri : G.TriangleFree)
    (budget : G.PrivateCutBudget) :
    2 * (G.wedgeCount : Int) + 37 * G.edgeCount ≤ 21 * completePairs n := by
  have lower := G.common_pair_lower tri
  have upper := G.private_edge_upper budget
  rw [G.private_common_identity tri] at upper
  have lowerInt : 6 * (G.wedgeCount : Int) + 21 * G.edgeCount ≤
      (G.commonPairCount : Int) + 21 * pairBudget n := by exact_mod_cast lower
  have upperInt : 2 * (G.commonPairCount : Int) + 40 * G.edgeCount ≤
      4 * (((List.finRange n).map fun u => G.degree u * G.degree u).sum : Int) := by
    exact_mod_cast upper
  have squares : (((List.finRange n).map fun u => G.degree u * G.degree u).sum : Int) =
      sumSquares G.integerDegrees := by
    rw [cast_nat_sum]
    simp only [List.map_map, Function.comp_def, Int.natCast_mul, Graph.integerDegrees]
    have identity (xs : List (Fin n)) :
        (xs.map fun u => (G.degree u : Int) * G.degree u).sum =
          sumSquares (xs.map fun u => (G.degree u : Int)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [sumSquares, ih]
    exact identity _
  rw [squares] at upperInt
  have moment := G.wedge_moment
  have pairs : (pairBudget n : Int) = completePairs n := by
    exact congrArg (fun k : Nat => (k : Int)) (pairBudget_eq n)
  rw [pairs] at lowerInt
  omega

end RamseyC12
