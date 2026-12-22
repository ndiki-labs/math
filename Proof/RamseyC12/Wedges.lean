module
import all RamseyC12.SecondMoment
import all RamseyC12.TriangleArithmetic

namespace RamseyC12

theorem cast_nat_sum (xs : List Nat) :
    (xs.sum : Int) = (xs.map fun x : Nat => (x : Int)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Int.natCast_add]

theorem pairBudget_square (n : Nat) : 2 * pairBudget n + n = n * n := by
  have h := pairBudget_double n
  by_cases hz : n = 0
  · subst n; rfl
  have hge : n ≤ n * n := by
    calc n = n * 1 := by omega
         _ ≤ n * n := Nat.mul_le_mul_left n (by omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at h
  omega

theorem wedge_moment (xs : List Nat) :
    2 * ((xs.map pairBudget).sum : Int) =
      sumSquares (xs.map fun x : Nat => (x : Int)) - (xs.sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := congrArg (fun x : Nat => (x : Int)) (pairBudget_square x)
    simp only [Int.natCast_add, Int.natCast_mul] at hx
    simp only [List.map_cons, List.sum_cons, sumSquares, Int.natCast_add, Int.mul_add]
    omega

/-- Number of unordered pairs of neighbours sharing a specified centre. -/
def Graph.wedgeCount (G : Graph n) : Nat :=
  ((List.finRange n).map fun v => pairBudget (G.degree v)).sum

def Graph.integerDegrees (G : Graph n) : List Int :=
  (List.finRange n).map fun v => (G.degree v : Int)

theorem Graph.integerDegrees_sum (G : Graph n) :
    G.integerDegrees.sum = 2 * (G.edgeCount : Int) := by
  have h := congrArg (fun x : Nat => (x : Int)) G.degree_sum_all
  rw [cast_nat_sum] at h
  simpa [Graph.integerDegrees, List.map_map, Int.natCast_mul, Function.comp_def] using h

theorem Graph.wedge_moment (G : Graph n) :
    2 * (G.wedgeCount : Int) =
      sumSquares G.integerDegrees - 2 * (G.edgeCount : Int) := by
  have h := RamseyC12.wedge_moment ((List.finRange n).map G.degree)
  rw [G.degree_sum_all] at h
  simpa [Graph.wedgeCount, Graph.integerDegrees, List.map_map, Int.natCast_mul,
    Function.comp_def] using h

/-- The Cauchy lower budget is now a theorem about the graph itself. -/
theorem Graph.wedge_cauchy (G : Graph n) :
    2 * ((G.edgeCount : Int) * (G.edgeCount : Int)) - (n : Int) * G.edgeCount ≤
      (n : Int) * G.wedgeCount := by
  have hc := integer_cauchy G.integerDegrees
  have hl : G.integerDegrees.length = n := by simp [Graph.integerDegrees]
  rw [hl, G.integerDegrees_sum] at hc
  have hm := G.wedge_moment
  have hs : sumSquares G.integerDegrees =
      2 * (G.wedgeCount : Int) + 2 * (G.edgeCount : Int) := by omega
  rw [hs] at hc
  have heq : (2 * (G.edgeCount : Int)) * (2 * (G.edgeCount : Int)) =
      4 * ((G.edgeCount : Int) * (G.edgeCount : Int)) := by
    calc (2 * (G.edgeCount : Int)) * (2 * (G.edgeCount : Int)) =
           (2 * 2) * ((G.edgeCount : Int) * (G.edgeCount : Int)) := by ac_rfl
         _ = _ := rfl
  have heq' : (n : Int) * (2 * (G.wedgeCount : Int) + 2 * (G.edgeCount : Int)) =
      2 * ((n : Int) * (G.wedgeCount : Int)) + 2 * ((n : Int) * (G.edgeCount : Int)) := by
    simp [Int.mul_add, Int.mul_left_comm]
  rw [heq, heq'] at hc
  omega

/-- Only the upper cut budget remains to exclude the triangle-free branch. -/
theorem minimal_excluded_of_wedge_upper (n : Fin 46) (lo : 36 ≤ n.val)
    (G : Graph n.val) (hm : MinimalAbove ceiling G)
    (upper : 2 * (G.wedgeCount : Int) + 37 * G.edgeCount ≤ 21 * completePairs n.val) :
    False := by
  have he : triangleEdgeFloor n.val ≤ (G.edgeCount : Int) := by
    have h := hm.1
    simp only [triangleEdgeFloor]
    omega
  exact triangle_budget_impossible n lo G.edgeCount G.wedgeCount he upper G.wedge_cauchy

end RamseyC12
