module
import all RamseyC12.Counting

namespace RamseyC12

theorem Graph.degree_sum (G : Graph n) (xs : List (Fin n)) :
    (xs.map (G.degreeIn xs)).sum = 2 * G.edgeCountIn xs := by
  induction xs with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have hcol (l : List (Fin n)) :
        (l.map (G.degreeIn (x :: xs))).sum =
          (l.map (G.degreeIn xs)).sum + G.degreeIn l x := by
      induction l with
      | nil => simp [Graph.degreeIn]
      | cons y ys ih' =>
        simp only [List.map_cons, List.sum_cons, ih']
        have hy : G.degreeIn (x :: xs) y = G.degreeIn xs y +
            (if G.adj x y then 1 else 0) := by
          simp [Graph.degreeIn, List.countP_cons, G.symm y x]
        have hx : G.degreeIn (y :: ys) x = G.degreeIn ys x +
            (if G.adj x y then 1 else 0) := by
          simp [Graph.degreeIn, List.countP_cons]
        rw [hy, hx]
        omega
    have hself : G.degreeIn (x :: xs) x = G.degreeIn xs x := by
      simp [Graph.degreeIn, G.loopless]
    simp only [List.map_cons, List.sum_cons, Graph.edgeCountIn, hself, hcol xs, ih]
    omega

theorem Graph.degree_sum_all (G : Graph n) :
    ((List.finRange n).map G.degree).sum = 2 * G.edgeCount := by
  change ((List.finRange n).map (G.degreeIn (List.finRange n))).sum = 2 * G.edgeCount
  rw [← G.edgeCountIn_finRange]
  exact G.degree_sum (List.finRange n)

def sumSquares : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSquares xs

private theorem int_mul_two (x : Int) : x * 2 = x + x := by
  have h := Int.mul_add x 1 1
  simpa using h

theorem int_square_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem sumSquares_nonneg (xs : List Int) : 0 ≤ sumSquares xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := int_square_nonneg x
    simp only [sumSquares]
    omega

theorem squared_deviation_sum (x : Int) (xs : List Int) :
    sumSquares (xs.map fun y => x - y) =
      (xs.length : Int) * (x * x) - 2 * (x * xs.sum) + sumSquares xs := by
  induction xs with
  | nil => simp [sumSquares]
  | cons y ys ih =>
    simp only [List.map_cons, sumSquares, List.length_cons, List.sum_cons, ih,
      Int.natCast_add, Int.natCast_one]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_assoc]
    simp only [Int.mul_one, int_mul_two, Int.mul_add]
    omega

/-- Cauchy--Schwarz for finite integer lists, by an exact variance identity. -/
theorem integer_cauchy (xs : List Int) :
    xs.sum * xs.sum ≤ (xs.length : Int) * sumSquares xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hdev := sumSquares_nonneg (xs.map fun y => x - y)
    rw [squared_deviation_sum] at hdev
    simp only [List.sum_cons, List.length_cons, sumSquares,
      Int.natCast_add, Int.natCast_one]
    have identity :
        ((xs.length : Int) + 1) * (x * x + sumSquares xs) -
          (x + xs.sum) * (x + xs.sum) =
        ((xs.length : Int) * sumSquares xs - xs.sum * xs.sum) +
          ((xs.length : Int) * (x * x) - 2 * (x * xs.sum) + sumSquares xs) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_assoc]
      simp only [Int.mul_one, int_mul_two, Int.mul_add]
      omega
    omega

end RamseyC12
