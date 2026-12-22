module
import all Erdos556.BinomialCertificates

/-! Private #556, Christian Hissibini.
Keep the actual side and its codegrees: increasing the universe and reserve
together keeps the number of free vertices fixed. Below the mark mean, the
normalized bad count decreases. No arbitrary induced restriction is used.
-/
namespace Erdos556.ReserveMonotonicity

open FiniteReserves BinomialCertificates

theorem chooseCount_positive (n r : Nat) (room : r ≤ n) : 0 < chooseCount n r := by
  induction n generalizing r with
  | zero =>
    have : r=0 := by omega
    subst r
    exact Nat.zero_lt_one
  | succ n ih =>
    cases r with
    | zero => exact Nat.zero_lt_one
    | succ r =>
      have positive := ih r (by omega)
      simp only [chooseCount]
      omega

theorem cross_step (oldA newA oldB newB d a e b : Nat)
    (first : d*newA=a*oldA) (second : e*newB=b*oldB)
    (coefficient : a*e ≤ d*b) (positiveD : 0 < d) (positiveB : 0 < b) :
    newA*oldB ≤ oldA*newB := by
  apply Nat.le_of_mul_le_mul_left (c := d*b) ?_ (Nat.mul_pos positiveD positiveB)
  calc
    (d*b)*(newA*oldB) = (d*newA)*(b*oldB) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    _ = (a*oldA)*(e*newB) := by rw [first, ← second]
    _ = (a*e)*(oldA*newB) := by simp [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ (d*b)*(oldA*newB) := Nat.mul_le_mul_right _ coefficient

theorem fraction_coefficient (n r c j : Nat) (marks : c ≤ n) (selected : j ≤ r)
    (mean : j*(n+1) ≤ c*(r+1)) :
    (n+1-c)*(r+1) ≤ (r+1-j)*(n+1) := by
  have left : (n+1-c)*(r+1)+c*(r+1)=(n+1)*(r+1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have right : (r+1-j)*(n+1)+j*(n+1)=(r+1)*(n+1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have comm := Nat.mul_comm (n+1) (r+1)
  omega

theorem badTerm_step (n r c j : Nat) (marks : c ≤ n) (selected : j ≤ r)
    (mean : j*(n+1) ≤ c*(r+1)) :
    (chooseCount c j * chooseCount (n+1-c) (r+1-j))*chooseCount n r ≤
      (chooseCount c j * chooseCount (n-c) (r-j))*chooseCount (n+1) (r+1) := by
  have first : (r+1-j)*chooseCount (n+1-c) (r+1-j) =
      (n+1-c)*chooseCount (n-c) (r-j) := by
    simpa [show r-j+1=r+1-j by omega, show n-c+1=n+1-c by omega] using
      chooseCount_successor_mul (n-c) (r-j)
  have cross := cross_step (chooseCount (n-c) (r-j)) (chooseCount (n+1-c) (r+1-j))
    (chooseCount n r) (chooseCount (n+1) (r+1)) (r+1-j) (n+1-c) (r+1) (n+1)
    first (chooseCount_successor_mul n r) (fraction_coefficient n r c j marks selected mean)
    (by omega) (by omega)
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (chooseCount c j) cross

theorem sum_cross_bound (items : List A) (f g : A → Nat) (a b : Nat)
    (bound : ∀ x ∈ items, f x*a ≤ g x*b) :
    (items.map f).sum*a ≤ (items.map g).sum*b := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    have head := bound x (by simp)
    have tail := ih (fun y hy => bound y (by simp [hy]))
    simpa [Nat.add_mul] using Nat.add_le_add head tail

theorem badCount_step (n r c cutoff : Nat) (marks : c ≤ n) (guard : cutoff ≤ r+1)
    (mean : (cutoff-1)*(n+1) ≤ c*(r+1)) :
    badCount (n+1) (r+1) c cutoff*chooseCount n r ≤
      badCount n r c cutoff*chooseCount (n+1) (r+1) := by
  rw [badCount_unguarded _ _ _ _ (by omega), badCount_unguarded _ _ _ _ guard]
  apply sum_cross_bound
  intro j hj
  have below := List.mem_range.mp hj
  have jBound : j ≤ cutoff-1 := by omega
  apply badTerm_step n r c j marks (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right (n+1) jBound) mean

theorem cross_trans (a0 a1 a2 b0 b1 b2 : Nat)
    (first : a1*b0 ≤ a0*b1) (second : a2*b1 ≤ a1*b2) (positive : 0 < b1) :
    a2*b0 ≤ a0*b2 := by
  apply Nat.le_of_mul_le_mul_left (c := b1) ?_ positive
  have left := Nat.mul_le_mul_right b0 second
  have right := Nat.mul_le_mul_right b2 first
  have left' : b1*(a2*b0) ≤ a1*(b0*b2) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using left
  have right' : a1*(b0*b2) ≤ b1*(a0*b2) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using right
  exact Nat.le_trans left' right'

/-- Every actual larger side is covered, with the same free count n-r. -/
theorem badCount_growth (n r c cutoff t : Nat) (reserveRoom : r ≤ n) (marks : c ≤ n)
    (guard : cutoff ≤ r+1) (drift : cutoff-1 ≤ c)
    (mean : (cutoff-1)*(n+1) ≤ c*(r+1)) :
    badCount (n+t) (r+t) c cutoff*chooseCount n r ≤
      badCount n r c cutoff*chooseCount (n+t) (r+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have meanT : (cutoff-1)*(n+t+1) ≤ c*(r+t+1) := by
      have bound := Nat.add_le_add mean (Nat.mul_le_mul_right t drift)
      simpa [show n+t+1=n+1+t by omega, show r+t+1=r+1+t by omega, Nat.mul_add] using bound
    have step := badCount_step (n+t) (r+t) c cutoff (by omega) (by omega) meanT
    have trans := cross_trans (badCount n r c cutoff) (badCount (n+t) (r+t) c cutoff)
      (badCount (n+t+1) (r+t+1) c cutoff) (chooseCount n r) (chooseCount (n+t) (r+t))
      (chooseCount (n+t+1) (r+t+1)) ih step (chooseCount_positive _ _ (by omega))
    simpa [Nat.add_assoc] using trans

theorem two_family_strict_growth (n r c cp a b t : Nat)
    (reserveRoom : r ≤ n) (ordinaryMarks : c ≤ n) (pivotMarks : cp ≤ n)
    (guard : 3 ≤ r+1) (ordinaryDrift : 1 ≤ c) (pivotDrift : 2 ≤ cp)
    (ordinaryMean : n+1 ≤ c*(r+1)) (pivotMean : 2*(n+1) ≤ cp*(r+1))
    (strict : a*badCount n r c 2+b*badCount n r cp 3 < chooseCount n r) :
    a*badCount (n+t) (r+t) c 2+b*badCount (n+t) (r+t) cp 3 < chooseCount (n+t) (r+t) := by
  have ordinary := badCount_growth n r c 2 t reserveRoom ordinaryMarks (by omega)
    ordinaryDrift (by simpa using ordinaryMean)
  have pivot := badCount_growth n r cp 3 t reserveRoom pivotMarks guard pivotDrift pivotMean
  have cross : (a*badCount (n+t) (r+t) c 2+b*badCount (n+t) (r+t) cp 3)*chooseCount n r ≤
      (a*badCount n r c 2+b*badCount n r cp 3)*chooseCount (n+t) (r+t) := by
    simpa [Nat.add_mul, Nat.mul_assoc] using
      Nat.add_le_add (Nat.mul_le_mul_left a ordinary) (Nat.mul_le_mul_left b pivot)
  have strictProduct := Nat.mul_lt_mul_of_pos_right strict
    (chooseCount_positive (n+t) (r+t) (by omega))
  have finalProduct : (a*badCount (n+t) (r+t) c 2+b*badCount (n+t) (r+t) cp 3)*chooseCount n r <
      chooseCount (n+t) (r+t)*chooseCount n r :=
    Nat.lt_of_le_of_lt cross (by simpa [Nat.mul_comm] using strictProduct)
  exact Nat.lt_of_mul_lt_mul_right finalProduct

theorem two_family_fast_growth (n r c cp a b t : Nat)
    (reserveRoom : r ≤ n) (ordinaryMarks : c ≤ n) (pivotMarks : cp ≤ n)
    (guard : 3 ≤ r+1) (ordinaryDrift : 1 ≤ c) (pivotDrift : 2 ≤ cp)
    (ordinaryMean : n+1 ≤ c*(r+1)) (pivotMean : 2*(n+1) ≤ cp*(r+1))
    (strict : a*badFast n r c 2+b*badFast n r cp 3 < chooseFast n r) :
    a*badFast (n+t) (r+t) c 2+b*badFast (n+t) (r+t) cp 3 < chooseFast (n+t) (r+t) := by
  simp only [badFast_correct, chooseFast_correct] at strict ⊢
  exact two_family_strict_growth n r c cp a b t reserveRoom ordinaryMarks pivotMarks guard
    ordinaryDrift pivotDrift ordinaryMean pivotMean strict

end Erdos556.ReserveMonotonicity
