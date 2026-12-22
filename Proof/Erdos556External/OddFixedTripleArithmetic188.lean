module
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Christian Hissibini, private. A symbolic budget for three pieces of
the fixed odd ramp. The piece orders are measured after adding back the
true separator. -/
namespace Erdos556External.OddFixedTripleArithmetic188

set_option autoImplicit false

private theorem far_surplus {m d : ℚ} (large : 184≤m) (far : 5*m/4≤d) :
    60*m < 22*d+d^2/8 := by
  have nonnegative : 0≤d+5*m/4 := by linarith
  have quadratic : (5*m/4)^2≤d^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr far) nonnegative]
  have strong : 0<(25*m-4160)*m := mul_pos (by linarith) (by linarith)
  nlinarith only [quadratic,far,strong]

private theorem near_surplus {m d : ℚ} (large : 184≤m) :
    0<m^2-90*m+(22-m/2)*d+d^2/8 := by
  have identity : m^2-90*m+(22-m/2)*d+d^2/8 =
      (d-2*m+88)^2/8 + (m-184)^2/2 + 138*(m-184)+7496 := by ring
  rw [identity]
  have : 0≤m-184 := sub_nonneg.mpr large
  positivity

theorem no_three_groups (m s j a b c cap ea eb ec : ℚ)
    (large : 184≤m) (lower : 4*m+1≤s) (upper : s≤8*m+1)
    (smallSeparator : j≤30) (ordered : a≤b ∧ b≤c)
    (total : a+b+c=s+2*j) (sideA : s/4+24≤a) (sideB : s/4+24≤b)
    (ramp : m*s+22*(s-4*m)+(s-4*m)^2/8≤cap)
    (linearA : a<4*m → ea≤m*a) (linearB : b<4*m → eb≤m*b)
    (linearC : c<4*m → ec≤m*c)
    (shortA : m≤a → a≤3*m → ea≤3*m*a/2-m^2)
    (shortB : m≤b → b≤3*m → eb≤3*m*b/2-m^2)
    (shortC : m≤c → c≤3*m → ec≤3*m*c/2-m^2)
    (longC : 4*m≤c → ec+(m+22)*(s-c)≤cap) :
    ea+eb+ec<cap := by
  have mNonnegative : 0≤m := by linarith
  have cUpper : c≤s/2+12 := by linarith
  have bShort : b<4*m := by
    by_contra! tooLarge
    have last := tooLarge.trans ordered.2
    linarith
  have aBound := linearA (ordered.1.trans_lt bShort)
  have bBound := linearB bShort
  have tax := mul_le_mul_of_nonneg_left smallSeparator mNonnegative
  have combined : m*(a+b+c)=m*s+2*(m*j) := by rw [total];ring
  by_cases cLong : 4*m≤c
  · have above : 4*m-24≤s-c := by linarith
    have difference : m*(s-c)=m*s-m*c := by ring
    have expand : m*(a+b+c)=m*a+m*b+m*c := by ring
    have sum : m*a+m*b=m*(s-c)+2*(m*j) := by linarith only [combined,difference,expand]
    have gap : m*a+m*b<(m+22)*(s-c) := by
      have unfoldR : (m+22)*(s-c)=m*(s-c)+22*(s-c) := by ring
      linarith only [sum,tax,above,unfoldR,large]
    linarith only [aBound,bBound,gap,longC cLong]
  by_cases far : 5*m/4≤s-4*m
  · have cBound := linearC (lt_of_not_ge cLong)
    have gap := far_surplus large far
    have expand : m*(a+b+c)=m*a+m*b+m*c := by ring
    linarith only [aBound,bBound,cBound,combined,expand,tax,gap,ramp]
  have aStock : m≤a := by linarith
  have bStock : m≤b := aStock.trans ordered.1
  have cStock : m≤c := bStock.trans ordered.2
  have cSmall : c≤3*m := by linarith
  have totalEdges := add_le_add (add_le_add
    (shortA aStock (ordered.1.trans (ordered.2.trans cSmall)))
    (shortB bStock (ordered.2.trans cSmall))) (shortC cStock cSmall)
  have expand : 3*m*a/2-m^2+(3*m*b/2-m^2)+(3*m*c/2-m^2) =
      3*(m*(a+b+c))/2-3*m^2 := by ring
  rw [expand,combined] at totalEdges
  have gap := near_surplus (d := s-4*m) large
  nlinarith only [totalEdges,tax,gap,ramp]

#print axioms no_three_groups

end Erdos556External.OddFixedTripleArithmetic188
