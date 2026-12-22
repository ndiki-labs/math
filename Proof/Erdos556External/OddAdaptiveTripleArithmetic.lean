module
import all Erdos556External.OddFixedTripleArithmetic188

/-! Christian Hissibini, private. Three groups in the adaptive odd ramp.
The smallest usable offset is fifteen in the ceiling. At large orders,
the exact cap below 4m supplies the slack that a linear cap loses. -/
namespace Erdos556External.OddAdaptiveTripleArithmetic

set_option autoImplicit false

private theorem local_defect {m x e : ℚ} (large : 128≤m)
    (room : 2*m+4≤x ∧ x≤2*m+56)
    (exactCap : 2*e≤2*m*(2*m-1)+(x-2*m)*(x-2*m+1)) :
    e+4*m≤m*x := by
  let u := x-2*m
  have lo : 4≤u := by dsimp only [u];linarith [room.1]
  have hi : u≤56 := by dsimp only [u];linarith [room.2]
  have reduced := mul_nonneg (show 0≤u by linarith) (show 0≤m/2-u-1 by linarith)
  have gain := mul_nonneg (show 0≤u-4 by linarith) (show 0≤m by linarith)
  dsimp only [u] at reduced gain
  nlinarith only [exactCap,reduced,gain]

private theorem far_gap {m d : ℚ} (large : 128≤m) (far : 25*m/16≤d) :
    60*m<15*d+d^2/8 := by
  have gap := mul_nonneg (sub_nonneg.mpr far) (show 0≤d+25*m/16 by linarith)
  have anchor := mul_nonneg (show 0≤m by linarith) (sub_nonneg.mpr large)
  have positive : 0<m := by linarith
  nlinarith only [gap,anchor,far,positive]

private theorem near_gap {m d : ℚ} (large : 128≤m) :
    0<m^2-90*m+(15-m/2)*d+d^2/8 := by
  have square : m^2-90*m+(15-m/2)*d+d^2/8 =
      (d-2*m+60)^2/8+(m-128)^2/2+68*(m-128)+62 := by ring
  rw [square]
  have : 0≤m-128 := by linarith
  positivity

theorem no_three_groups (m s j a b c cap ea eb ec : ℚ)
    (large : 128≤m) (lower : 4*m+1≤s) (upper : s≤8*m+1)
    (smallSeparator : j≤30) (ordered : a≤b ∧ b≤c)
    (total : a+b+c=s+2*j) (sideA : s/4+17≤a) (sideB : s/4+17≤b)
    (ramp : m*s+15*(s-4*m)+(s-4*m)^2/8≤cap)
    (linearA : a<4*m → ea≤m*a) (linearB : b<4*m → eb≤m*b)
    (linearC : c<4*m → ec≤m*c)
    (shortA : m≤a → a≤3*m → ea≤3*m*a/2-m^2)
    (shortB : m≤b → b≤3*m → eb≤3*m*b/2-m^2)
    (shortC : m≤c → c≤3*m → ec≤3*m*c/2-m^2)
    (exactA : 2*m≤a → a≤4*m → 2*ea≤2*m*(2*m-1)+(a-2*m)*(a-2*m+1))
    (exactB : 2*m≤b → b≤4*m → 2*eb≤2*m*(2*m-1)+(b-2*m)*(b-2*m+1))
    (longC : 4*m≤c → ec+(m+15)*(s-c)≤cap) :
    ea+eb+ec≤cap := by
  have mNonnegative : 0≤m := by linarith
  have cUpper : c≤s/2+26 := by linarith
  have bShort : b<4*m := by
    by_contra! tooLarge
    have last := tooLarge.trans ordered.2
    linarith
  have aShort : a<4*m := ordered.1.trans_lt bShort
  have aBound := linearA aShort
  have bBound := linearB bShort
  have tax := mul_le_mul_of_nonneg_left smallSeparator mNonnegative
  have combined : m*(a+b+c)=m*s+2*(m*j) := by rw [total];ring
  by_cases cLong : 4*m≤c
  · have sum : m*a+m*b=m*(s-c)+2*(m*j) := by
      linarith only [combined,show m*(s-c)=m*s-m*c by ring,
        show m*(a+b+c)=m*a+m*b+m*c by ring]
    have unfoldR : (m+15)*(s-c)=m*(s-c)+15*(s-c) := by ring
    by_cases enough : 4*m≤s-c
    · linarith only [aBound,bBound,sum,tax,unfoldR,enough,longC cLong]
    have remain : 4*m-52≤s-c := by linarith
    have sNear : 8*m-52≤s := by linarith
    have aNear : 2*m+4≤a ∧ a≤2*m+56 := ⟨by linarith,by linarith⟩
    have bNear : 2*m+4≤b ∧ b≤2*m+56 := ⟨by linarith,by linarith⟩
    have saveA := local_defect large aNear (exactA (by linarith [aNear.1]) aShort.le)
    have saveB := local_defect large bNear (exactB (by linarith [bNear.1]) bShort.le)
    linarith only [saveA,saveB,sum,tax,unfoldR,remain,large,longC cLong]
  by_cases far : 25*m/16≤s-4*m
  · have cBound := linearC (lt_of_not_ge cLong)
    have discarded := far_gap large far
    have expand : m*(a+b+c)=m*a+m*b+m*c := by ring
    linarith only [aBound,bBound,cBound,combined,expand,tax,discarded,ramp]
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
  have surplus := near_gap (d := s-4*m) large
  nlinarith only [totalEdges,tax,surplus,ramp]

#print axioms no_three_groups

end Erdos556External.OddAdaptiveTripleArithmetic
