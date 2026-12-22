module
public meta import Lean.PrivateName
import all Erdos556External.OddCutBudgetArithmetic188
import Lean

/-! Christian Hissibini, private. Weakening the accepted C129 post-departure contract to the m=37–64 ramp. -/
namespace Erdos556External.OddFlexibleOverlap

open OddCutBudgetArithmetic188
set_option autoImplicit false

macro "lowerHeadOverlapFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddCutBudgetArithmetic188 name.getId))

theorem overlap_exceeds_defects (m a b : Nat) (large : 37≤m) (joint : a+b≤m) :
    cap m a+cap m b < (m-a-b)^2+sumFloor m := by
  let M : Int := m
  let A : Int := a
  let B : Int := b
  have capA := (lowerHeadOverlapFact% Erdos556External.OddCutBudgetArithmetic188.scaled) m a (by omega) (by omega : a≤m)
  have capB := (lowerHeadOverlapFact% Erdos556External.OddCutBudgetArithmetic188.scaled) m b (by omega) (by omega : b≤m)
  change _ ≤ 44*M^2+28*M+1-12*M*A+4*A+3*A^2 at capA
  change _ ≤ 44*M^2+28*M+1-12*M*B+4*B+3*B^2 at capB
  have floorScaled : 8*total m≤12*sumFloor m := by unfold sumFloor; omega
  have sum : 256*M^2+32*M ≤ 12*(sumFloor m : Int) := by
    have numerical : 256*m^2+32*m≤12*sumFloor m := by
      unfold total at floorScaled
      nlinarith only [floorScaled]
    dsimp only [M]
    exact_mod_cast numerical
  have nonnegativeM : 0≤M := by dsimp only [M]; omega
  have enough : 35≤M := by dsimp only [M]; omega
  have base := mul_nonneg nonnegativeM (show 0≤M-35 by dsimp only [M]; omega)
  have margin := mul_nonneg (show 0≤M-1 by dsimp only [M]; omega)
    (show 0≤A+B by dsimp only [A,B]; omega)
  have cross := mul_nonneg (show 0≤A by dsimp only [A]; omega)
    (show 0≤B by dsimp only [B]; omega)
  have squareA := sq_nonneg A
  have squareB := sq_nonneg B
  have strict : (cap m a : Int)+(cap m b : Int) <
      (M-A-B)^2+(sumFloor m : Int) := by
    nlinarith only [capA, capB, sum, enough, base, margin, cross, squareA, squareB]
  have size : ((m-a-b : Nat) : Int)=M-A-B := by dsimp only [M,A,B]; omega
  rw [←size] at strict
  simpa only [←Int.natCast_pow, ←Int.natCast_add, Int.ofNat_lt] using strict

#print axioms overlap_exceeds_defects

end Erdos556External.OddFlexibleOverlap
