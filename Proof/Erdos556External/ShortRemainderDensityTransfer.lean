module
public meta import Lean.PrivateName
import all Erdos556External.ShortRemainderFirstColour
import Lean

/-! Christian Hissibini, private. The shortened first-colour ceiling
raises the second density above the fixed ramp already at m=184.
The first-colour proof uses a true exterior of at least 2m+1 vertices. -/
namespace Erdos556External.ShortRemainderDensityTransfer

open Erdos556 RamseyC9 OddCutBudgetArithmetic188
open OddFixedActualLayerStop188 ActualBipartiteLayers VariableHereditaryCore
set_option autoImplicit false

macro "shortDefectFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddCutBudgetArithmetic188 name.getId))

private theorem longer_cap {m a : Nat} (large : 2≤m) (lower : 2≤a) (upper : a≤m) :
    cap m a≤11*m^2+m+5 := by
  let M : Int := m
  let A : Int := a
  have old := (shortDefectFact% Erdos556External.OddCutBudgetArithmetic188.scaled) m a
    (by omega) upper
  change 4*(cap m a : Int)≤44*M^2+28*M+1-12*M*A+4*A+3*A^2 at old
  have factor := mul_nonpos_of_nonneg_of_nonpos (show 0≤A-2 by dsimp only [A];omega)
    (show -12*M+3*A+10≤0 by dsimp only [A,M];omega)
  have tight : 4*(cap m a : Int)≤4*(11*M^2+M+5)+1 := by nlinarith only [old,factor]
  have cast : ((11*m^2+m+5 : Nat) : Int)=11*M^2+M+5 := by
    simp only [M,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat]
  rw [←cast] at tight
  omega

theorem first_ceiling {m : Nat} (large : 6≤m) (colour : Erdos556.EdgeColouring (8*m+1))
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (S : Stop colour c)
    (sideCap : ∀ i,(S.sides i).length≤3*m+1)
    (outsideLower : 2*m+1≤(exterior S.sides).length)
    (whole : (colourGraph colour sym c).edgeCount≤cap m ((exterior S.sides).length-2*m)) :
    (colourGraph colour sym c).edgeCount≤11*m^2+3*m+8 := by
  let p := (exterior S.sides).length
  by_cases short : p=2*m+1
  · exact ShortRemainderFirstColour.near_bound large colour sym c absence S sideCap short
  have outsideUpper : 4*p≤9*m+3 := S.smallRest
  have enough : 2≤p-2*m := by omega
  have fits : p-2*m≤m := by omega
  have bound := longer_cap (by omega : 2≤m) enough fits
  exact (whole.trans bound).trans (by omega)

def secondFloor (m : Nat) : Nat := (21*m^2+m-7)/2

theorem from_largest_and_middle {m first middle last : Nat} (large : 6≤m)
    (partition : first+middle+last=total m) (middleLarger : last≤middle)
    (ceiling : first≤11*m^2+3*m+8) : secondFloor m≤middle := by
  unfold total at partition
  unfold secondFloor
  omega

theorem second_exceeds_fixed_ramp (m : Nat) (large : 184≤m) :
    ceiling m 22 (8*m+1)<secondFloor m := by
  rw [global_value m 22 (by omega)]
  unfold secondFloor
  have square : 184*m≤m*m := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left m large
  have restore : 21*m^2+m-7+7=21*m^2+m := by omega
  simp only [pow_two,Nat.mul_assoc] at restore ⊢
  omega

theorem old_medium_le_second (m : Nat) (large : 2≤m) :
    OddFixedLayerGrowth188.medium m≤secondFloor m := by
  unfold OddFixedLayerGrowth188.medium secondFloor
  omega

#print axioms first_ceiling
#print axioms from_largest_and_middle
#print axioms second_exceeds_fixed_ramp

end Erdos556External.ShortRemainderDensityTransfer
