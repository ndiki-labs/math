module
import all Odd62LateCutArithmetic

/-! Check one worst-case separator for each order. Take the smaller
shore as the row index and increase the larger to make the union size
sum s+29. This uses monotonicity of the exact cap. -/
namespace Erdos556External.Odd62LateCutCheck

open Odd62Ramp Odd62LateCuts Odd62LateCutArithmetic
set_option autoImplicit false
set_option maxRecDepth 32768

def row (m s : Nat) : Bool :=
  let lo := (s+3)/4+9
  let hi := (s+29)/2
  (List.range (hi-lo+1)).all fun i=>
    let a := lo+i
    decide (fastCap m a+fastCap m (s+29-a)≤fastCap m s)

def verify (m : Nat) : Bool :=
  (List.range (8*m+2-265)).all fun i=>row m (265+i)

theorem checked {m : Nat} (lo : 62≤m) (hi : m≤63) (pass : verify m=true) :
    CutCertificate m := by
  intro s a b late top aLower bLower aUpper bUpper total
  have index : s-265∈List.range (8*m+2-265) := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp pass (s-265) index
  change row m (265+(s-265))=true at ok
  rw [show 265+(s-265)=s by omega] at ok
  let x := min a b
  let y := max a b
  have small : (s+3)/4+9≤x := Nat.le_min.mpr ⟨aLower,bLower⟩
  have order : x≤y := (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  have sum : x+y=a+b := by
    dsimp only [x,y]
    omega
  have high : x≤(s+29)/2 := by omega
  have position : x-((s+3)/4+9)∈List.range ((s+29)/2-((s+3)/4+9)+1) :=
    List.mem_range.mpr (by omega)
  unfold row at ok
  have pair := List.all_eq_true.mp ok _ position
  simp only [show (s+3)/4+9+(x-((s+3)/4+9))=x by omega] at pair
  have roof := of_decide_eq_true pair
  have capS : exactCap m s=ceiling m s := ite_eq_right (by omega)
  rw [fast_eq lo,fast_eq lo,fast_eq lo,capS] at roof
  have increased : exactCap m y≤exactCap m (s+29-x) := mono lo (by omega)
  have mass : exactCap m a+exactCap m b=exactCap m x+exactCap m y := by
    dsimp only [x,y]
    by_cases ordered : a≤b
    · rw [Nat.min_eq_left ordered,Nat.max_eq_right ordered]
    have reverse : b≤a := by omega
    rw [Nat.min_eq_right reverse,Nat.max_eq_left reverse,Nat.add_comm]
  rw [mass]
  omega

#print axioms checked
end Erdos556External.Odd62LateCutCheck
