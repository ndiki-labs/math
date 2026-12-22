module
import all Erdos556External.OddCutBudgetArithmetic188

namespace Erdos556External.C39TwoCutNumbers

open OddCutBudgetArithmetic188
set_option autoImplicit false

def limit (a : Nat) : Nat := if a=1 then 4016 else cap 19 a

theorem first_second_counts {a b c : Nat}
    (partition : a+b+c=total 19) (ordered : c≤b) :
    (a≤4016 → 3806≤b) ∧ (a≤cap 19 2 → 3817≤b) ∧ (a≤cap 19 3 → 3843≤b) := by
  have all : total 19=11628 := by decide +kernel
  have two : cap 19 2=3995 := by decide +kernel
  have three : cap 19 3=3943 := by decide +kernel
  rw [all] at partition
  rw [two,three]
  omega

theorem regular_overlap {a b : Nat}
    (leftLo : 1≤a) (leftHi : a≤3) (rightLo : 1≤b) (rightHi : b≤6)
    (exceptional : ¬((a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=2))) :
    limit a+limit b<(19-a-b)^2+sumFloor 19 := by
  have table := (by decide +kernel :
    ∀ u : Fin 4,∀ v : Fin 7,1≤u.val → 1≤v.val →
      ¬((u.val=1 ∧ v.val=2) ∨ (u.val=2 ∧ v.val=1) ∨ (u.val=2 ∧ v.val=2)) →
      limit u.val+limit v.val<(19-u.val-v.val)^2+sumFloor 19)
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ leftLo rightLo exceptional

theorem exceptional_overlap_deficits :
    limit 1+limit 2=(19-1-2)^2+sumFloor 19+3 ∧
    limit 2+limit 1=(19-2-1)^2+sumFloor 19+3 ∧
    limit 2+limit 2=(19-2-2)^2+sumFloor 19+13 := by decide +kernel

theorem strong_overlap {a b : Nat}
    (leftLo : 1≤a) (leftHi : a≤5) (rightLo : 1≤b) (rightHi : b≤5) :
    limit a+limit b<(20-a-b)^2+sumFloor 19 := by
  have table := (by decide +kernel :
    ∀ u v : Fin 6,1≤u.val → 1≤v.val →
      limit u.val+limit v.val<(20-u.val-v.val)^2+sumFloor 19)
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ leftLo rightLo

#print axioms strong_overlap
#print axioms first_second_counts
#print axioms regular_overlap
#print axioms exceptional_overlap_deficits
end Erdos556External.C39TwoCutNumbers
