module
import all C5HighDegreeBudget

/-! Christian Hissibini, private. The augmented reserve reduces
degree nine to four physical neighbourhood profiles. -/
namespace Erdos556External.C5DegreeNineNumbers

open C5HighDegreeBudget
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev Profile (z i q t : Nat) : Prop :=
  z=0 ∧ ((i=6 ∧ q=1 ∧ t=6) ∨ (i=6 ∧ q=0 ∧ t=6) ∨
    (i=6 ∧ q=2 ∧ t=5) ∨ (i=0 ∧ q=0 ∧ t=0))

private theorem scan : ∀ (z q t : Fin 8) (i : Fin 10),
    fits 9 z.val i.val q.val t.val → 18+i.val+3*min z.val 2≤24 →
    46≤cap 9 z.val i.val q.val t.val → Profile z.val i.val q.val t.val := by decide +kernel

theorem classify (z i q t : Nat) (fitsCut : fits 9 z i q t)
    (reserve : 18+i+3*min z 2≤24) (enough : 46≤cap 9 z i q t) :
    Profile z i q t := by
  have size := fitsCut.2.1
  have inner := fitsCut.1
  exact scan ⟨z,by omega⟩ ⟨q,by omega⟩ ⟨t,by omega⟩ ⟨i,by omega⟩ fitsCut reserve enough

#print axioms classify

end Erdos556External.C5DegreeNineNumbers
