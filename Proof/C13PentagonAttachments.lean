module
import all C13ExteriorRimSplice

/-! Christian Hissibini, private. Every pair of attachments to a
pentagon has an even arc, including the zero-length arc through a
shared anchor. A prescribed odd return closes the actual C13. -/
namespace Erdos556External.C13PentagonAttachments

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

private theorem even_arc (a b : Fin 5) :
    ∃ d : Fin 5,d.val%2=0 ∧ (cycleStep a d.val=b ∨ cycleStep b d.val=a) := by
  revert a b
  decide +kernel

theorem close {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r)
    {x y : Fin (n-5)} (xAttached : 0<E.contact x) (yAttached : 0<E.contact y)
    (returns : ∀ l : Nat,7≤l → l≤11 → l%2=1 →
      Nonempty ((relation E.graph).SimplePath l x y)) :
    G.ContainsCycle 13 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp xAttached
  obtain ⟨b,hb⟩ := Finset.card_pos.mp yAttached
  obtain ⟨d,even,h⟩ := even_arc a b
  have small := d.isLt
  obtain ⟨P⟩ := returns (11-d.val) (by omega) (by omega) (by omega)
  have length : d.val+1+(11-d.val)+1=13 := by omega
  rw [←length]
  rcases h with ab | ba
  · exact C13ExteriorRimSplice.along_exterior G r E small a P.reverse (ab.symm ▸ hb) ha
  exact C13ExteriorRimSplice.along_exterior G r E small b P (ba.symm ▸ ha) hb

set_option pp.fullNames true in
#check @close
#print axioms close

end Erdos556External.C13PentagonAttachments
