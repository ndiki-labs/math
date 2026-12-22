module
import all C13LongChordHole
import Mathlib.Data.Fintype.Card

/-! Christian Hissibini, private. Use the reflected long-chord witnesses
in the real two-colour instance on nineteen vertices. -/
namespace Erdos556External.C13BicolourNineteenCircumference

open Erdos556
open C13LongChordHole (isEdge)
set_option autoImplicit false

theorem short (colour : Erdos556.EdgeColouring 19) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (holeA holeB : Fin 19)
    (palette : ∀ u v,u≠v → ¬isEdge holeA holeB u v →
      colour u v=red ∨ colour u v=green)
    (no13 : ¬MonochromaticCycle 13 colour) (no14 : ¬MonochromaticCycle 14 colour) :
    ¬(RamseyC9.colourGraph colour symm red).HasCycleAtLeast 13 ∧
      ¬(RamseyC9.colourGraph colour symm green).HasCycleAtLeast 13 := by
  have forward (c d : Fin 3)
      (allowed : ∀ u v,u≠v → ¬isEdge holeA holeB u v → colour u v=c ∨ colour u v=d) :
      ¬(RamseyC9.colourGraph colour symm c).HasCycleAtLeast 13 := by
    rintro ⟨l,low,lab,injective,links⟩
    have high : l≤19 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective lab injective
    have mono : MonochromaticCycle l colour := ⟨lab,injective,c,fun i=>(links i).2⟩
    by_cases small : l=13
    · exact no13 (small ▸ mono)
    by_cases adjacent : l=14
    · exact no14 (adjacent ▸ mono)
    let k : Fin 5 := ⟨l-15,by omega⟩
    have index : C13LongChordHole.order k=l := by change 15+(l-15)=l;omega
    let rim (n : Nat) := ∃ f : Fin n→Fin 19,Function.Injective f ∧ ∀ i,colour (f i) (f (Erdos556.next i))=c
    have actual : rim (C13LongChordHole.order k) := by rw [index];exact ⟨lab,injective,fun i=>(links i).2⟩
    obtain ⟨f,distinct,steps⟩ := actual
    exact C13LongChordHole.excludes colour symm c d holeA holeB allowed no13 no14 k f distinct steps
  exact ⟨forward red green palette,forward green red (fun a b ne available=>(palette a b ne available).symm)⟩

#print axioms short
end Erdos556External.C13BicolourNineteenCircumference
