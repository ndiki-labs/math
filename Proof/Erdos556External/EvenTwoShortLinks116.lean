module
import all Erdos556External.EvenSeparatorStructure116
import all Erdos556External.SeparatorGeometry

/-! Christian Hissibini. Each link uses just one actual cut vertex.
The two endpoint choices are made simultaneously on both sides. -/
namespace Erdos556External.EvenTwoShortLinks116

open Erdos556 RamseyC9 EvenRelaxedCore116 EvenSeparatorStructure116
open SeparatorGeometry (Contact)
set_option autoImplicit false

/-- The two actual paths A–S–B, each of length two. Their endpoints
are distinct on each side and their separator vertices are distinct. -/
structure TwoShortLinks {k : Nat} {colour : Erdos556.EdgeColouring (8*k-3)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    {K : Core k colour symmetric blue} (cut : FirstSeparator K) where
  s : cut.removed
  t : cut.removed
  a₁ : cut.A
  a₂ : cut.A
  b₁ : cut.B
  b₂ : cut.B
  cutDistinct : s≠t
  aDistinct : a₁≠a₂
  bDistinct : b₁≠b₂
  firstA : Contact cut.A s a₁
  secondA : Contact cut.A t a₂
  firstB : Contact cut.B s b₁
  secondB : Contact cut.B t b₂

theorem from_minimum_cut {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*k) colour) (K : Core k colour symmetric blue)
    (cut : FirstSeparator K) : Nonempty (TwoShortLinks cut) := by
  classical
  have aOrder := cut.aOrder
  have bOrder := cut.bOrder
  have few := cut.few
  have h := K.lower
  have aStock : 2≤Nat.card cut.A := by omega
  have bStock : 2≤Nat.card cut.B := by omega
  have cardinal : 1<Nat.card cut.removed := by rw [Nat.card_coe_set_eq];exact cut.atLeastTwo
  have existsDistinct : ∃ s t : cut.removed,s≠t := by
    by_contra! allEqual
    have count := Fintype.card_le_of_injective (fun _ : cut.removed => ()) (fun s t _ => allEqual s t)
    have atMostOne : Fintype.card cut.removed≤1 := by simpa using count
    rw [←Nat.card_eq_fintype_card] at atMostOne
    omega
  have anyLeft := SeparatorGeometry.meets_minimum_cut (coreGraph K) cut.removed
    cut.A cut.B cut.distinct cut.minimal
  have anyRight := SeparatorGeometry.meets_minimum_cut (coreGraph K) cut.removed
    cut.B cut.A (Ne.symm cut.distinct) cut.minimal
  have robust := EvenCutAtMostOne116.connected_after_small_removal large absence K
  have avoidLeft := SeparatorGeometry.contacts_avoid_one (coreGraph K) cut.removed
    cut.A cut.B cut.distinct aStock robust
  have avoidRight := SeparatorGeometry.contacts_avoid_one (coreGraph K) cut.removed
    cut.B cut.A (Ne.symm cut.distinct) bStock robust
  obtain ⟨s,t,unequal,⟨a₁,a₂,firstA,secondA,aDifferent⟩,⟨b₁,b₂,firstB,secondB,bDifferent⟩⟩ :=
    SeparatorGeometry.pair_on_both_sides (Contact cut.A) (Contact cut.B) existsDistinct
      anyLeft anyRight avoidLeft avoidRight
  exact ⟨⟨s,t,a₁,a₂,b₁,b₂,unequal,aDifferent,bDifferent,firstA,secondA,firstB,secondB⟩⟩

#check from_minimum_cut
#print axioms from_minimum_cut

end Erdos556External.EvenTwoShortLinks116
