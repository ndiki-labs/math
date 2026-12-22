module
public meta import Lean.PrivateName
import all Erdos556External.Odd112ExceptionalRight
import all Erdos556External.Odd112ExceptionalCut
import all Erdos556External.Odd112SeparatorMargins
import all Erdos556External.Odd112TripleCut

/-! Christian Hissibini, private. The corrected separator budgets and
the cleaned exceptional paths prove the real graph departure in the
window 112–122. Both links retain their original vertices. -/
namespace Erdos556External.Odd112Departure

open SimpleGraph Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier Odd112TwoCutCertificate
set_option autoImplicit false

macro "odd112Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptiveDeparture name.getId))

private theorem no_small_cut {m : Nat} (large : 111≤m) (upper : m≤122)
    (twoChecked : Odd112TwoCutCertificate.verify m=true)
    (threeChecked : Odd112TripleCertificate.verify m=true)
    {colour : EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m ((max 14 (m/8))-1) colour sym c) :
    ¬∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected := by
  classical
  intro small
  have offset : 13≤(max 14 (m/8))-1 := by omega
  have room : 2*((max 14 (m/8))-1)+1≤m := by omega
  obtain ⟨cut⟩ := minimum_cut_excluding_three (by omega) (by omega) room absence K
    (Odd112TripleCut.no_three_components large threeChecked absence K) small
  let a := Nat.card cut.A
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  have order : Fintype.card cut.A=a := (Nat.card_eq_fintype_card (α := cut.A)).symm
  obtain ⟨links⟩ := from_minimum_cut (by omega) (by omega) room absence K cut
  by_cases special : exceptional m K.vertices.length cut.removed.ncard a
  · obtain ⟨r,_,_,geodesic,position,lengthFits,paths⟩ :=
      Odd112ExceptionalCut.plan large upper absence cut special
    obtain ⟨q,low,high,⟨right⟩⟩ := Odd112ExceptionalRight.bounded large cut (a-r)
      links.bDistinct.symm geodesic position lengthFits
    let p := 2*m+1-(q+4)
    have enough : 4≤p := by dsimp only [p];omega
    have fits : p+r<a := by dsimp only [p,lowerPath] at *;omega
    obtain ⟨left⟩ := paths links.aDistinct enough fits
    exact absence (closes_cycle K cut links left right (by dsimp only [p];omega))
  obtain ⟨⟨degree,geodesic,position⟩,lengthFits⟩ :=
    Odd112SeparatorMargins.margins large twoChecked absence K cut special
  by_cases big : 2*m+1≤a
  · exact absence ((odd112Fact% Erdos556External.OddAdaptiveDeparture.cycle_in_A) large cut big degree)
  obtain ⟨q,low,high,⟨right⟩⟩ :=
    (odd112Fact% Erdos556External.OddAdaptiveDeparture.bounded_right) large cut links.bDistinct.symm
      geodesic position lengthFits
  let p := 2*m+1-(q+4)
  have fits : p<Fintype.card cut.A := by rw [order];dsimp only [p,lowerPath] at *;omega
  have minimum (v : cut.A) : a+2≤2*TwoPathExtension.degree cut.A.toSimpleGraph.Adj v :=
    degree.trans (Nat.mul_le_mul_left 2
      ((odd112Fact% Erdos556External.OddAdaptiveDeparture.a_minimum) large cut v))
  obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path cut.A.toSimpleGraph
    (by rw [order];have lower:=cut.aOrder;have few:=cut.few;have stock:=K.lower;dsimp only [a];omega)
    (by rw [order];exact minimum) links.aDistinct (q := p) (by dsimp only [p];omega) fits
  exact absence (closes_cycle K cut links left right (by dsimp only [p];omega))

theorem from_core {m : Nat} (large : 111≤m) (upper : m≤122)
    (twoChecked : Odd112TwoCutCertificate.verify m=true)
    (threeChecked : Odd112TripleCertificate.verify m=true)
    (colour : EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m ((max 14 (m/8))-1) colour sym c) : InitialData (m := m) colour c :=
  OddAdaptiveDeparture.from_core_excluding_small large colour sym c absence K
    (no_small_cut large upper twoChecked threeChecked absence K)

#print axioms from_core

end Erdos556External.Odd112Departure
