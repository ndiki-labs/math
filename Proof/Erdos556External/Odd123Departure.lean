module
public meta import Lean.PrivateName
import all Erdos556External.OddAdaptiveDeparture
import all Erdos556External.Odd123SeparatorMargins
import all Erdos556External.Odd123ExceptionalCut
import all Erdos556External.Odd123TripleCut

/-! Christian Hissibini, private. Actual odd departure for five short
adapted indices. Reuse the minimum-cut and two-link mechanisms, using
the edge-deficit path theorem only on the exceptional small side. -/
namespace Erdos556External.Odd123Departure

open SimpleGraph Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier Odd123TwoCutCheck
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

macro "odd123Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptiveDeparture name.getId))

private theorem no_small_cut {m : Nat} (large : 123≤m) (upper : m≤127)
    (twoChecked : Odd123TwoCutCheck.verify m=true) (threeChecked : Odd123TripleCheck.verify m=true)
    {colour : EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m (max 14 (m/8)-1) colour sym c) :
    ¬∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected := by
  classical
  intro small
  have room : 2*(max 14 (m/8)-1)+1≤m := by omega
  obtain ⟨cut⟩ := minimum_cut_excluding_three (by omega) (by omega) room absence K
    (Odd123TripleCut.no_three_components large threeChecked absence K) small
  let d := degreeAfter K.vertices.length (m/8) cut.removed.ncard
  have same : max 14 (m/8)=m/8 := Nat.max_eq_right (by omega)
  have degree : degreeAfter K.vertices.length (max 14 (m/8)) cut.removed.ncard=d :=
    congrArg (fun offset => degreeAfter K.vertices.length offset cut.removed.ncard) same
  let a := Nat.card cut.A
  let b := Nat.card cut.B
  let special := exceptional m K.vertices.length cut.removed.ncard a
  have margins : b<3*(d+1) ∧ central b d≤a-2 ∧ lowerPath m a≤d ∧ (a+2≤2*d ∨ special) := by
    by_cases yes : special
    · obtain ⟨short,position,bound,_⟩ := Odd123ExceptionalCut.margins large upper cut yes
      exact ⟨short,position,bound,Or.inr yes⟩
    obtain ⟨⟨degree,short,position⟩,bound⟩ :=
      Odd123SeparatorMargins.margins large twoChecked absence K cut yes
    exact ⟨short,position,bound,Or.inl degree⟩
  obtain ⟨geodesic,position,smallLength,leftPolicy⟩ := margins
  by_cases big : 2*m+1≤a
  · rcases leftPolicy with pan | exception
    · exact absence ((odd123Fact% Erdos556External.OddAdaptiveDeparture.cycle_in_A) (by omega) cut big (by
        change a+2≤2*degreeAfter K.vertices.length (max 14 (m/8)) cut.removed.ncard
        rw [degree]
        exact pan))
    have smallA := (Odd123ExceptionalCut.margins large upper cut exception).2.2.2
    omega
  obtain ⟨links⟩ := from_minimum_cut (by omega) (by omega) room absence K cut
  obtain ⟨q,low,high,⟨right⟩⟩ :=
    (odd123Fact% Erdos556External.OddAdaptiveDeparture.bounded_right) (by omega) cut links.bDistinct.symm
      (by
        change b<3*(degreeAfter K.vertices.length (max 14 (m/8)) cut.removed.ncard+1)
        rw [degree]
        exact geodesic)
      (by
        change central b (degreeAfter K.vertices.length (max 14 (m/8)) cut.removed.ncard)≤a-2
        rw [degree]
        exact position)
      (by
        change lowerPath m a≤degreeAfter K.vertices.length (max 14 (m/8)) cut.removed.ncard
        rw [degree]
        exact smallLength)
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  let p := 2*m+1-(q+4)
  have order : Fintype.card cut.A=a := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have fits : p<Fintype.card cut.A := by rw [order];dsimp only [p,lowerPath,a] at *;omega
  have positive : 2≤p := by dsimp only [p];omega
  have leftPath : Nonempty (ComponentPath cut.A.toSimpleGraph p links.a₁ links.a₂) := by
    rcases leftPolicy with pan | exception
    · have minimum (v : cut.A) : a+2≤2*TwoPathExtension.degree cut.A.toSimpleGraph.Adj v :=
        pan.trans (Nat.mul_le_mul_left 2
          (by
            have bound := (odd123Fact% Erdos556External.OddAdaptiveDeparture.a_minimum) (by omega) cut v
            change degreeAfter K.vertices.length (max 14 (m/8)) cut.removed.ncard≤_ at bound
            rwa [degree] at bound))
      exact PanconnectedByDeletion.prescribed_path cut.A.toSimpleGraph
        (by rw [order];have bound:=cut.aOrder;have few:=cut.few;have stock:=K.lower;dsimp only [a];omega)
        (by rw [order];exact minimum) links.aDistinct positive fits
    exact Odd123ExceptionalCut.path large upper absence cut exception
      links.aDistinct positive (by simpa only [order] using fits)
  obtain ⟨left⟩ := leftPath
  exact absence (closes_cycle K cut links left right (by dsimp only [p];omega))

theorem from_core {m : Nat} (large : 123≤m) (upper : m≤127)
    (twoChecked : Odd123TwoCutCheck.verify m=true) (threeChecked : Odd123TripleCheck.verify m=true)
    (colour : EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (max 14 (m/8)-1) colour sym c) : InitialData (m := m) colour c :=
  OddAdaptiveDeparture.from_core_excluding_small (by omega) colour sym c absence K
    (no_small_cut large upper twoChecked threeChecked absence K)

#print axioms from_core

end Erdos556External.Odd123Departure
