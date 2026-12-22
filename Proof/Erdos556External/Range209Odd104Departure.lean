module
import all Erdos556External.Range209Odd104Right
import all Erdos556External.Odd104ExceptionalCut
import all Erdos556External.Odd104TwoCutBudget
import all Erdos556External.Range209Odd104TripleCut
import all Erdos556External.OddAdaptiveBicycle
import all Erdos556External.OddAdaptiveBipartitePaths
import all Erdos556External.VariableInitialRecruitment

/-! Christian Hissibini, private. The real low-surplus core supplies
the departure by its actual separators or the 30-connected argument. -/
namespace Erdos556External.Range209Odd104Departure

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier ActualOddBase
open Odd104TwoCutCertificate
set_option autoImplicit false

private noncomputable abbrev d {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m 12 colour sym c} (cut : FirstSeparator K) : Nat :=
  degreeAfter K.vertices.length 13 cut.removed.ncard

private theorem cycle_in_A {m : Nat} (large : 104≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m 12 colour sym c} (cut : FirstSeparator K)
    (big : 2*m+1≤Nat.card cut.A) (pan : Nat.card cut.A+2≤2*d cut) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let A := cut.A
  change 2*m+1≤Nat.card A at big
  letI : Fintype A := Fintype.ofFinite A
  let H := A.toSimpleGraph
  let e := Fintype.equivFin A
  obtain ⟨x⟩ := A.connected_toSimpleGraph.nonempty
  have minimum : ∀ y, Nat.card A+2≤2*TwoPathExtension.degree H.Adj y := by
    intro y
    have point := Range209Odd104Right.left_minimum cut y
    exact pan.trans (Nat.mul_le_mul_left 2 point)
  have someEdge : ∃ y,H.Adj x y := by
    by_contra! absent
    have no : IsEmpty {y // H.Adj x y} := ⟨fun y => absent y.val y.property⟩
    have zero : TwoPathExtension.degree H.Adj x=0 := Fintype.card_eq_zero_iff.2 no
    have h := minimum x
    rw [zero] at h
    omega
  obtain ⟨y,xy⟩ := someEdge
  have size : Fintype.card A=Nat.card A := (Nat.card_eq_fintype_card (α := A)).symm
  obtain ⟨P⟩ := PanconnectedByDeletion.prescribed_path H (by rw [size];omega)
    (by rw [size];exact minimum) xy.ne (q := 2*m) (by omega) (by rw [size];omega)
  let path := BicycleCyclePair.labelledPath H P.path
  have closing : (labelled H).Adj (path.vertex ⟨2*m,by omega⟩) (path.vertex ⟨0,by omega⟩) := by
    change H.Adj (e.symm (e (P.path.vertex ⟨2*m,by omega⟩)))
      (e.symm (e (P.path.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply,P.starts,P.ends] using xy.symm
  have coloured : (labelled H).HasCycleLength (2*m+1) :=
    ⟨path.vertex,path.injective,(labelled H).cycle_embedding_of_closed_path path closing⟩
  obtain ⟨v,once,edges⟩ := coloured
  refine ⟨fun i => (e.symm (v i)).val.val.val,?_,c,fun i => (edges i).2⟩
  intro i j same
  exact once (e.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))

private theorem no_small_cut {m : Nat} (large : 104≤m) (upper : m≤110)
    (twoChecked : Odd104TwoCutCertificate.verify m=true)
    (threeChecked : Range209Odd104TripleCertificate.verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m 12 colour sym c) :
    ¬∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected := by
  classical
  intro small
  have offset : 10≤12 := by decide
  have room : 2*12+1≤m := by omega
  obtain ⟨cut⟩ := minimum_cut_excluding_three (by omega) offset room absence K
    (Range209Odd104TripleCut.no_three_components large threeChecked absence K) small
  let a := Nat.card cut.A
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  have order : Fintype.card cut.A=a := (Nat.card_eq_fintype_card (α := cut.A)).symm
  obtain ⟨links⟩ := from_minimum_cut (by omega) offset room absence K cut
  by_cases special : exceptional m K.vertices.length cut.removed.ncard a
  · obtain ⟨r,_,_,geodesic,position,lengthFits,paths⟩ :=
      Odd104ExceptionalCut.plan large upper absence cut special
    obtain ⟨q,low,high,⟨right⟩⟩ := Range209Odd104Right.bounded large cut (a-r) links.bDistinct.symm 2 (by decide)
      geodesic (by omega) lengthFits
    let p := 2*m+1-(q+4)
    have enough : 4≤p := by dsimp only [p];omega
    have fits : p+r<a := by dsimp only [p,lowerPath] at *;omega
    obtain ⟨left⟩ := paths links.aDistinct enough fits
    exact absence (closes_cycle K cut links left right (by dsimp only [p];omega))
  obtain ⟨⟨degree,geodesic,position⟩,lengthFits⟩ :=
    Odd104TwoCutBudget.margins large twoChecked absence K cut special
  by_cases big : 2*m+1≤a
  · exact absence (cycle_in_A large cut big degree)
  obtain ⟨q,low,high,⟨right⟩⟩ :=
    Range209Odd104Right.bounded large cut a links.bDistinct.symm 0 (by decide)
      geodesic (by simpa only [Nat.sub_zero] using position) lengthFits
  let p := 2*m+1-(q+4)
  have fits : p<Fintype.card cut.A := by rw [order];dsimp only [p,lowerPath] at *;omega
  have minimum (v : cut.A) : a+2≤2*TwoPathExtension.degree cut.A.toSimpleGraph.Adj v :=
    degree.trans (Nat.mul_le_mul_left 2
      (Range209Odd104Right.left_minimum cut v))
  obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path cut.A.toSimpleGraph
    (by rw [order];have lower:=cut.aOrder;have few:=cut.few;have stock:=K.lower;dsimp only [a];omega)
    (by rw [order];exact minimum) links.aDistinct (q := p) (by dsimp only [p];omega) fits
  exact absence (closes_cycle K cut links left right (by dsimp only [p];omega))

theorem from_core {m : Nat} (large : 104≤m) (upper : m≤110)
    (twoChecked : Odd104TwoCutCertificate.verify m=true)
    (threeChecked : Range209Odd104TripleCertificate.verify m=true)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m 12 colour sym c) : InitialData (m := m) colour c := by
  apply OddAdaptiveBipartitePaths.from_connected_core (b := 13)
    (by omega : 87≤m) (by decide) (by omega) colour sym c absence K
  intro D few
  by_contra disconnected
  exact no_small_cut large upper twoChecked threeChecked absence K ⟨D,by omega,disconnected⟩

#print axioms from_core

end Erdos556External.Range209Odd104Departure
