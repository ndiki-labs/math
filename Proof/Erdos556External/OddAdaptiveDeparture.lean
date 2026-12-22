module
import all Erdos556External.OddAdaptiveSeparatorMargins
import all Erdos556External.OddAdaptiveBipartitePaths
import all Erdos556External.RootedPathByDegree
import all Erdos556External.PanconnectedByDeletion
import all Erdos556External.RootedCentralShortcut
import all Erdos556External.ShortRootedGeodesic

/-! Christian Hissibini, private. The genuine adaptive ramp departure.
Its scalar checker covers every actual separator order; the remaining
case is an actual bicycle or the prescribed paths of a real bipartition. -/
namespace Erdos556External.OddAdaptiveDeparture

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier ActualOddBase
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

private noncomputable abbrev d {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K) : Nat :=
  degreeAfter K.vertices.length ((max 14 (m/8))) cut.removed.ncard

private theorem a_minimum {m : Nat} (large : 111≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K) (v : cut.A) :
    d cut≤@TwoPathExtension.degree cut.A (Fintype.ofFinite cut.A) cut.A.toSimpleGraph.Adj v := by
  have minimum := cut.aDegree v
  unfold d degreeAfter
  omega

private theorem b_minimum {m : Nat} (large : 111≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K) (v : cut.B) :
    d cut≤@TwoPathExtension.degree cut.B (Fintype.ofFinite cut.B) cut.B.toSimpleGraph.Adj v := by
  have minimum := cut.bDegree v
  unfold d degreeAfter
  omega

private theorem bounded_right {m : Nat} (large : 111≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K) {x y : cut.B} (distinct : x≠y)
    (geodesic : Nat.card cut.B<3*(d cut+1))
    (position : central (Nat.card cut.B) (d cut)≤Nat.card cut.A-2)
    (smallLength : lowerPath m (Nat.card cut.A)≤d cut) :
    ∃ q : Nat,lowerPath m (Nat.card cut.A)≤q ∧ q≤2*m-5 ∧
      Nonempty (ComponentPath cut.B.toSimpleGraph q x y) := by
  classical
  let B := cut.B
  letI : Fintype B := Fintype.ofFinite B
  let G := B.toSimpleGraph
  let ell := lowerPath m (Nat.card cut.A)
  let h := central (Nat.card B) (d cut)
  have size : Fintype.card B=Nat.card B := (Nat.card_eq_fintype_card (α := B)).symm
  have minimum : ∀ v,d cut≤TwoPathExtension.degree G.Adj v := b_minimum large cut
  have general : 1≤ell := by dsimp only [ell,lowerPath];omega
  by_cases one : ell=1
  · obtain ⟨q,positive,bound,route⟩ := ShortRootedGeodesic.short G B.connected_toSimpleGraph
      distinct minimum (by rw [size];exact geodesic)
    exact ⟨q,by omega,by omega,route⟩
  have fits : ell<Fintype.card B := by
    have depth := minimum x
    have cap : TwoPathExtension.degree G.Adj x<Fintype.card B := by
      rw [size]
      exact SeparatorGeometry.degree_below_order G x
    omega
  obtain ⟨P,valid,length⟩ := RootedPathByDegree.rooted G cut.bConnected distinct fits
    (fun v _ _ => smallLength.trans (minimum v))
  let admissible := fun q => ell≤q ∧ Nonempty (ComponentPath G q x y)
  have existsFirst : ∃ q,admissible q := ⟨P.length,length,⟨ShortRootedGeodesic.of_walk P valid⟩⟩
  let p := Nat.find existsFirst
  obtain ⟨lo,⟨Q⟩⟩ : admissible p := Nat.find_spec existsFirst
  have minimization : ∀ k,ell≤k → Nonempty (ComponentPath G k x y) → p≤k :=
    fun _ length route => Nat.find_min' existsFirst ⟨length,route⟩
  refine ⟨p,lo,?_,⟨Q⟩⟩
  by_contra! tooLong
  have many := Fintype.card_le_of_injective Q.path.vertex Q.path.injective
  rw [Fintype.card_fin,size] at many
  have bStock := cut.bOrder
  have few := cut.few
  have big := K.lower
  have bottom : 3≤h := by
    dsimp only [h,central,B]
    omega
  have range : p≤3*h := by dsimp only [h,central] at *;omega
  have lastRoom : h+1≤p := by
    change h≤Nat.card cut.A-2 at position
    dsimp only [ell,lowerPath] at one
    omega
  have surplus : ell+h≤p+1 := by
    change h≤Nat.card cut.A-2 at position
    dsimp only [ell,lowerPath] at one ⊢
    omega
  refine RootedCentralShortcut.impossible G Q minimization (h := h) (r := (p-h)/2)
    bottom (by omega) (by omega) (by omega) surplus lastRoom minimum ?_
  rw [size]
  dsimp only [h,central]
  omega

private theorem cycle_in_A {m : Nat} (large : 111≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K)
    (big : 2*m+1≤Nat.card cut.A) (pan : Nat.card cut.A+2≤2*d cut) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let A := cut.A
  have bigA : 2*m+1≤Nat.card A := big
  letI : Fintype A := Fintype.ofFinite A
  let H := A.toSimpleGraph
  let e := Fintype.equivFin A
  obtain ⟨x⟩ := A.connected_toSimpleGraph.nonempty
  have minimum : ∀ y, Nat.card A+2≤2*TwoPathExtension.degree H.Adj y := by
    intro y
    have point := a_minimum large cut y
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

private theorem no_small_cut {m : Nat} (large : 128≤m) (verified : AdaptiveTwoCutChecker.verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m ((max 14 (m/8))-1) colour sym c) :
    ¬∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected := by
  classical
  intro small
  have offset : 15≤(max 14 (m/8))-1 := by omega
  have budget : 2*((max 14 (m/8))-1)+1≤m := by omega
  obtain ⟨cut⟩ := minimum_cut large offset budget absence K small
  have same : max 14 (m/8)=m/8 := Nat.max_eq_right (by omega)
  have margins : ∀ (H : Core m ((max 14 (m/8))-1) colour sym c) (S : FirstSeparator H),
      (Nat.card S.A+2≤2*d S ∧ Nat.card S.B<3*(d S+1) ∧
        central (Nat.card S.B) (d S)≤Nat.card S.A-2) ∧ lowerPath m (Nat.card S.A)≤d S := by
    let Typed (b : Nat) : Prop := ∀ (H : Core m (b-1) colour sym c) (S : FirstSeparator H),
      let delta := degreeAfter H.vertices.length (m/8) S.removed.ncard
      (Nat.card S.A+2≤2*delta ∧ Nat.card S.B<3*(delta+1) ∧
        central (Nat.card S.B) delta≤Nat.card S.A-2) ∧ lowerPath m (Nat.card S.A)≤delta
    have special : Typed (m/8) := fun H S => OddAdaptiveSeparatorMargins.margins large verified absence H S
    have casted : Typed (max 14 (m/8)) := same.symm ▸ special
    intro H S
    have localBounds := casted H S
    simpa only [d,same] using localBounds
  obtain ⟨⟨pan,geodesic,position⟩,smallLength⟩ := margins K cut
  by_cases big : 2*m+1≤Nat.card cut.A
  · exact absence (cycle_in_A (by omega) cut big pan)
  obtain ⟨links⟩ := from_minimum_cut (by omega) (by omega) budget absence K cut
  obtain ⟨q,low,high,⟨right⟩⟩ := bounded_right (by omega) cut links.bDistinct.symm
    geodesic position smallLength
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  let p := 2*m+1-(q+4)
  have aOrder := cut.aOrder
  have few := cut.few
  have coreOrder := K.lower
  have size : Fintype.card cut.A=Nat.card cut.A := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have pathFits : p<Fintype.card cut.A := by rw [size];dsimp only [p,lowerPath] at *;omega
  have minA : ∀ v,Nat.card cut.A+2≤2*TwoPathExtension.degree cut.A.toSimpleGraph.Adj v := by
    intro v
    exact pan.trans (Nat.mul_le_mul_left 2 (a_minimum (by omega) cut v))
  obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path cut.A.toSimpleGraph
    (by rw [size];omega) (by rw [size];exact minA) links.aDistinct
    (q := p) (by dsimp only [p];omega) pathFits
  exact absence (closes_cycle K cut links left right (by dsimp only [p];omega))

theorem from_core_excluding_small {m : Nat} (large : 111≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m ((max 14 (m/8))-1) colour sym c)
    (excluded : ¬∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected) : InitialData (m := m) colour c := by
  apply OddAdaptiveBipartitePaths.from_connected_core (by omega : 87≤m)
    (by omega : 11≤max 14 (m/8)) (by omega : m≤8*(max 14 (m/8))+7)
    colour sym c absence K
  intro D few
  by_contra disconnected
  exact excluded ⟨D,by omega,disconnected⟩


theorem from_core {m : Nat} (large : 128≤m) (verified : AdaptiveTwoCutChecker.verify m=true)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m ((max 14 (m/8))-1) colour sym c) : InitialData (m := m) colour c :=
  from_core_excluding_small (by omega) colour sym c absence K (no_small_cut large verified absence K)

#print axioms from_core_excluding_small

#print axioms from_core

end Erdos556External.OddAdaptiveDeparture
