module
public meta import Lean.PrivateName
import all Erdos556External.OddAdaptiveDeparture

/-! Christian Hissibini, private. For the bounded exceptional shapes,
leave enough of the target length for two optional endpoint attachments
inside the cleaned small component. -/
namespace Erdos556External.Odd112ExceptionalRight

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

private noncomputable abbrev d {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K) : Nat :=
  degreeAfter K.vertices.length ((max 14 (m/8))) cut.removed.ncard

macro "odd112RightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptiveDeparture name.getId))

theorem bounded {m : Nat} (large : 111≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K) (leftOrder : Nat) {x y : cut.B} (distinct : x≠y)
    (geodesic : Nat.card cut.B<3*(d cut+1))
    (position : central (Nat.card cut.B) (d cut)≤leftOrder-4)
    (smallLength : lowerPath m leftOrder≤d cut) :
    ∃ q : Nat,lowerPath m leftOrder≤q ∧ q≤2*m-7 ∧
      Nonempty (ComponentPath cut.B.toSimpleGraph q x y) := by
  classical
  let B := cut.B
  letI : Fintype B := Fintype.ofFinite B
  let G := B.toSimpleGraph
  let ell := lowerPath m leftOrder
  let h := central (Nat.card B) (d cut)
  have size : Fintype.card B=Nat.card B := (Nat.card_eq_fintype_card (α := B)).symm
  have minimum : ∀ v,d cut≤TwoPathExtension.degree G.Adj v :=
    (odd112RightFact% Erdos556External.OddAdaptiveDeparture.b_minimum) large cut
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
    change h≤leftOrder-4 at position
    dsimp only [ell,lowerPath] at one
    omega
  have surplus : ell+h≤p+1 := by
    change h≤leftOrder-4 at position
    dsimp only [ell,lowerPath] at one ⊢
    omega
  refine RootedCentralShortcut.impossible G Q minimization (h := h) (r := (p-h)/2)
    bottom (by omega) (by omega) (by omega) surplus lastRoom minimum ?_
  rw [size]
  dsimp only [h,central]
  omega

#print axioms bounded

end Erdos556External.Odd112ExceptionalRight
