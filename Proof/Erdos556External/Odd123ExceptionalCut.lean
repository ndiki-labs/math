module
import all Erdos556External.OddSmallCutDeficit
import all Erdos556External.Odd123TwoCutCheck
import all Erdos556External.PanconnectedByDeficit

/-! Christian Hissibini, private. The exceptional separator in the
five short adaptive orders. Instead of requiring that the minimum
degree imply panconnectivity, derive a stronger edge-deficit bound
on the actual smaller component. -/
namespace Erdos556External.Odd123ExceptionalCut

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier Odd123TwoCutCheck
open scoped Classical
set_option autoImplicit false

theorem margins {m : Nat} (large : 123≤m) (upper : m≤127)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (max 14 (m/8)-1) colour sym c} (cut : FirstSeparator K)
    (special : exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A)) :
    let d := degreeAfter K.vertices.length (m/8) cut.removed.ncard
    Nat.card cut.B<3*(d+1) ∧ central (Nat.card cut.B) d≤Nat.card cut.A-2 ∧
      lowerPath m (Nat.card cut.A)≤d ∧ Nat.card cut.A<2*m+1 := by
  have off : m/8=15 := by omega
  obtain ⟨size,t,a⟩ := special
  have total := cut.mass
  dsimp only
  have degree : degreeAfter K.vertices.length (m/8) cut.removed.ncard=m-13 := by
    unfold degreeAfter
    omega
  rw [degree]
  unfold central lowerPath
  simp only [max_le_iff]
  omega

theorem deficit {m : Nat} (large : 123≤m) (upper : m≤127)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (max 14 (m/8)-1) colour sym c} (cut : FirstSeparator K)
    (special : exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A)) :
    cut.A.toSimpleGraphᶜ.edgeSet.ncard≤m-15 := by
  classical
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  obtain ⟨size,t,a⟩ := special
  have bound := OddSmallCutDeficit.missing_bound (m := m) (α := 27)
    (by omega) (by decide) absence cut size a
  simp only [←Set.ncard_coe_finset,coe_edgeFinset] at bound
  have off : max 14 (m/8)=15 := by omega
  rw [t] at bound
  norm_num at bound
  omega

theorem path {m : Nat} (large : 123≤m) (upper : m≤127)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (max 14 (m/8)-1) colour sym c} (cut : FirstSeparator K)
    (special : exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A))
    {x y : cut.A} (different : x≠y) {q : Nat} (long : 2≤q) (short : q<Nat.card cut.A) :
    Nonempty (SeparatorGeometry.ComponentPath cut.A.toSimpleGraph q x y) := by
  classical
  letI inst : Fintype cut.A := Fintype.ofFinite cut.A
  have count : Fintype.card cut.A=Nat.card cut.A := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have missing := deficit large upper absence cut special
  have stock : cut.A.toSimpleGraphᶜ.edgeSet.ncard+4≤Fintype.card cut.A :=
    by rw [count];have actual := special.2.2;omega
  have fresh : q<Fintype.card cut.A := by rw [count];exact short
  refine @PanconnectedByDeficit.prescribed (↥cut.A) inst cut.A.toSimpleGraph ?_ x y different q long fresh
  simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using stock

#print axioms margins
#print axioms deficit

end Erdos556External.Odd123ExceptionalCut
