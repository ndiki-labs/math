module
import all Erdos556External.EvenTwoShortLinksCycle116
import all Erdos556External.ShortRootedGeodesic
import all Erdos556External.RootedCentralShortcut
import all Erdos556External.RootedPathByDegree
import all Erdos556External.PanconnectedByDeletion
import all Erdos556.RamseyBridge
import all Erdos556External.BipartiteJacksonCovering
import all Erdos556External.BipartiteBalancedGRSFinal
import all Erdos556External.EvenSeparatorPeeling116
import Lean

/-! Christian Hissibini. The even threshold on actual edge colourings.
The small separator uses the rooted minimum-degree bound and a dense
induced core in the sole regime above that bound. -/
namespace Erdos556External.Even116Ramsey

open SimpleGraph RamseyC9 Erdos556 EvenRelaxedCore116
open EvenSeparatorStructure116 EvenSeparatorLengths116 EvenTwoShortLinks116 EvenTwoShortLinksCycle116
open SeparatorGeometry (ComponentPath)
open ActualOddBase
set_option autoImplicit false

private theorem path_cycle_in_A {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) (largeA : 2*k≤Nat.card cut.A) :
    MonochromaticCycle (2*k) colour := by
  classical
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  let H := cut.A.toSimpleGraph
  let e := Fintype.equivFin cut.A
  obtain ⟨x⟩ := cut.A.connected_toSimpleGraph.nonempty
  have degree := small_side_degree large K cut x
  have someEdge : ∃ y,H.Adj x y := by
    by_contra! none
    have empty : IsEmpty {y // H.Adj x y} := ⟨fun y => none y.val y.property⟩
    have zero : TwoPathExtension.degree H.Adj x=0 :=
      Fintype.card_eq_zero_iff.2 empty
    change Nat.card cut.A+2≤2*TwoPathExtension.degree H.Adj x at degree
    omega
  obtain ⟨y,xy⟩ := someEdge
  have size : Fintype.card cut.A=Nat.card cut.A := (Nat.card_eq_fintype_card (α := cut.A)).symm
  obtain ⟨p⟩ := PanconnectedByDeletion.prescribed_path H (by rw [size];omega)
    (by rw [size]; exact small_side_degree large K cut) xy.ne
    (q := 2*k-1) (by omega) (by rw [size];omega)
  let mapped := BicycleCyclePair.labelledPath H p.path
  have back : (labelled H).Adj (e (p.path.vertex ⟨2*k-1,by omega⟩))
      (e (p.path.vertex ⟨0,by omega⟩)) := by
    change H.Adj (e.symm (e (p.path.vertex ⟨2*k-1,by omega⟩))) (e.symm (e (p.path.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply,p.starts,p.ends] using xy.symm
  have cycle : (labelled H).HasCycleLength (2*k-1+1) :=
    ⟨mapped.vertex,mapped.injective,(labelled H).cycle_embedding_of_closed_path mapped back⟩
  rw [show 2*k-1+1=2*k by omega] at cycle
  obtain ⟨v,once,edges⟩ := cycle
  refine ⟨fun i => (e.symm (v i)).val.val.val,?_,blue,?_⟩
  · intro i j same
    exact once (e.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))
  · intro i
    exact (edges i).2

private theorem bounded_large_side {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) {x y : cut.B} (distinct : x≠y) :
    ∃ q : Nat,lower k (Nat.card cut.A)≤q ∧ q≤upper k ∧
      Nonempty (ComponentPath cut.B.toSimpleGraph q x y) := by
  classical
  letI : Fintype cut.B := Fintype.ofFinite cut.B
  let G := cut.B.toSimpleGraph
  let delta := D K-5
  let ell := lower k (Nat.card cut.A)
  have card : Fintype.card cut.B=Nat.card cut.B := (Nat.card_eq_fintype_card (α := cut.B)).symm
  have ⟨room,centralRoom⟩ := large_side_bounds large K cut
  have minimum : ∀ v,delta≤TwoPathExtension.degree G.Adj v := large_side_degree large K cut
  by_cases small : ell=1
  · obtain ⟨q,positive,short,route⟩ := ShortRootedGeodesic.short G cut.B.connected_toSimpleGraph
      distinct minimum (by rw [card];exact room)
    exact ⟨q,by omega,by dsimp only [upper];omega,route⟩
  have witness : ∃ p : G.Walk x y,p.IsPath ∧ ell≤p.length := by
    by_cases degreeRange : ell≤delta
    · have fits : ell<Fintype.card cut.B := by
        have depth := minimum x
        have over : TwoPathExtension.degree G.Adj x<Fintype.card cut.B := by
          rw [card]
          exact SeparatorGeometry.degree_below_order G x
        omega
      exact RootedPathByDegree.rooted G cut.bConnected distinct fits
        (fun v _ _ => degreeRange.trans (minimum v))
    have up : delta<ell := by omega
    have lowerD := (basic_bounds large K cut).1
    have long : 4≤ell := by dsimp only [delta] at up;omega
    refine RootedDenseLinkage.rooted G cut.bConnected distinct long ?_
    rw [card]
    have surplus := EvenSeparatorPeeling116.surplus large K cut up
    simpa only [←Set.ncard_coe_finset,coe_edgeFinset,G,ell] using surplus
  obtain ⟨path,valid,lowerP⟩ := witness
  have existsPath : ∃ q : Nat,ell≤q ∧ Nonempty (ComponentPath G q x y) :=
    ⟨path.length,lowerP,⟨ShortRootedGeodesic.of_walk path valid⟩⟩
  let first := Nat.find existsPath
  obtain ⟨enough,⟨Q⟩⟩ : ell≤first ∧ Nonempty (ComponentPath G first x y) := Nat.find_spec existsPath
  have minimal : ∀ l,ell≤l → Nonempty (ComponentPath G l x y) → first≤l :=
    fun _ lo witness => Nat.find_min' existsPath ⟨lo,witness⟩
  refine ⟨first,enough,?_,⟨Q⟩⟩
  by_contra! tooLong
  have count := Fintype.card_le_of_injective Q.path.vertex Q.path.injective
  rw [Fintype.card_fin,card] at count
  obtain ⟨r,deep,head,inside,tail,surplus,spare⟩ :=
    central_segment large K cut tooLong (by omega : first<Nat.card cut.B)
  exact RootedCentralShortcut.impossible G Q minimal deep head inside tail surplus spare minimum
    (by rw [card];exact centralRoom)

private theorem close_separator {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (absence : ¬MonochromaticCycle (2*k) colour) :
    ¬EvenRelaxedReduction116.SmallCut K := by
  classical
  intro small
  obtain ⟨cut⟩ := minimum_cut large absence K small
  by_cases big : 2*k≤Nat.card cut.A
  · exact absence (path_cycle_in_A large K cut big)
  obtain ⟨links⟩ := from_minimum_cut large absence K cut
  obtain ⟨b,lowerB,upperB,⟨right⟩⟩ := bounded_large_side large K cut (Ne.symm links.bDistinct)
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  have size : Fintype.card cut.A=Nat.card cut.A := (Nat.card_eq_fintype_card (α := cut.A)).symm
  obtain ⟨_,_,_,_,stock,_⟩ := basic_bounds large K cut
  let a := 2*k-(b+4)
  have aLower : 2≤a := by dsimp only [a,upper] at *;omega
  have aUpper : a<Fintype.card cut.A := by rw [size];dsimp only [a,lower] at *;omega
  obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path cut.A.toSimpleGraph
    (by rw [size];omega) (by rw [size];exact small_side_degree large K cut)
    links.aDistinct aLower aUpper
  exact absence (closes_cycle K cut links left right (by dsimp only [a,upper] at *;omega))

/-- Unconditional candidate at the exact even threshold. -/
theorem from_half {k : Nat} (large : 116≤k) : RamseyProperty (2*k) (4*(2*k)-3) := by
  rw [show 4*(2*k)-3=8*k-3 by omega]
  intro colour symmetric
  classical
  by_contra absence
  obtain ⟨blue,K,small⟩ := EvenTriangleRecruitment116.small_cut_from_degree_steps
    large colour symmetric absence BipartiteJacksonCovering.covering_cycles
    (BipartiteBalancedGRSFinal.balanced_step (k-2))
  exact close_separator large K absence small

theorem from232 (n : Nat) (lower : 232≤n) (even : n%2=0) : RamseyProperty n (4*n-3) := by
  have representation : n=2*(n/2) := by omega
  have large : 116≤n/2 := by omega
  have half := from_half large
  simpa only [←representation] using half

theorem annexA_extension (n : Nat) (lower : 232≤n) (even : n%2=0) :
    AnnexA n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mpr (from232 n lower even)

theorem least_order (n : Nat) (lower : 232≤n) (even : n%2=0) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (from232 n lower even)

#print axioms annexA_extension
#print axioms least_order
#check from_half
#print axioms from_half
#check from232
#print axioms from232

end Erdos556External.Even116Ramsey
