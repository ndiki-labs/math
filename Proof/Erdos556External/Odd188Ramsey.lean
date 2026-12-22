module
import all Erdos556External.OddFixedSeparatorDensity188
import all Erdos556External.OddFixedBipartitePaths188
import all Erdos556External.OddTwoCutDeparture188
import all Erdos556External.RootedPathByDegree
import all Erdos556External.PanconnectedByDeletion
import all Erdos556External.RootedCentralShortcut
import all Erdos556External.RootedDenseLinkage
import all Erdos556External.ShortRootedGeodesic
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private. Exact odd Ramsey candidate on
184≤m≤290. The full core, its minimum separator when present, and both
bipartite cuts are recruited from the original colouring. -/
namespace Erdos556External.Odd188Ramsey

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open OddFixedSeparator188 OddFixedSeparatorLengths188 ActualOddBase
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

private theorem path_cycle_in_A {m : Nat} (large : 184≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) (largeA : 2*m+1≤Nat.card cut.A) :
    MonochromaticCycle (2*m+1) colour := by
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
    (q := 2*m) (by omega) (by rw [size];omega)
  let mapped := BicycleCyclePair.labelledPath H p.path
  have back : (labelled H).Adj (e (p.path.vertex ⟨2*m,by omega⟩))
      (e (p.path.vertex ⟨0,by omega⟩)) := by
    change H.Adj (e.symm (e (p.path.vertex ⟨2*m,by omega⟩))) (e.symm (e (p.path.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply,p.starts,p.ends] using xy.symm
  have cycle : (labelled H).HasCycleLength (2*m+1) :=
    ⟨mapped.vertex,mapped.injective,(labelled H).cycle_embedding_of_closed_path mapped back⟩
  obtain ⟨v,once,edges⟩ := cycle
  refine ⟨fun i => (e.symm (v i)).val.val.val,?_,blue,?_⟩
  · intro i j same
    exact once (e.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))
  · intro i
    exact (edges i).2


private theorem bounded_large_side {m : Nat} (large : 184≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) {x y : cut.B} (distinct : x≠y) :
    ∃ q : Nat,lower m (Nat.card cut.A)≤q ∧ q≤upper m ∧
      Nonempty (ComponentPath cut.B.toSimpleGraph q x y) := by
  classical
  letI : Fintype cut.B := Fintype.ofFinite cut.B
  let G := cut.B.toSimpleGraph
  let delta := D K-6
  let ell := lower m (Nat.card cut.A)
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
    have surplus := OddFixedSeparatorDensity188.surplus large K cut up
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

private theorem close_separator {m : Nat} (large : 184≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (absence : ¬MonochromaticCycle (2*m+1) colour) :
    ¬∃ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard≤29 ∧
      ¬((coreGraph K).induce Dᶜ).Connected := by
  classical
  intro small
  obtain ⟨cut⟩ := minimum_cut large absence K small
  by_cases big : 2*m+1≤Nat.card cut.A
  · exact absence (path_cycle_in_A large K cut big)
  obtain ⟨links⟩ := from_minimum_cut large absence K cut
  obtain ⟨b,lowerB,upperB,⟨right⟩⟩ := bounded_large_side large K cut (Ne.symm links.bDistinct)
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  have size : Fintype.card cut.A=Nat.card cut.A := (Nat.card_eq_fintype_card (α := cut.A)).symm
  obtain ⟨_,_,_,_,stock,_⟩ := basic_bounds large K cut
  let a := 2*m+1-(b+4)
  have aLower : 2≤a := by dsimp only [a,upper] at *;omega
  have aUpper : a<Fintype.card cut.A := by rw [size];dsimp only [a,lower] at *;omega
  obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path cut.A.toSimpleGraph
    (by rw [size];omega) (by rw [size];exact small_side_degree large K cut)
    links.aDistinct aLower aUpper
  exact absence (closes_cycle K cut links left right (by dsimp only [a,upper] at *;omega))


theorem departure {m : Nat} (large : 184≤m) (upper : m≤290) :
    OddTwoCutDeparture188.Departure m := by
  classical
  intro colour symmetric c absence K
  apply OddFixedBipartitePaths188.from_connected_core large upper colour symmetric c absence K
  intro removed few
  by_contra disconnected
  exact close_separator large K absence ⟨removed,by omega,disconnected⟩


theorem ramsey_m {m : Nat} (large : 188≤m) (upper : m≤290) : RamseyProperty (2*m+1) (8*m+1) :=
  OddTwoCutDeparture188.ramsey_of_departure large (departure (by omega) upper)

theorem annexA_extension (n : Nat) (lower : 377≤n) (upper : n≤581) (odd : n%2=1) :
    AnnexA n (4*n-3) :=
  OddTwoCutDeparture188.annexA_extension n lower upper odd
    (fun _ large small => departure (by omega) small)

theorem ramsey_extension (n : Nat) (lower : 377≤n) (upper : n≤581) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 377≤n) (upper : n≤581) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms least_order
#print axioms departure
#print axioms ramsey_m
#print axioms annexA_extension
#print axioms ramsey_extension

end Erdos556External.Odd188Ramsey
