module
import all Erdos556External.OddAdjustedRamp72Cuts
import all Erdos556External.OddAdjustedRamp72HeadTwoNumbers
import all Erdos556External.OddSharedRamp72HeadSeparator
import all Erdos556External.OddSharedRamp72Right
import all Erdos556External.OddAdaptiveCutLists
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.PanconnectedByDeficit
import all Erdos556External.CleanedPrescribedPath

/-! Christian Hissibini, private. Every two-component cut at the head
either costs too many edges or gives the original colour an exact odd
cycle. The left paths retain both prescribed contacts. -/
namespace Erdos556External.OddAdjustedRamp72HeadTwoGraph

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier ActualOddBase
open OddAdjustedRamp72HeadTwoNumbers AdaptiveCutCaps
open OddAdjustedRamp72Cuts (headSurplus headSurplus_bounds)
set_option autoImplicit false
set_option maxHeartbeats 0

private noncomputable abbrev d {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (headSurplus m-1) colour sym c} (cut : FirstSeparator K) : Nat :=
  degreeAfter K.vertices.length (headSurplus m-1+1) cut.removed.ncard

private theorem cycle_in_A {m : Nat} (large : 72≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (headSurplus m-1) colour sym c} (cut : FirstSeparator K)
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
    have point := OddSharedRamp72Right.left_minimum cut y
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

private theorem budgets {m : Nat} (room : 2*(headSurplus m-1)+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (headSurplus m-1) colour sym c} (cut : FirstSeparator K) [inst : Fintype cut.A] :
    let s := K.vertices.length
    let t := cut.removed.ncard
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    ¬Paid m s t a z ∧
    cut.A.toSimpleGraphᶜ.edgeSet.ncard+AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1≤smallSideBase m t a z := by
  dsimp only
  classical
  have bounds := headSurplus_bounds m
  let G := colourGraph colour sym c
  let s := K.vertices.length
  let t := cut.removed.ncard
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let H := cut.A.toSimpleGraph
  obtain ⟨P⟩ := OddAdaptiveCutLists.from_cut cut
  let L := P.left
  let R := P.removed++P.right
  let W := P.left++P.removed
  have lSize : L.length=a := P.left_size
  have rSize : R.length=z+t := by simp only [R,List.length_append,P.right_size,P.removed_size,z,t,Nat.add_comm]
  have wSize : W.length=a+t := by simp only [W,List.length_append,P.left_size,P.removed_size,a,t]
  have full := P.cover.nodup_iff.mpr K.distinct
  have reassoc : (P.left++(P.removed++P.right)).Nodup := by simpa only [List.append_assoc] using full
  have lOnce : L.Nodup := (List.nodup_append.mp reassoc).1
  have rOnce : R.Nodup := (List.nodup_append.mp reassoc).2.1
  have wOnce : W.Nodup := (List.nodup_append.mp full).1
  have mass := cut.mass
  have few := cut.few
  have lower := K.lower
  have stockA : 0<a := by have h := cut.aOrder;omega
  have stockB : 0<z := stockA.trans_le cut.ordered
  have capSide (U : List (Fin (8*m+1))) (once : U.Nodup) (proper : U.length<s) :
      G.edgeCountIn U≤cap m (headSurplus m-1) U.length := by
    by_cases small : U.length≤4*m
    · exact actual_small_cap (by omega : 2≤m) colour sym c absence U once small
    rw [cap_ramp room (by omega : 4*m≤U.length)]
    exact K.proper U once proper
  have aBound := capSide W wOnce (by rw [wSize];omega)
  have bBound := capSide R rOnce (by rw [rSize];omega)
  have host : cap m (headSurplus m-1) s<G.edgeCountIn K.vertices := by
    have low := K.lower
    rw [cap_ramp room (by omega : 4*m≤s)]
    exact K.above
  have capEq : AdaptiveTwoCutExecutable.cap m (headSurplus m)=cap m (headSurplus m-1) := by
    funext v
    exact AdaptiveTwoCutExecutableSound.cap_matches (by omega : 1≤headSurplus m) room
  constructor
  · intro paid
    have glued := SeparatorCreditActual.glued_two G P.left P.removed P.right P.noCross
    rw [G.edgeCountIn_perm P.cover] at glued
    have left := SeparatorCreditArithmetic.two glued
      (SeparatorCreditActual.paid_side (m := m) G wOnce (List.sublist_append_right _ _) aBound) bBound
    have right := SeparatorCreditArithmetic.two (by simpa only [W,R,Nat.add_comm (G.edgeCountIn W) (G.edgeCountIn R)] using glued :
        G.edgeCountIn K.vertices+G.edgeCountIn P.removed=G.edgeCountIn R+G.edgeCountIn W)
      (SeparatorCreditActual.paid_side (m := m) G rOnce (List.sublist_append_left _ _) bBound) aBound
    have lc := Odd112CreditFormula.matches (m := m) (C := headSurplus m-1)
      (t := P.removed.length) (r := W.length) (by omega)
    have rc := Odd112CreditFormula.matches (m := m) (C := headSurplus m-1)
      (t := P.removed.length) (r := R.length) (by omega)
    change G.edgeCountIn K.vertices+SeparatorCreditActual.sizeCredit m W.length P.removed.length (cap m (headSurplus m-1) W.length)≤_ at left
    change G.edgeCountIn K.vertices+SeparatorCreditActual.sizeCredit m R.length P.removed.length (cap m (headSurplus m-1) R.length)≤_ at right
    rw [lc,wSize,rSize,P.removed_size] at left
    rw [rc,wSize,rSize,P.removed_size] at right
    unfold Paid at paid
    rw [capEq] at paid
    change cap m (headSurplus m-1) (a+t)+cap m (headSurplus m-1) (z+t)≤cap m (headSurplus m-1) s+
      max (Odd112CreditFormula.formula m t (a+t)) (Odd112CreditFormula.formula m t (z+t)) at paid
    change G.edgeCountIn K.vertices+Odd112CreditFormula.formula m t (a+t)≤
      cap m (headSurplus m-1) (a+t)+cap m (headSurplus m-1) (z+t) at left
    change G.edgeCountIn K.vertices+Odd112CreditFormula.formula m t (z+t)≤
      cap m (headSurplus m-1) (z+t)+cap m (headSurplus m-1) (a+t) at right
    omega
  have enumeration : (L++R).Perm K.vertices := by simpa only [L,R,List.append_assoc] using P.cover
  have cross (x : Fin (8*m+1)) (hx : x∈L) : G.degreeIn R x≤P.removed.length := by
    dsimp only [R]
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G P.right x (P.noCross x hx),Nat.add_zero]
    exact List.countP_le_length
  have rows := CutEdgeBudget.row_sum_le L (G.degreeIn R) P.removed.length cross
  have rowBound : (L.map (G.degreeIn R)).sum≤t*a := by
    simpa only [lSize,P.removed_size,Nat.mul_comm a cut.removed.ncard] using rows
  have count := G.edgeCountIn_append L R
  rw [G.edgeCountIn_perm enumeration] at count
  let E : cut.A ≃ {x : Fin (8*m+1) // x∈L} := Equiv.ofBijective
    (fun x=>⟨x.val.val.val,(P.left_member _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ same=>Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun v : {x : Fin (8*m+1) // x∈L} => v.val) same))),
      fun x=>by
        obtain ⟨u,same⟩ := (P.left_member _).mp x.property
        exact ⟨u,Subtype.ext same⟩⟩
  let J := (InitialCoreConnectivity.actualGraph G).induce {x | x∈L}
  let iso : H ≃g J := ⟨E,by intro x y;rfl⟩
  have edges := Fintype.card_congr iso.mapEdgeSet
  rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet] at edges
  have lCount : H.edgeFinset.card=G.edgeCountIn L :=
    edges.trans (ActualFamilyEdgeCount.eq_edgeCountIn G L lOnce)
  have split := Finset.card_union_add_card_inter H.edgeFinset Hᶜ.edgeFinset
  rw [←SimpleGraph.edgeFinset_sup,←SimpleGraph.edgeFinset_inf] at split
  simp only [←Set.ncard_coe_finset,coe_edgeFinset,sup_compl_eq_top,inf_compl_eq_bot] at split
  have capAll : (⊤ : SimpleGraph cut.A).edgeSet.ncard=Nat.choose (Fintype.card cut.A) 2 := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have zero : (⊥ : SimpleGraph cut.A).edgeSet.ncard=0 := by simp
  rw [capAll,zero,Nat.add_zero] at split
  have countParts : Nat.choose a 2=H.edgeFinset.card+Hᶜ.edgeFinset.card := by
    rw [←Nat.card_eq_fintype_card] at split
    simpa only [a,←Set.ncard_coe_finset,coe_edgeFinset] using split
  rw [lCount] at countParts
  rw [rSize] at bBound
  change Hᶜ.edgeSet.ncard+AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1≤smallSideBase m t a z
  rw [←coe_edgeFinset,Set.ncard_coe_finset]
  unfold smallSideBase
  rw [capEq]
  omega

set_option maxHeartbeats 1500000 in
theorem cycle {m : Nat} (large : 72≤m) (checked : verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (headSurplus m-1) colour sym c} (head : K.vertices.length<4*m+4)
    (cut : FirstSeparator K) (links : TwoShortLinks cut) : MonochromaticCycle (2*m+1) colour := by
  classical
  letI inst : Fintype cut.A := Fintype.ofFinite cut.A
  have bounds := headSurplus_bounds m
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let s := K.vertices.length
  let t := cut.removed.ncard
  let H := cut.A.toSimpleGraph
  have aOrder : Fintype.card cut.A=a := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have side : d cut+1≤a := by
    have h := cut.aOrder
    have few := cut.few
    have lower := K.lower
    change (K.vertices.length+3)/4+(headSurplus m-1+1)+1≤Nat.card cut.A+cut.removed.ncard at h
    unfold d degreeAfter
    omega
  have same : headSurplus m-1+1=headSurplus m := by omega
  have sideExact : degreeAfter K.vertices.length (headSurplus m) cut.removed.ncard+1≤a := by
    unfold d at side
    rwa [same] at side
  have possible := alternatives checked K.lower head cut.few sideExact cut.ordered cut.mass
  obtain ⟨unpaid,physical⟩ := budgets (by omega) absence cut
  have degreeEq : d cut=degreeAfter s (headSurplus m) t := by unfold d;rw [same]
  have adapt {r reserve : Nat} (fit : Fits m a z (degreeAfter s (headSurplus m) t) r reserve) :
      Fits m a z (d cut) r reserve := by rwa [degreeEq]
  rcases (possible.resolve_left unpaid).2 with ⟨pan,big | fit⟩ | ⟨stock,fit,deficit⟩ | ⟨r,fit,clean⟩
  · exact cycle_in_A large cut big (by rw [degreeEq];exact pan)
  · have fit := adapt fit
    obtain ⟨q,low,high,⟨right⟩⟩ := OddSharedRamp72Right.bounded large cut a links.bDistinct.symm 0 (by decide)
      fit.1 (by simpa only [Nat.sub_zero] using fit.2.1) (by simpa only [Nat.sub_zero] using fit.2.2)
    let p := 2*m+1-(q+4)
    have fits : p<Fintype.card cut.A := by rw [aOrder];dsimp only [lowerPath] at low;dsimp only [p];omega
    have minimum (v : cut.A) : a+2≤2*TwoPathExtension.degree H.Adj v :=
      (show a+2≤2*d cut by rw [degreeEq];exact pan).trans
        (Nat.mul_le_mul_left 2 (OddSharedRamp72Right.left_minimum cut v))
    obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path H
      (by rw [aOrder];have lower:=cut.aOrder;have few:=cut.few;have stock:=K.lower;dsimp only [a];omega)
      (by rw [aOrder];exact minimum) links.aDistinct (q := p) (by dsimp only [p];omega) fits
    exact closes_cycle K cut links left right (by dsimp only [p];omega)
  · have fit := adapt fit
    obtain ⟨q,low,high,⟨right⟩⟩ := OddSharedRamp72Right.bounded large cut a links.bDistinct.symm 2 (by decide)
      fit.1 (by simpa only [Nat.sub_zero] using fit.2.1) (by simpa only [Nat.sub_zero] using fit.2.2)
    have missing : Hᶜ.edgeSet.ncard+4≤Fintype.card cut.A := by
      rw [aOrder]
      change smallSideBase m t a z+4≤AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1+a at deficit
      change Hᶜ.edgeSet.ncard+AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1≤smallSideBase m t a z at physical
      omega
    let p := 2*m+1-(q+4)
    obtain ⟨left⟩ := @PanconnectedByDeficit.prescribed (↥cut.A) inst H
      (by simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using missing) links.a₁ links.a₂ links.aDistinct p (by dsimp only [p];omega)
      (by rw [aOrder];dsimp only [lowerPath] at low;dsimp only [p];omega)
    exact closes_cycle K cut links left right (by dsimp only [p];omega)
  have fit := adapt fit
  obtain ⟨q,low,high,⟨right⟩⟩ := OddSharedRamp72Right.bounded large cut (a-r) links.bDistinct.symm 2 (by decide)
    fit.1 fit.2.1 fit.2.2
  have stock : r+5≤Fintype.card cut.A := by rw [aOrder];exact clean.1
  have missing : Hᶜ.edgeSet.ncard+Nat.choose (r+1) 2<
      (r+1)*(GraphDeficitCleaning.limit (Fintype.card cut.A) r+1) := by
    rw [aOrder]
    have save : smallSideBase m t a z+Nat.choose (r+1) 2<
        AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1+(r+1)*(GraphDeficitCleaning.limit a r+1) := clean.2.2
    change Hᶜ.edgeSet.ncard+AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1≤smallSideBase m t a z at physical
    omega
  obtain ⟨cleaned⟩ := @GraphDeficitCleaning.recruit (↥cut.A) inst H r stock
    (by simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using missing)
  have minimum (v : cut.A) : r+2≤H.degree v := by
    have minClean : r+2≤d cut := by rw [degreeEq];exact clean.2.1
    have h := minClean.trans (OddSharedRamp72Right.left_minimum cut v)
    have exactDegree : TwoPathExtension.degree H.Adj v=H.degree v := by
      rw [←H.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.refl _)
    exact h.trans (le_of_eq exactDegree)
  let p := 2*m+1-(q+4)
  obtain ⟨left⟩ := @CleanedPrescribedPath.prescribed (↥cut.A) inst H r p cleaned stock minimum
    links.a₁ links.a₂ links.aDistinct
    (by dsimp only [p];omega)
    (by rw [aOrder];dsimp only [lowerPath] at low;dsimp only [p];omega)
  exact closes_cycle K cut links left right (by dsimp only [p];omega)

#print axioms cycle

end Erdos556External.OddAdjustedRamp72HeadTwoGraph
