module
import all Odd64Cuts
import all Odd64HeadTwoNumbers
import all Odd64HeadSeparator
import all Odd64Right
import all Odd70ClosurePaths
import all Odd64ConnectedPair
import all Odd67ClosurePaths
import all Odd70PhysicalCut
import all Erdos556External.OddAdaptiveCutLists
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.PanconnectedByDeficit
import all Erdos556External.CleanedPrescribedPath

/-! Christian Hissibini, private. Every two-component cut at the head
either costs too many edges or gives the original colour an exact odd
cycle. The left paths retain both prescribed contacts. -/
namespace Erdos556External.Odd64HeadTwoGraph

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier ActualOddBase
open Odd64HeadTwoNumbers AdaptiveCutCaps
open Odd64Cuts (headSurplus headSurplus_bounds)
open SeparatorGeometry (ComponentPath)
open ActualCoreComponents
set_option autoImplicit false
set_option maxHeartbeats 0

private noncomputable abbrev d {m : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (headSurplus m-1) colour sym c} (cut : FirstSeparator K) : Nat :=
  degreeAfter K.vertices.length (headSurplus m-1+1) cut.removed.ncard

private theorem cycle_in_A {m : Nat} (large : 64≤m)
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
    have point := Odd64Right.left_minimum cut y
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
private theorem right_budget {m : Nat} (room : 2*(headSurplus m-1)+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (headSurplus m-1) colour sym c} (cut : FirstSeparator K) [Fintype cut.B] :
    let s := K.vertices.length
    let t := cut.removed.ncard
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    cut.B.toSimpleGraphᶜ.edgeSet.ncard+AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1≤smallSideBase m t z a := by
  dsimp only
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  let t := cut.removed.ncard
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let H := cut.B.toSimpleGraph
  obtain ⟨P⟩ := Odd70PhysicalCut.from_cut cut
  let L := P.right
  let R := P.removed++P.left
  have lSize : L.length=z := P.right_size
  have rSize : R.length=a+t := by simp only [R,List.length_append,P.left_size,P.removed_size,a,t,Nat.add_comm]
  have once := P.cover.nodup_iff.mpr K.distinct
  have lOnce : L.Nodup := (List.nodup_append.mp once).2.1
  have swap : (P.removed++P.left).Perm (P.left++P.removed) := List.perm_append_comm
  have rOnce : R.Nodup := swap.nodup_iff.mpr (List.nodup_append.mp once).1
  have lower := K.lower
  have bounds := headSurplus_bounds m
  have rProper : R.length<s := by
    have mass : a+z+t=s := cut.mass
    have stock : (s+3)/4+(headSurplus m-1+1)+1≤z+t := cut.bOrder
    have few : t≤29 := cut.few
    have enough : 4*m+1≤s := lower
    rw [rSize]
    omega
  have bBound : G.edgeCountIn R≤cap m (headSurplus m-1) R.length := by
    by_cases small : R.length≤4*m
    · exact actual_small_cap (by omega : 2≤m) colour sym c absence R rOnce small
    rw [cap_ramp room (by omega : 4*m≤R.length)]
    exact K.proper R rOnce rProper
  have host : cap m (headSurplus m-1) s<G.edgeCountIn K.vertices := by
    rw [cap_ramp room (by omega : 4*m≤s)]
    exact K.above
  have capEq : AdaptiveTwoCutExecutable.cap m (headSurplus m)=cap m (headSurplus m-1) := by
    funext v
    exact AdaptiveTwoCutExecutableSound.cap_matches (by have := headSurplus_bounds m;omega) room
  have enumeration : (L++R).Perm K.vertices := by
    have move : (P.right++(P.removed++P.left)).Perm ((P.removed++P.left)++P.right) :=
      List.perm_append_comm
    exact (move.trans (swap.append_right P.right)).trans P.cover
  have cross (x : Fin (8*m+1)) (hx : x∈L) : G.degreeIn R x≤P.removed.length := by
    dsimp only [R]
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G P.left x (fun y hy edge => P.noCross y hy x hx (G.symmetric edge)),Nat.add_zero]
    exact List.countP_le_length
  have rows := CutEdgeBudget.row_sum_le L (G.degreeIn R) P.removed.length cross
  have rowBound : (L.map (G.degreeIn R)).sum≤t*z := by
    simpa only [lSize,P.removed_size,Nat.mul_comm z cut.removed.ncard] using rows
  have count := G.edgeCountIn_append L R
  rw [G.edgeCountIn_perm enumeration] at count
  let E : cut.B ≃ {x : Fin (8*m+1) // x∈L} := Equiv.ofBijective
    (fun x=>⟨x.val.val.val,(P.right_member _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ same=>Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun v : {x : Fin (8*m+1) // x∈L} => v.val) same))),
      fun x=>by
        obtain ⟨u,same⟩ := (P.right_member _).mp x.property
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
  have capAll : (⊤ : SimpleGraph cut.B).edgeSet.ncard=Nat.choose (Fintype.card cut.B) 2 := by
    rw [←coe_edgeFinset,Set.ncard_coe_finset,SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have zero : (⊥ : SimpleGraph cut.B).edgeSet.ncard=0 := by simp
  rw [capAll,zero,Nat.add_zero] at split
  have countParts : Nat.choose z 2=H.edgeFinset.card+Hᶜ.edgeFinset.card := by
    rw [←Nat.card_eq_fintype_card] at split
    simpa only [z,←Set.ncard_coe_finset,coe_edgeFinset] using split
  rw [lCount] at countParts
  rw [rSize] at bBound
  change Hᶜ.edgeSet.ncard+AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1≤smallSideBase m t z a
  rw [←coe_edgeFinset,Set.ncard_coe_finset]
  unfold smallSideBase
  rw [capEq]
  omega

set_option maxHeartbeats 1500000 in
private theorem spanning_after_one {V : Type} [Fintype V] (G : SimpleGraph V) {δ : Nat}
    (size : 4≤Fintype.card V) (positive : 3≤δ) (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (deficit : Odd67ClosurePaths.verify (Fintype.card V-1) (δ-1) Gᶜ.edgeSet.ncard=true)
    (x y : V) (ne : x≠y) : Nonempty (ComponentPath G (Fintype.card V-2) x y) := by
  classical
  let choices := ((Finset.univ : Finset V).erase x).erase y
  have available : choices.Nonempty := by
    apply Finset.card_pos.mp
    unfold choices
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  obtain ⟨z,chosen⟩ := available
  have keepY : y≠z := (Finset.mem_erase.mp chosen).1.symm
  have keepX : x≠z := (Finset.mem_erase.mp ((Finset.mem_erase.mp chosen).2)).1.symm
  let D : Set V := {z}
  let J := G.induce Dᶜ
  have card : Fintype.card ↥(Dᶜ)=Fintype.card V-1 := by
    have order := complement_order D
    have one : D.ncard=1 := Set.ncard_singleton z
    rw [one] at order
    simp only [←Nat.card_eq_fintype_card] at order ⊢
    omega
  let x' : ↥(Dᶜ) := ⟨x,by simpa [D] using keepX⟩
  let y' : ↥(Dᶜ) := ⟨y,by simpa [D] using keepY⟩
  have degree' (u : ↥(Dᶜ)) : δ-1≤TwoPathExtension.degree J.Adj u := by
    have loss := degree_after_deletion G D u
    change TwoPathExtension.degree G.Adj u.val≤TwoPathExtension.degree J.Adj u+D.ncard at loss
    have one : D.ncard=1 := Set.ncard_singleton z
    have old := minimum u.val
    omega
  let embed : Jᶜ ↪g Gᶜ := ⟨⟨Subtype.val,Subtype.val_injective⟩,by
    intro u v
    change (u.val≠v.val ∧ ¬G.Adj u.val v.val) ↔ (u≠v ∧ ¬J.Adj u v)
    simp only [ne_eq,Subtype.val_inj]
    rfl⟩
  have loss : Jᶜ.edgeSet.ncard≤Gᶜ.edgeSet.ncard := by
    exact Nat.card_le_card_of_injective _ embed.mapEdgeSet.injective
  have reduced : Odd67ClosurePaths.verify (Fintype.card ↥(Dᶜ)) (δ-1) Jᶜ.edgeSet.ncard=true := by
    rw [card]
    exact Odd67ClosurePaths.weaken loss deficit
  obtain ⟨P⟩ := Odd67ClosurePaths.spanning J (by omega) degree' reduced
    x' y' (fun same=>ne (congrArg Subtype.val same))
  have length : Fintype.card ↥(Dᶜ)-1=Fintype.card V-2 := by omega
  have lift : ComponentPath G (Fintype.card ↥(Dᶜ)-1) x y :=
    ⟨⟨Subtype.val ∘ P.path.vertex,Subtype.val_injective.comp P.path.injective,fun i=>P.path.step i⟩,
      congrArg Subtype.val P.starts,congrArg Subtype.val P.ends⟩
  exact ⟨length ▸ lift⟩

private theorem closure_cycle {m : Nat}
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m (headSurplus m-1) colour sym c} (cut : FirstSeparator K) (links : TwoShortLinks cut)
    (closure : ClosureFits m K.vertices.length cut.removed.ncard (Nat.card cut.A) (Nat.card cut.B) (d cut))
    (leftBudget : cut.A.toSimpleGraphᶜ.edgeSet.ncard≤missingCap m K.vertices.length cut.removed.ncard (Nat.card cut.A) (Nat.card cut.B))
    (rightBudget : cut.B.toSimpleGraphᶜ.edgeSet.ncard≤missingCap m K.vertices.length cut.removed.ncard (Nat.card cut.B) (Nat.card cut.A)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  letI : Fintype cut.B := Fintype.ofFinite cut.B
  let P := cut.A.toSimpleGraph
  let Q := cut.B.toSimpleGraph
  let δ := d cut
  let a := Fintype.card cut.A
  let z := Fintype.card cut.B
  let target := 2*m-a-2
  rw [Nat.card_eq_fintype_card (α := cut.A),Nat.card_eq_fintype_card (α := cut.B)] at closure leftBudget rightBudget
  change ClosureFits m _ _ a z δ at closure
  obtain ⟨la,lb,dmin,short,stock,degreeBudget,span,deleted,joined⟩ := closure
  change Pᶜ.edgeSet.ncard≤missingCap m _ _ a z at leftBudget
  change Qᶜ.edgeSet.ncard≤missingCap m _ _ z a at rightBudget
  have left (v : cut.A) : δ≤TwoPathExtension.degree P.Adj v := Odd64Right.left_minimum cut v
  have right (v : cut.B) : δ≤TwoPathExtension.degree Q.Adj v := Odd64Right.right_minimum cut v
  have connected (D : Set cut.B) (few : D.ncard≤2) : (Q.induce Dᶜ).Connected := by
    rcases joined with credit | ⟨room,credit⟩
    · exact Odd70ClosurePaths.connected_after_pair Q (by omega) right (by omega) D few
    exact Odd64ConnectedPair.connected Q (by omega) right room (by omega) D few
  obtain ⟨q,under,over,⟨R⟩⟩ := Odd70ClosurePaths.short_window Q right degreeBudget stock short
    connected links.b₂ links.b₁ links.bDistinct.symm
  have spanBound : Odd67ClosurePaths.verify a δ Pᶜ.edgeSet.ncard=true :=
    Odd67ClosurePaths.weaken leftBudget span
  have reducedBound : Odd67ClosurePaths.verify (a-1) (δ-1) Pᶜ.edgeSet.ncard=true :=
    Odd67ClosurePaths.weaken leftBudget deleted
  rcases (show q=target ∨ q=target+1 by omega) with rfl|rfl
  · obtain ⟨L⟩ := Odd67ClosurePaths.spanning P (by omega) left spanBound
      links.a₁ links.a₂ links.aDistinct
    exact closes_cycle K cut links L R (by dsimp only [a,target];omega)
  obtain ⟨L⟩ := spanning_after_one P la dmin left reducedBound links.a₁ links.a₂ links.aDistinct
  exact closes_cycle K cut links L R (by dsimp only [a,target];omega)

theorem cycle {m : Nat} (large : 64≤m) (checked : verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (headSurplus m-1) colour sym c} (head : K.vertices.length<Odd64Cuts.middle m)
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
  by_cases complete : ClosureFits m s t a z (degreeAfter s (headSurplus m) t)
  · letI : Fintype cut.B := Fintype.ofFinite cut.B
    have rp := right_budget (by omega) absence cut
    rw [←degreeEq] at complete
    exact closure_cycle cut links complete (by unfold missingCap;omega) (by unfold missingCap;omega)
  have adapt {r reserve : Nat} (fit : Fits m a z (degreeAfter s (headSurplus m) t) r reserve) :
      Fits m a z (d cut) r reserve := by rwa [degreeEq]
  have regular := (possible.resolve_left unpaid).2
  have fits := regular.elim Or.inl (fun rest=>rest.elim (fun h=>Or.inr (Or.inl h))
    (fun last=>last.elim (fun h=>Or.inr (Or.inr h)) (fun h=>(complete h).elim)))
  rcases fits with ⟨pan,big | fit⟩ | ⟨stock,fit,deficit⟩ | ⟨r,fit,clean⟩
  · exact cycle_in_A large cut big (by rw [degreeEq];exact pan)
  · have fit := adapt fit
    obtain ⟨q,low,high,⟨right⟩⟩ := Odd64Right.bounded large cut a links.bDistinct.symm 0 (by decide)
      fit.1 (by simpa only [Nat.sub_zero] using fit.2.1) (by simpa only [Nat.sub_zero] using fit.2.2)
    let p := 2*m+1-(q+4)
    have fits : p<Fintype.card cut.A := by rw [aOrder];dsimp only [lowerPath] at low;dsimp only [p];omega
    have minimum (v : cut.A) : a+2≤2*TwoPathExtension.degree H.Adj v :=
      (show a+2≤2*d cut by rw [degreeEq];exact pan).trans
        (Nat.mul_le_mul_left 2 (Odd64Right.left_minimum cut v))
    obtain ⟨left⟩ := PanconnectedByDeletion.prescribed_path H
      (by rw [aOrder];have lower:=cut.aOrder;have few:=cut.few;have stock:=K.lower;dsimp only [a];omega)
      (by rw [aOrder];exact minimum) links.aDistinct (q := p) (by dsimp only [p];omega) fits
    exact closes_cycle K cut links left right (by dsimp only [p];omega)
  · have fit := adapt fit
    obtain ⟨q,low,high,⟨right⟩⟩ := Odd64Right.bounded large cut a links.bDistinct.symm 2 (by decide)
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
  obtain ⟨q,low,high,⟨right⟩⟩ := Odd64Right.bounded large cut (a-r) links.bDistinct.symm 2 (by decide)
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
    have h := minClean.trans (Odd64Right.left_minimum cut v)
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

end Erdos556External.Odd64HeadTwoGraph
