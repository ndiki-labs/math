module
import all Erdos556External.SourceParityAttachments798
import all Erdos556External.TailJCodegrees

/-! Private #556, Christian Hissibini. Next full J-return development lot.
r85 IMPAIRS-HALL-FAMILLES-DE-FORT-DEGRE.md, lines 23--40:
506-codegree, independence at most two, and strong independence at most21
bound the weak intervals by504. Every order, parity attachment, allocation
and cycle below is on actual vertices. The low-band family, real cleaned
sides/clique ceiling and three-connected branch remain explicit inputs.
The separated branch, full low-family cap, disjoint pivot reserves, FLPS
and master are NOT asserted. Helpers are not separate progress units.
-/

namespace Erdos556External.TailWitnessHamilton
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open SourceParityAttachments798
open scoped Classical
set_option autoImplicit false
universe u v

theorem independenceTwo {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family, 5*vertices.length ≤
      10*(neighbours vertices colour c u).length+4*m)
    (cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length) :
    ∀ S : Set {v : Fin N // v ∈ family},
      ((WitnessHamilton798.codegreeGraph vertices colour c 506).induce {v | v ∈ family}).IsIndepSet S → S.ncard ≤ 2 := by
  classical
  intro S independent
  let xs := S.toFinite.toFinset.toList
  let ys := xs.map Subtype.val
  have xsDistinct : xs.Nodup := Finset.nodup_toList _
  have ysDistinct : ys.Nodup := xsDistinct.map Subtype.val_injective
  have subset : ys ⊆ family := by
    intro v hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  have noEdges : ∀ u ∈ ys, ∀ v ∈ ys, u ≠ v → ¬ (506 ≤ (common vertices colour c u v).length) := by
    intro u hu v hv different large
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    have uS : u' ∈ S := by simpa [xs] using hu'
    have vS : v' ∈ S := by simpa [xs] using hv'
    exact independent uS vS (fun h => different (congrArg Subtype.val h)) ⟨different,large⟩
  have bound := (Erdos556External.TailJCodegrees.band_independence tail vertices family colour c band cutOrder).2
    ys subset ysDistinct noEdges
  have count : ys.length=S.ncard := by
    simp only [ys,List.length_map,xs,Finset.length_toList]
    exact (Set.ncard_eq_toFinset_card S).symm
  omega


#print axioms Erdos556External.TailWitnessHamilton.independenceTwo

end Erdos556External.TailWitnessHamilton


namespace Erdos556External.TailExactWitnessOrder
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open SourceParityAttachments798
open scoped Classical
set_option autoImplicit false
universe u v

theorem exists_exact_order {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family, 5*vertices.length ≤
      10*(neighbours vertices colour c u).length+4*m)
    (cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 506) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Erdos556Splices.Chain (Strong vertices colour c 506) order ∧
      order.length=m ∧ order ⊆ family ∧ order.head?=some u ∧ order.getLast?=some v := by
  classical
  let G := WitnessHamilton798.codegreeGraph vertices colour c 506
  let H : SimpleGraph {v : Fin N // v ∈ family} := G.induce {v | v ∈ family}
  have deletion := FiniteCutBridge.connectedAfterTwo_onFamily G family distinct connected
  have independent := TailWitnessHamilton.independenceTwo m tail vertices family colour c band cutOrder
  have count : Fintype.card {v : Fin N // v ∈ family}=family.length := by
    let equivalence : {v : Fin N // v ∈ family} ≃ {v : Fin N // v ∈ family.toFinset} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    have cardinal := Fintype.card_congr equivalence
    rw [Fintype.card_coe,List.toFinset_card_of_nodup distinct] at cardinal
    exact cardinal
  have enoughCarrier : m ≤ Fintype.card {v : Fin N // v ∈ family} := count.symm ▸ enough
  obtain ⟨order,simple,chain,size,first,last⟩ := PrescribedSuborder.exists_prescribed_order
    (V := {v : Fin N // v ∈ family}) H independent deletion m (by omega) enoughCarrier
    ⟨u,hu⟩ ⟨v,hv⟩ (fun h => different (congrArg Subtype.val h))
  let real := order.map Subtype.val
  refine ⟨real,simple.map Subtype.val_injective,?_,?_,?_,?_,?_⟩
  · exact ExactWitnessOrder798.chainMap Subtype.val (fun _ _ h => h) chain
  · simpa only [real,List.length_map] using size
  · intro x hx
    obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
    exact x'.property
  · change (order.map Subtype.val).head?=some u
    rw [List.head?_map,first]
    rfl
  · change (order.map Subtype.val).getLast?=some v
    rw [List.getLast?_map,last]
    rfl


#print axioms Erdos556External.TailExactWitnessOrder.exists_exact_order

end Erdos556External.TailExactWitnessOrder


namespace Erdos556External.TailBoundedWitnessOrder
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open SourceParityAttachments798
open scoped Classical
set_option autoImplicit false
universe u v

theorem band_caps {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family,5*vertices.length ≤
      10*(neighbours vertices colour c u).length+4*m)
    (cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length) :
    IndependenceBound (Strong vertices colour c 506) family 2 ∧
      IndependenceBound (Strong vertices colour c (m+1)) family 21 := by
  have bounds := TailJCodegrees.band_independence tail vertices family colour c band cutOrder
  constructor
  · intro xs subset distinct independent
    apply bounds.2 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩
  · intro xs subset distinct independent
    apply bounds.1 xs subset distinct
    intro u hu v hv different large
    exact independent u hu v hv different ⟨different,large⟩


#print axioms Erdos556External.TailBoundedWitnessOrder.band_caps

theorem exists_order_budget504 {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup) (enough : m ≤ family.length)
    (band : ∀ u ∈ family,5*vertices.length ≤
      10*(neighbours vertices colour c u).length+4*m)
    (cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 506) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Nodup ∧
      Chain (Strong vertices colour c 506) order ∧ order.length=m ∧ order ⊆ family ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ 504 := by
  obtain ⟨initial,initialDistinct,initialChain,size,subset,first,last⟩ :=
    TailExactWitnessOrder.exists_exact_order m tail vertices family colour c distinct enough
      band cutOrder connected u v hu hv different
  have symmetric (threshold : Nat) : ∀ {x y},
      Strong vertices colour c threshold x y → Strong vertices colour c threshold y x := by
    intro x y h
    exact ⟨h.1.symm,by rw [← common_symm vertices colour c x y]; exact h.2⟩
  have irrefl : ∀ x,¬ Strong vertices colour c (m+1) x x := fun _ h => h.1 rfl
  have allowed : ∀ {x y},Strong vertices colour c (m+1) x y → Strong vertices colour c 506 x y := by
    intro x y h
    exact ⟨h.1,Nat.le_trans (by omega) h.2⟩
  have caps := band_caps m tail vertices family colour c band cutOrder
  have lowCap : IndependenceBound (Strong vertices colour c 506) initial 2 := by
    intro xs inInitial distinct independent
    exact caps.1 xs (List.Subset.trans inInitial subset) distinct independent
  have highCap : IndependenceBound (Strong vertices colour c (m+1)) initial 21 := by
    intro xs inInitial distinct independent
    exact caps.2 xs (List.Subset.trans inInitial subset) distinct independent
  have initialGood : Good (Strong vertices colour c 506) initial u v initial :=
    ⟨List.Perm.refl _,⟨initialDistinct,initialChain⟩,first,last⟩
  obtain ⟨order,good,budget⟩ := WeakTailBound.exists_bounded_order
    (Strong vertices colour c 506) (Strong vertices colour c (m+1))
    (symmetric 506) (symmetric (m+1)) irrefl allowed initial u v ⟨initial,initialGood⟩ 21 lowCap highCap
  have bound21 : triangleBound 21=252 := by decide
  rw [bound21] at budget
  refine ⟨order,good.2.1.1,good.2.1.2,good.1.length_eq.trans size,?_,good.2.2.1,good.2.2.2,by omega⟩
  intro x hx
  exact subset (good.1.mem_iff.mp hx)


#print axioms Erdos556External.TailBoundedWitnessOrder.exists_order_budget504

end Erdos556External.TailBoundedWitnessOrder


namespace Erdos556External.TailAnchoredWitnessChain
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open SourceParityAttachments798
open scoped Classical
set_option autoImplicit false
universe u v

set_option maxHeartbeats 0 in
theorem allocate_chain {N : Nat} (m : Nat) (positive : 0 < m)
    (vertices : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (order : List (Fin N)) (distinct : order.Nodup) (size : order.length=m)
    (chain : Chain (Strong vertices colour c 506) order)
    (budget : weakCount (weakOf (Strong vertices colour c (m+1))) order ≤ 504)
    (outside : ∀ u ∈ order,∀ x ∈ vertices,u ≠ x) (a b : Fin N) :
    ∃ allocated : OddReturn.ReservedChain (fun u v => colour u v=c) m,
      (∀ i,allocated.witness i=order[i.val]) ∧
      ∀ i,allocated.anchor i ∈ vertices ∧ allocated.anchor i ≠ a ∧ allocated.anchor i ≠ b := by
  classical
  subst m
  let p := IndexedPaths.ofList order ⟨distinct,chain⟩ rfl
  let weak := weakOf (Strong vertices colour c (order.length+1))
  obtain ⟨t,indices,count,indexDistinct,covered⟩ := WeakSlotCatalogue.catalogue weak order distinct
  let choices := fun i : Fin (order.length-1) => common vertices colour c
    (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩)
  have choicesDistinct : ∀ i,(choices i).Nodup := fun i => common_distinct _ _ _ _ _ verticesDistinct
  have choicesLow : ∀ i,506 ≤ (choices i).length := fun i => (p.step i).2
  have weakEnough : ∀ j,t+[a,b].length ≤ (choices (indices j)).length := by
    intro j
    have low := choicesLow (indices j)
    have bound : t ≤ 504 := Nat.le_trans count budget
    simp only [List.length_cons,List.length_nil]
    omega
  have strongEnough : ∀ i,(∀ j,indices j ≠ i) →
      (order.length-1)+[a,b].length ≤ (choices i).length := by
    intro i absent
    have strong : Strong vertices colour c (order.length+1)
        (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩) := by
      apply Classical.byContradiction
      intro notStrong
      have isWeak : weak order[i.val] order[i.val+1]=true := by
        change weakOf (Strong vertices colour c (order.length+1))
          (p.vertex ⟨i.val,by omega⟩) (p.vertex ⟨i.val+1,by omega⟩)=true
        simp [weakOf,notStrong]
      obtain ⟨j,equal⟩ := (covered i).mp isWeak
      exact absent j equal
    have degree : order.length+1 ≤ (choices i).length := strong.2
    change (order.length-1)+[a,b].length ≤ (choices i).length
    simp only [List.length_cons,List.length_nil]
    omega
  obtain ⟨anchors,anchorDistinct,selected⟩ := SparseWeakAllocation.select_sparse indices indexDistinct
    choices [a,b] choicesDistinct weakEnough strongEnough
  let allocated : OddReturn.ReservedChain (fun u v => colour u v=c) order.length := {
    witness := p.vertex
    anchor := anchors
    witnessesDistinct := p.injective
    anchorsDistinct := anchorDistinct
    disjoint := by
      intro i j
      have member := (mem_common vertices colour c _ _ _).mp (selected j).1
      exact outside _ (List.getElem_mem _) _ member.1
    enter := fun i => (common_transition vertices colour symmetric c _ _ _ (selected i).1).1
    leave := fun i => (common_transition vertices colour symmetric c _ _ _ (selected i).1).2 }
  refine ⟨allocated,fun _ => rfl,?_⟩
  intro i
  have member := (mem_common vertices colour c _ _ _).mp (selected i).1
  have fresh := (selected i).2
  change anchors i ∈ vertices ∧ anchors i ≠ a ∧ anchors i ≠ b
  exact ⟨member.1,fun equal => fresh (by simp [equal]),fun equal => fresh (by simp [equal])⟩


#print axioms Erdos556External.TailAnchoredWitnessChain.allocate_chain

end Erdos556External.TailAnchoredWitnessChain


namespace Erdos556External.TailParityEdgeCycle
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open SourceParityAttachments798
open scoped Classical
set_option autoImplicit false
universe u v

theorem cycle_from_parity_edge {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup) (familyDistinct : family.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (enough : m ≤ family.length)
    (band : ∀ u ∈ family,5*vertices.length ≤
      10*(neighbours vertices colour c u).length+4*m)
    (cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 506) family)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (a b u v : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDistinct : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ family) (vIn : v ∈ family) (endsDistinct : u ≠ v)
    (startAttach : colour b u=c) (endAttach : colour v a=c) :
    MonochromaticCycle (2*m+1) colour := by
  have positive : 0 < m := by omega
  obtain ⟨order,distinct,chain,size,subset,first,last,budget⟩ := TailBoundedWitnessOrder.exists_order_budget504
    m tail vertices family colour c familyDistinct enough band cutOrder connected u v uIn vIn endsDistinct
  obtain ⟨allocated,witnessEq,anchorFresh⟩ := TailAnchoredWitnessChain.allocate_chain m positive
    vertices verticesDistinct colour symmetric c order distinct size chain budget
    (fun w hw x hx => outside w (subset hw) x hx) a b
  have witnessFirst : allocated.witness ⟨0,positive⟩=u := by
    rw [witnessEq]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have witnessLast : allocated.witness ⟨m-1,by omega⟩=v := by
    rw [witnessEq]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size] using Option.some.inj last
  have witnessIn : ∀ i,allocated.witness i ∈ family := by
    intro i
    rw [witnessEq]
    exact subset (List.getElem_mem _)
  let inside : OddWindows.Path (fun x y => colour x y=c) 2 :=
    IndexedPaths.ofList [a,b] ⟨by simp [marksDistinct],.cons parityEdge (.single b)⟩ rfl
  have witnessFresh : ∀ i j,inside.vertex i ≠ allocated.witness j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      change a ≠ allocated.witness j
      exact (outside _ (witnessIn j) a aIn).symm
    · have equal : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      change b ≠ allocated.witness j
      exact (outside _ (witnessIn j) b bIn).symm
  have anchorsFresh : ∀ i j,inside.vertex i ≠ allocated.anchor j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      change a ≠ allocated.anchor j
      exact (anchorFresh j).2.1.symm
    · have equal : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      change b ≠ allocated.anchor j
      exact (anchorFresh j).2.2.symm
  have exit : colour (inside.vertex ⟨1,by decide⟩) (allocated.witness ⟨0,positive⟩)=c := by
    rw [witnessFirst]
    exact startAttach
  have enter : colour (allocated.witness ⟨m-1,by omega⟩) (inside.vertex ⟨0,by decide⟩)=c := by
    rw [witnessLast]
    exact endAttach
  let back : OddReturn.ReturnFor colour c inside allocated.witness := {
    chain := allocated
    witnessesInFamily := fun i => ⟨i,rfl⟩
    positiveWitnesses := positive
    positivePath := by decide
    witnessFresh := witnessFresh
    anchorFresh := anchorsFresh
    exit := exit
    enter := enter }
  exact OddReturn.ReturnFor.closeOdd (D := 1) back (by omega)


#print axioms Erdos556External.TailParityEdgeCycle.cycle_from_parity_edge

end Erdos556External.TailParityEdgeCycle


namespace Erdos556External.TailSourceParityAttachments
open SimpleGraph Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 LowBandStructure798
open TriangleFreeBound OptimalWitnessOrder WeakTails
open SourceParityAttachments798
open scoped Classical
set_option autoImplicit false
universe u v

theorem side_margin (m : Nat) (tail : 1499≤m) : m+cliqueCeiling m+2≤TailJGeometry.sideLower m := by
  unfold cliqueCeiling TailJGeometry.sideLower
  omega

theorem cycle_from_cleaned_sides {N : Nat} (m : Nat) (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (witnessesOutside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ family.length)
    (manySides : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (internalPalette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (band : ∀ u ∈ family,5*(sides 0++sides 1).length ≤
      10*(neighbours (sides 0++sides 1) colour green u).length+4*m)
    (connected : LowBandDichotomy798.ThreeConnected (Strong (sides 0++sides 1) colour green 506) family) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  · have sideSizes : ∀ i,m+cliqueCeiling m+2 ≤ (sides i).length := by
      intro i
      exact Nat.le_trans (side_margin m tail) (manySides i)
    obtain ⟨i,a,aIn,b,bIn,different,edge,aDegree,bDegree⟩ :=
      SourceParityRecruitment.exists_parity_edge (by omega) sides family sidesDistinct familyDistinct
        disjointSides witnessesOutside manyWitnesses sideSizes colour symmetric red green
        internalPalette cutPalette cliqueBound cycle
    obtain ⟨u,uIn,v,vIn,endsDistinct,startAttach,endAttach⟩ :=
      SourceParityAttachments798.distinct_attachments family familyDistinct colour symmetric green a b aDegree bDegree
    have fullCutDistinct : (sides 0++sides 1).Nodup :=
      List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,disjointSides⟩
    have cutOrder : 2*TailJGeometry.sideLower m ≤ (sides 0++sides 1).length := by
      have first := manySides 0
      have second := manySides 1
      rw [List.length_append]
      omega
    have sideIncluded : ∀ j : Fin 2,sides j ⊆ sides 0++sides 1 := by
      intro j x hx
      have hj := j.isLt
      have cases : j.val=0 ∨ j.val=1 := by omega
      rcases cases with zero | one
      · have eq : j=0 := Fin.ext zero
        subst j
        exact List.mem_append_left _ hx
      · have eq : j=1 := Fin.ext one
        subst j
        exact List.mem_append_right _ hx
    have fullOutside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x := by
      intro w hw x hx
      rcases List.mem_append.mp hx with first | second
      · exact witnessesOutside 0 w hw x first
      · exact witnessesOutside 1 w hw x second
    exact TailParityEdgeCycle.cycle_from_parity_edge m tail
      (sides 0++sides 1) family fullCutDistinct familyDistinct colour symmetric green
      (by omega) band cutOrder connected fullOutside
      a b u v (sideIncluded i aIn) (sideIncluded i bIn) different edge
      uIn vIn endsDistinct startAttach endAttach


#print axioms Erdos556External.TailSourceParityAttachments.cycle_from_cleaned_sides

end Erdos556External.TailSourceParityAttachments

