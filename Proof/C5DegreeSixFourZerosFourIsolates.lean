module
import all C5FourShoreStrong

/-! The four-zero, four-isolate degree-six profile.
Density forces five large rows and every positive row to have two contacts
in the zero shore. Two large rows share an anchor. The zero-shore contact
pattern then closes a pentagon. -/
namespace Erdos556External.C5DegreeSixFourZerosFourIsolates

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching C5ExteriorSideCounts
open C5IndependentNearMatching
open scoped BigOperators
set_option autoImplicit false

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x,G.degree x≤6) (degree : G.degree v=6)
    (fourZero : (zeroRows G v).card=4) (fourIsolates : (isolates G v).card=4) : False := by
  classical
  let H := relation G
  let N := near G v
  let I := isolates G v
  let A := active G v
  let B := insert v N
  let E := exterior G v
  let Z := zeroRows G v
  let P := E\Z
  let L := singleRows G v
  let Q := twice G v
  let T := largeRows G v
  change Z.card=4 at fourZero
  change I.card=4 at fourIsolates
  have zIn : Z⊆E := zero_subset G v
  have noThree (U : Finset (Fin 17)) (uIn : U⊆Z) (three : U.card=3) :
      ¬UniqueNeighbour H U := by
    intro good
    have apart : Disjoint N U := (near_disjoint_ext G v).mono_right (uIn.trans zIn)
    have bill := C5ZeroAttachmentReserve.budget_of_matching G v avoid noMatching U apart
      (fun a ha b hb=>zero_far G v ha (uIn hb)) good
    change 2*G.degree v+I.card+3*U.card≤24 at bill
    omega
  have nearly := C5FourDenseShore.of_no_three_matching G Z noThree
  have capP (x : Fin 17) (hx : x∈P) : G.degreeIn Z.toList x≤2 :=
    C5FourDenseShore.cap G Z fourZero nearly avoid x (Finset.mem_sdiff.mp hx).2
  obtain ⟨fits,_,total,_,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree,fourIsolates] at total aSize
  rw [degree] at fits eSize lSize
  change A.card=2 at aSize
  change E.card=10 at eSize
  have room := fits.2.1
  change Z.card+Q.card+T.card≤16-6 at room
  have available : L.card+Q.card+T.card=6 := by omega
  have pSize : P.card=6 := by
    have split := Finset.card_sdiff_add_card_eq_card zIn
    change P.card+Z.card=E.card at split
    omega
  have eA := G.edgeCountIn_le_pairBudget A.toList
  rw [Finset.length_toList,aSize] at eA
  change G.edgeCountIn A.toList≤1 at eA
  have eZ := G.edgeCountIn_le_pairBudget Z.toList
  rw [Finset.length_toList,fourZero] at eZ
  change G.edgeCountIn Z.toList≤6 at eZ
  have exactLedger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    G.cutCount E.toList B.toList at exactLedger
  rw [degree] at exactLedger
  have boundCut := C5LargeAttachmentCapacity.cut_le G v
  have tExact := C5LargeAttachmentCapacity.cap G v avoid 6 maxDegree
  change G.cutCount E.toList B.toList≤L.card+2*Q.card+∑ x∈T,(row G v x).card at boundCut
  change (∑ x∈T,(row G v x).card)+I.card≤I.card*6 at tExact
  rw [fourIsolates] at tExact
  have pApart : Disjoint Z P := Finset.disjoint_sdiff
  have eSplit := edge_split G Z P pApart
  rw [Finset.union_sdiff_of_subset zIn,edges_positive G v avoid,
    C5LargeAttachmentCapacity.cut_comm G Z P,cut_sum] at eSplit
  change G.edgeCountIn E.toList=G.edgeCountIn Z.toList+G.edgeCountIn L.toList+
    ∑ x∈P,G.degreeIn Z.toList x at eSplit
  have lCap := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lCap
  have cutCap := Finset.sum_le_card_nsmul P (G.degreeIn Z.toList) 2 capP
  rw [pSize] at cutCap
  change (∑ x∈P,G.degreeIn Z.toList x)≤12 at cutCap
  have tFive : T.card=5 := by omega
  have combined : 17≤G.edgeCountIn Z.toList+∑ x∈P,G.degreeIn Z.toList x := by omega
  have zFive : G.edgeCountIn Z.toList=5 := by
    by_contra notFive
    have six : G.edgeCountIn Z.toList=6 := by omega
    have small := Finset.sum_le_card_nsmul P (G.degreeIn Z.toList) 1
      (fun x hx=>C5FourDenseShore.complete_cap G Z fourZero six avoid x (Finset.mem_sdiff.mp hx).2)
    rw [pSize] at small
    change (∑ x∈P,G.degreeIn Z.toList x)≤6 at small
    omega
  have contacts (x : Fin 17) (hx : x∈P) : G.degreeIn Z.toList x=2 := by
    have small := Finset.sum_le_card_nsmul (P.erase x) (G.degreeIn Z.toList) 2
      (fun y hy=>capP y (Finset.mem_of_mem_erase hy))
    rw [Finset.card_erase_of_mem hx,pSize] at small
    change (∑ y∈P.erase x,G.degreeIn Z.toList y)≤10 at small
    have split := Finset.sum_erase_add P (G.degreeIn Z.toList) hx
    have xCap := capP x hx
    omega
  have tIn : T⊆P := large_subset G v
  obtain ⟨x,xT,y,yT,xy⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  have xMany := (Finset.mem_filter.mp xT).2
  have yMany := (Finset.mem_filter.mp yT).2
  obtain ⟨u,ux,uy⟩ := C5ZeroEdgeAttachments.intersects I _ _
    (C5ZeroEdgeAttachments.row_inside G v x avoid xT)
    (C5ZeroEdgeAttachments.row_inside G v y avoid yT) (by omega)
  have xC := contacts x (tIn xT)
  have yC := contacts y (tIn yT)
  rw [degree_card] at xC yC
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by rw [xC]; decide)
  obtain ⟨c,hc,d,hd,cd⟩ := Finset.one_lt_card.mp (by rw [yC]; decide)
  have aZ : a∈Z := (Finset.mem_filter.mp ha).1
  have bZ : b∈Z := (Finset.mem_filter.mp hb).1
  have cZ : c∈Z := (Finset.mem_filter.mp hc).1
  have dZ : d∈Z := (Finset.mem_filter.mp hd).1
  have xa : H.Adj x a := (Finset.mem_filter.mp ha).2
  have xb : H.Adj x b := (Finset.mem_filter.mp hb).2
  have yc : H.Adj y c := (Finset.mem_filter.mp hc).2
  have yd : H.Adj y d := (Finset.mem_filter.mp hd).2
  have abEdge := C5FourShoreStrong.contact_adjacent G Z fourZero nearly (by omega) avoid
    (Finset.mem_sdiff.mp (tIn xT)).2 aZ bZ ab xa xb
  have clash {a b : Fin 17} (aZ : a∈Z) (bZ : b∈Z) (xa : H.Adj x a) (yb : H.Adj y b)
      (ab : H.Adj a b) : False :=
    xy (C5ZeroEdgeAttachments.coincides_of_shared_anchor G v avoid aZ bZ ux uy
      ab (H.symmetric xa) (H.symmetric yb))
  by_cases eqC : a=c
  · exact clash bZ cZ xb yc (eqC ▸ H.symmetric abEdge)
  by_cases eqD : a=d
  · exact clash bZ dZ xb yd (eqD ▸ H.symmetric abEdge)
  by_cases ac : H.Adj a c
  · exact clash aZ cZ xa yc ac
  exact clash aZ dZ xa yd (nearly aZ cZ dZ eqC eqD cd ac)

#print axioms excluded
end Erdos556External.C5DegreeSixFourZerosFourIsolates
