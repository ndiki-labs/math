module
import all C13SixCoupledProfile

/-! Christian Hissibini, private. The numeric profile exposed here is
extracted from one actual six-clique exterior and one shortest return. -/
namespace Erdos556External.C13SixPhysicalProfile

open C13SixCoupledProfile (Actual)
open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueNineShortBudget
open C13CliqueSixLongBudget C13CliqueSixOffRows C13SixThirtyFastArithmetic C13SixReturnCredit
open C13SixMarkedReturnDebits (markLoss lengthLoss)
open C13SixCoreRichBudget (cutCap lightCap)
open C13SixMarkedEndpointCounts (fourEdgeCap fourCredit)
open C13SixLightEndpointCounts (emptyBill edgeBill slotLoss)
open C13CliqueSixPathContacts (ends)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem extract {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (width : W.card=31)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (t : Fin 6)
    (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    (capW : G.edgeCountIn W.toList≤223)
    (crowd : 28≤(C13SixActiveChain.live G (f:=f) W).card→G.edgeCountIn W.toList≤208)
    (lo : 4≤(marked G f W).card) (hi : (marked G f W).card≤21)
    (dense : 392≤fixed 11 (marked G f W).card (ends M) t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    let H := marked G f W
    let L := W\H
    ∃ P : Actual H.card,P.eL=G.edgeCountIn L.toList ∧ P.cut=directed G H L := by
  classical
  intro H L
  let U := C13SixActiveChain.live G (f:=f) W
  let fee := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  change 28≤U.card→G.edgeCountIn W.toList≤208 at crowd
  change 4≤H.card at lo
  change H.card≤21 at hi
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ h l=>(Finset.mem_sdiff.mp l).2 h)
  have union : H∪L=W := Finset.union_sdiff_of_subset hW
  have lSize : L.card=31-H.card := by rw [←width];exact Finset.card_sdiff_of_subset hW
  have lFit := (Finset.card_le_card lW).trans_eq width
  have edgeSplit := (liveEdgeSplit%) G H L apart
  rw [union] at edgeSplit
  have gain := C13SixReturnCredit.paid M long W out off
  have eqGain : credit M H+credit M L=credit M W := by
    unfold credit
    rw [←Finset.sum_union apart,union]
  have feeEq : fee=(∑ x∈W,(slots M x).card)+U.card := by
    unfold fee U C13SixActiveChain.live
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have uFit : U.card≤31 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq width
  have sparse : 208<G.edgeCountIn W.toList→U.card≤27 := by
    intro large
    by_contra! bad
    exact (Nat.not_le_of_lt large) (crowd (by omega))
  have plain : fee≤128 := by omega
  have allFee : fee+credit M H+credit M L≤128 := by omega
  have sparseFee (big : 208<G.edgeCountIn W.toList) : fee+credit M H+credit M L≤124 := by
    have fit := sparse big
    omega
  have actual := C13SixCoreRichBudget.pack M long brief W (by omega) avoid out off
  change Nonempty (C13SixCoreRichBudget.Budget M W H L) at actual
  obtain ⟨D⟩ := actual
  obtain ⟨q,qFit,fourCap,fourPay⟩ := C13SixMarkedEndpointCounts.four M long brief W out off t chord
  have short := (C13SixMarkedEndpointCounts.two M long brief W out off t chord).2
  have range : ∃ j : Fin 3,j.val=ends M := ⟨⟨_,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩,rfl⟩
  obtain ⟨j,jEq⟩ := range
  have light := C13CliqueSixRemainder.paid G L lFit avoid
  have eqFast := fastCap_exact ⟨L.card,by omega⟩
  change C13CliqueSixRemainder.cap L.card=fastCap L.card at eqFast
  rw [eqFast] at light
  have cutSize : directed G H L≤H.card*L.card := by
    rw [C13CliqueTenRowLedger.directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  refine ⟨⟨t,j,D.rich,D.components,D.active,q,G.edgeCountIn H.toList,directed G H L,
    G.edgeCountIn L.toList,fee,credit M H,credit M L,G.edgeCountIn W.toList,lo,hi,
    by simpa only [jEq] using dense,edgeSplit,capW,plain,sparseFee,allFee,⟨D.markedFit,qFit⟩,
    ⟨D.activeFit.1,by simpa only [←lSize] using D.activeFit.2,D.coreEmpty⟩,
    le_min (edges_cap G H) (le_min D.markedEdges fourCap),?_,?_,?_,max_le D.markedCredit fourPay,
    D.lightCredit,?_,?_,?_⟩,rfl,rfl⟩
  · rw [←lSize]
    exact le_min light D.lightEdges
  · intro order
    exact C13TwelveWithoutSeven.paid G L (lSize.trans order) noSeven
  · rw [←lSize,←width]
    exact ⟨D.cutLower,le_min cutSize D.cut⟩
  · rw [←lSize]
    exact short
  · rw [←lSize]
    have localCut := C13SixDenseLight.paid M long W out avoid noSeven
    have lUpper : (W\marked G f W).card≤27 := by change L.card≤27;omega
    exact fun lower many=>localCut lower lUpper many
  · rw [←lSize]
    exact C13SixLightEndpointCounts.paid M long brief W (by omega) out off avoid t chord

#print axioms extract
end Erdos556External.C13SixPhysicalProfile

