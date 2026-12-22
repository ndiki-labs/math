module
import all C13Order44DenseCut

/-! Christian Hissibini, private. Separate the fees of the retained
bipartite rows and of those paid for by actual missing edges. -/
namespace Erdos556External.C13Order44CleanFee

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13SixGoodCut (kept)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C13Order44DenseCut (DenseParts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

abbrev clean {n : Nat} {G : Graph n} {W : Finset (Fin n)} (D : DenseParts G W) :
    Finset (Fin n) := kept G D.A D.B 1∪kept G D.B D.A 1

theorem dirtyCap {n : Nat} {G : Graph n} {W : Finset (Fin n)} (D : DenseParts G W) :
    (W\clean D).card≤2*((D.A.card*D.B.card-G.edgeCountIn W.toList)/2) := by
  classical
  let U := kept G D.A D.B 1
  let V := kept G D.B D.A 1
  have uSub : U⊆D.A := Finset.filter_subset _ _
  have vSub : V⊆D.B := Finset.filter_subset _ _
  have sub : U∪V⊆W := D.cover ▸ Finset.union_subset_union uSub vSub
  have sSize := Finset.card_union_of_disjoint (D.apart.mono uSub vSub)
  change (U∪V).card=U.card+V.card at sSize
  have size := Finset.card_union_of_disjoint D.apart
  rw [D.cover] at size
  have left := C13SixGoodCut.size G D.A D.B 1
  have right := C13SixGoodCut.size G D.B D.A 1
  rw [D.defectA] at left
  rw [D.defectB] at right
  have remaining := Finset.card_sdiff_of_subset sub
  change (W\clean D).card=W.card-(U∪V).card at remaining
  change D.A.card-(D.A.card*D.B.card-G.edgeCountIn W.toList)/2≤U.card at left
  change D.B.card-(D.A.card*D.B.card-G.edgeCountIn W.toList)/2≤V.card at right
  omega

theorem paysRows {n : Nat} {G : Graph n} (T : Triangular G)
    (D : DenseParts G (exterior T))
    (avoid : ¬G.ContainsCycle 13) (brief : T.route.length≤20)
    (b : Nat) (stock : 4≤b)
    (maxRow : ∀ z∈exterior T,(row G (cliqueSet T.vertices∪pathSet T) z).card≤b) :
    (∑ z∈exterior T,(row G (cliqueSet T.vertices∪pathSet T) z).card)≤
      4*(exterior T).card+2*(clique T.a-2)+6+(b-4)*(exterior T\clean D).card := by
  classical
  let W := exterior T
  let H := marked T
  let U := kept G D.A D.B 1
  let V := kept G D.B D.A 1
  let S := U∪V
  let R := W\S
  let f (z : Fin n) := (row G (cliqueSet T.vertices∪pathSet T) z).card
  let K := cliqueSet T.vertices
  let P := pathSet T
  have uSub : U⊆D.A := Finset.filter_subset _ _
  have vSub : V⊆D.B := Finset.filter_subset _ _
  have sub : S⊆W := by
    change U∪V⊆exterior T
    rw [←D.cover]
    exact Finset.union_subset_union uSub vSub
  have uV := D.apart.mono uSub vSub
  have sSize : S.card=U.card+V.card := Finset.card_union_of_disjoint uV
  have split : S∪R=W := Finset.union_sdiff_of_subset sub
  have remain : Disjoint S R := Finset.disjoint_left.mpr (fun _ hs hr=>(Finset.mem_sdiff.mp hr).2 hs)
  have sizes := Finset.card_union_of_disjoint remain
  rw [split] at sizes
  have fewA := C13Order44DenseCut.atMostOneMarked T avoid D.apart D.cover D.cleanA D.balanceB
  have fewB := C13Order44DenseCut.atMostOneMarked T avoid D.apart.symm
    (by rw [Finset.union_comm];exact D.cover) D.cleanB D.balanceA
  have markedSmall : (H∩S).card≤2 := by
    change (H∩(U∪V)).card≤2
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add fewA fewB)
  have feetU := C13SmallCliquePairedRows.paid (T:=T) brief D.apart
    (by rw [D.cover]) 1 (by have := D.cleanA;omega) (by have := D.balanceB;omega)
  have feetV := C13SmallCliquePairedRows.paid (T:=T) brief D.apart.symm
    (by rw [Finset.union_comm,D.cover]) 1 (by have := D.cleanB;omega) (by have := D.balanceA;omega)
  change (∑ x∈U,(row G P x).card)≤3*U.card+3 at feetU
  change (∑ x∈V,(row G P x).card)≤3*V.card+3 at feetV
  have feet : (∑ z∈S,(row G P z).card)≤3*S.card+6 := by
    rw [show S=U∪V from rfl,Finset.sum_union uV,Finset.card_union_of_disjoint uV]
    omega
  have anchorCount (z : Fin n) (hz : z∈S) :
      (row G K z).card≤1+(if z∈H then clique T.a-2 else 0) := by
    have eq := (earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z
    change (row G K z).card=(attachments G T.vertices z).card at eq
    rw [eq]
    have out := (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (sub hz)
    have k := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal out
    change (attachments G T.vertices z).card≤clique T.a-1 at k
    by_cases hit : z∈H
    · rw [ite_eq_left hit]
      have h : 3≤clique T.a := by unfold clique;omega
      omega
    rw [ite_eq_right hit,Nat.add_zero]
    by_contra! many
    exact hit (Finset.mem_filter.mpr ⟨sub hz,many⟩)
  have stockA := Finset.sum_le_sum anchorCount
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one] at stockA
  have filterEq : S.filter (·∈H)=H∩S := by ext z;simp [and_comm]
  rw [filterEq] at stockA
  have stockA' : (∑ z∈S,(row G K z).card)≤S.card+2*(clique T.a-2) :=
    stockA.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ markedSmall) _)
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have feeEq (z : Fin n) : f z=(row G K z).card+(row G P z).card := by
    change (row G (cliqueSet T.vertices∪pathSet T) z).card=(row G K z).card+(row G P z).card
    unfold row
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have cleanFee : (∑ z∈S,f z)≤4*S.card+2*(clique T.a-2)+6 := by
    simp only [feeEq,Finset.sum_add_distrib]
    omega
  have rest := Finset.sum_le_sum (s:=R) fun z hz=>maxRow z (Finset.sdiff_subset hz)
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at rest
  change (∑ z∈R,f z)≤R.card*b at rest
  change (∑ z∈W,f z)≤4*W.card+2*(clique T.a-2)+6+(b-4)*R.card
  rw [←split,Finset.sum_union remain,Finset.card_union_of_disjoint remain]
  have linear : b=4+(b-4) := by omega
  have factors : R.card*b=4*R.card+(b-4)*R.card := by nth_rw 1 [linear];ring
  rw [factors] at rest
  omega

theorem pays {n : Nat} {G : Graph n} (T : Triangular G) {m : Fin 6}
    (view : C13Order43MotifEmbedding.ModeOf T m) (D : DenseParts G (exterior T))
    (avoid : ¬G.ContainsCycle 13) (brief : T.route.length≤20)
    (b : Nat) (stock : 4≤b)
    (maxRow : ∀ z∈exterior T,(C13Order43MotifPaid.support view z).length≤b) :
    (∑ z∈exterior T,(C13Order43MotifPaid.support view z).length)≤
      4*(exterior T).card+2*(clique T.a-2)+6+(b-4)*(exterior T\clean D).card := by
  simp only [C13Order43MotifPaid.contactCount] at maxRow ⊢
  exact paysRows T D avoid brief b stock maxRow

#print axioms dirtyCap
#print axioms pays
end Erdos556External.C13Order44CleanFee
