module
import all C13Order44CleanFee
import all C13Order45ReturnCounts

/-! Christian Hissibini, private. The two clean shores of a
triangular return contain at most one marked vertex in total. -/
namespace Erdos556External.C13Order45TriangleClean

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13SixGoodCut (kept)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C13Order44DenseCut (DenseParts atMostOneMarked)
open C13Order44CleanFee (clean)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0


theorem cleanMark {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (D : DenseParts G (exterior T)) (avoid : ¬G.ContainsCycle 13) :
    (marked T∩clean D).card≤1 := by
  have same {A B : Finset (Fin n)} (apart : Disjoint A B) (cover : A∪B=exterior T)
      (room : 6≤(kept G A B 1).card) (far : 11≤B.card)
      {x y : Fin n} (hx : x∈marked T∩kept G A B 1) (hy : y∈marked T∩kept G A B 1) : x=y :=
    Finset.card_le_one.mp (atMostOneMarked T avoid apart cover room far) x hx y hy
  have opposite {x y : Fin n} (left : x∈kept G D.A D.B 1) (right : y∈kept G D.B D.A 1)
      (xMark : x∈marked T) (yMark : y∈marked T) : False := by
    obtain ⟨P⟩ := C13SixGoodCut.odd G D.apart 1 1 (r:=4) (by decide)
      (by have := D.cleanA;omega) (by have := D.balanceB;omega)
      (by have := D.cleanA;omega) left right
    rw [D.cover] at P
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [tri];decide) (by decide) xMark yMark ⟨P⟩
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xm,xc⟩ := Finset.mem_inter.mp hx
  obtain ⟨ym,yc⟩ := Finset.mem_inter.mp hy
  change x∈kept G D.A D.B 1∪kept G D.B D.A 1 at xc
  change y∈kept G D.A D.B 1∪kept G D.B D.A 1 at yc
  rcases Finset.mem_union.mp xc with xa|xb <;> rcases Finset.mem_union.mp yc with ya|yb
  · exact same D.apart D.cover D.cleanA D.balanceB (Finset.mem_inter.mpr ⟨xm,xa⟩) (Finset.mem_inter.mpr ⟨ym,ya⟩)
  · exact (opposite xa yb xm ym).elim
  · exact (opposite ya xb ym xm).elim
  exact same D.apart.symm (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA
    (Finset.mem_inter.mpr ⟨xm,xb⟩) (Finset.mem_inter.mpr ⟨ym,yb⟩)

theorem pays {n : Nat} {G : Graph n} (T : Triangular G)
    (D : DenseParts G (exterior T))
    (tri : T.a=0) (avoid : ¬G.ContainsCycle 13) (brief : T.route.length≤20)
    (maxRow : ∀ z∈exterior T,(row G (cliqueSet T.vertices∪pathSet T) z).card≤6) :
    (∑ z∈exterior T,(row G (cliqueSet T.vertices∪pathSet T) z).card)≤
      4*(exterior T).card+7+(exterior T\clean D).card+
      ((exterior T).filter (fun z=>6≤(row G (cliqueSet T.vertices∪pathSet T) z).card)).card := by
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
  have markedSmall : (H∩S).card≤1 := cleanMark T tri D avoid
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
  have stockA' : (∑ z∈S,(row G K z).card)≤S.card+1 := by
    have rEq : clique T.a-2=1 := by rw [tri];decide
    rw [rEq,Nat.mul_one] at stockA
    exact stockA.trans (Nat.add_le_add_left markedSmall _)
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have feeEq (z : Fin n) : f z=(row G K z).card+(row G P z).card := by
    change (row G (cliqueSet T.vertices∪pathSet T) z).card=(row G K z).card+(row G P z).card
    unfold row
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have cleanFee : (∑ z∈S,f z)≤4*S.card+7 := by
    simp only [feeEq,Finset.sum_add_distrib]
    omega
  let Z := W.filter (fun z=>6≤f z)
  have dirtyRow (z : Fin n) (hz : z∈R) : f z≤5+(if z∈Z then 1 else 0) := by
    by_cases atZ : z∈Z
    · simpa [atZ,f] using maxRow z (Finset.sdiff_subset hz)
    simp [atZ]
    by_contra! large
    exact atZ (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz,large⟩)
  have toll := Finset.sum_le_sum dirtyRow
  rw [Finset.sum_add_distrib,←Finset.sum_filter] at toll
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at toll
  have tollCount : (R.filter (·∈Z)).card≤Z.card := by
    apply Finset.card_le_card
    exact fun _ h=>(Finset.mem_filter.mp h).2
  have exact : (∑ z∈R,f z)≤5*R.card+Z.card := by omega
  change (∑ z∈W,f z)≤4*W.card+7+R.card+Z.card
  rw [←split,Finset.sum_union remain,Finset.card_union_of_disjoint remain]
  omega

#print axioms cleanMark
#print axioms pays
end Erdos556External.C13Order45TriangleClean
