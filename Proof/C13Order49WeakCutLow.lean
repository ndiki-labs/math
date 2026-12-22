module
import all C13Order49WeakPentagonContacts

/-! The actual weak cut has no profile at defects 52 through 59.
The prescribed returns recruit at least thirty-three vertices on
the two shores. Their attachments cost at most four. -/
namespace Erdos556External.C13Order49WeakCutLow

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge cap complement opposite_rim)
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side oriented independent)
open C13PentagonPartitionBudget (block)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

private def allowance (i : Fin 4) : Nat := if i=3 then 59 else 54+2*i.val
private def helpers (i : Fin 4) : Nat := 4+i.val%2

private theorem stocks (i : Fin 4) :
    C13Order49JointShoreRoutes.Ready 20 19 (allowance i) (helpers i) 4 ∧
    ∀ u v : Fin 18,
      C13Order47OppositeCharge.debt (19-(helpers i+3))
        (20-C13Order49JointShoreRoutes.rightThreshold (allowance i) (helpers i) 4)
        (20-u.val) (19-v.val)≤allowance i →
      17≤u.val ∧ 16≤v.val := by
  fin_cases i <;> decide +kernel

private theorem mode (d : Nat) (upper : d≤59) :
    ∃ i : Fin 4,d≤allowance i := by
  by_cases d54 : d≤54
  · exact ⟨0,by simpa [allowance] using d54⟩
  by_cases d56 : d≤56
  · exact ⟨1,by simpa [allowance] using d56⟩
  by_cases d58 : d≤58
  · exact ⟨2,by simpa [allowance] using d58⟩
  exact ⟨3,by simpa [allowance] using upper⟩

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : C13TerminalChain.Chain G m F [5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (block P F)=Finset.univ)
    (cut : count (P 0) (P 1)≤1)
    (lo : 52≤380-(G.induced F F.injective).edgeCount)
    (hi : 380-(G.induced F F.injective).edgeCount≤59)
    (stable : StableCap (relation G) 20) : G.edgeCount≤391 := by
  classical
  let J := G.induced F F.injective
  let H := relation J
  let defect := 380-J.edgeCount
  have eH : H.edgeCount=J.edgeCount := edge_count _
  have bill := oriented H part proper c
  rw [eH,left,right] at bill
  change J.edgeCount+_=380 at bill
  have sizeR : m=39 := by
    have h := C13TerminalCharges.Chain.size chain
    change 49=m+10 at h
    omega
  obtain ⟨i,amount⟩ := mode defect hi
  have ready : C13Order49JointShoreRoutes.Ready (side part (!c)).card (side part (!!c)).card
      (allowance i) (helpers i) 4 := by
    rw [Bool.not_not,right,left]
    exact (stocks i).1
  obtain ⟨S⟩ := C13Order49JointShoreRoutes.recruit H part (!c) proper (allowance i) (helpers i) 4
    (by rw [Bool.not_not,right,left,eH];exact amount) ready
  have independentU (x : Fin m) (hx : x∈S.left) (y : Fin m) (hy : y∈S.left) :
      ¬H.Adj x y := independent H part proper (!c) _ (S.leftSide hx) _ (S.leftSide hy)
  have independentV (x : Fin m) (hx : x∈S.right) (y : Fin m) (hy : y∈S.right) :
      ¬H.Adj x y := independent H part proper (!!c) _ (S.rightSide hx) _ (S.rightSide hy)
  have capU := C13Order49PureTwoEnvelope.stable_bound chain S.left stable short avoid S.leftOnly independentU
  have capV := C13Order49PureTwoEnvelope.stable_bound chain S.right stable short avoid S.rightOnly independentV
  have budget := S.debt
  rw [Bool.not_not,right,left] at budget
  obtain ⟨uMin,vMin⟩ := (stocks i).2 ⟨S.left.card,by omega⟩ ⟨S.right.card,by omega⟩ budget
  change 17≤S.left.card at uMin
  change 16≤S.right.card at vMin
  have pApart : Disjoint (Set.range (P 0).vertices) (Set.range (P 1).vertices) := apart (by decide)
  have first := C13Order49WeakPentagonContacts.charge_of_large G (P 0) (P 1) F S.left pApart
    (clean 0) (clean 1) short avoid cut independentU uMin stable S.leftOnly
  have second := C13Order49WeakPentagonContacts.charge_of_large G (P 1) (P 0) F S.left pApart.symm
    (clean 1) (clean 0) short avoid (by rw [C13RimCutContacts.symmetric];exact cut) independentU uMin stable S.leftOnly
  have right_zero (i : Fin 2) (entered : 0<(∑ x∈S.left,charge (P i) F x)) :
      ∀ y∈S.right,charge (P i) F y=0 := by
    have existsEntry : ∃ x∈S.left,0<charge (P i) F x := by
      by_contra! missing
      have zero := Finset.sum_eq_zero (fun x hx=>Nat.eq_zero_of_le_zero (missing x hx))
      omega
    obtain ⟨x,hx,hit⟩ := existsEntry
    intro y hy
    by_contra miss
    exact opposite_rim G (P i) F (clean i) avoid
      (fun l lo hi odd=>S.across x hx y hy l (by omega) hi odd) hit (Nat.pos_of_ne_zero miss)
  let A := S.left∪S.right
  have split : Disjoint S.left S.right :=
    C13Order46ShoreRoutes.opposite_disjoint part (!c) S.leftSide S.rightSide
  have atLeast : 33≤A.card := by
    have h := Finset.card_union_of_disjoint split
    change A.card=_ at h
    omega
  let f (x : Fin m) := charge (P 0) F x+charge (P 1) F x
  have paid : (∑ x∈A,f x)≤4 := by
    dsimp only [A,f]
    rw [Finset.sum_union split,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_eq_zero (right_zero 0 first.1),Finset.sum_eq_zero (right_zero 1 second.1)]
    omega
  have charged := complement Finset.univ A (Finset.subset_univ A) f
    (fun i _=>Nat.add_le_add (cap G (P 0) F short (clean 0) i) (cap G (P 1) F short (clean 1) i))
  rw [Finset.card_univ,Fintype.card_fin] at charged
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+(∑ x,f x) at actual
  change 52≤380-J.edgeCount at lo
  omega

#print axioms excludes
end Erdos556External.C13Order49WeakCutLow
