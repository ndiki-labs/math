module
import all C13Order49OneHeptagonNumbers

/-! Close the actual terminal pentagon–heptagon cut. The smallest
defect interval uses the stability bound. The other intervals use the
kernel-checked common attachment budgets. -/
namespace Erdos556External.C13Order49OneHeptagon

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C13TerminalChain C13TerminalCutNumbers C13BipartiteDefects
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation edge_count)
open C13Order49OneHeptagonNumbers (Joint Better Interval Valid)
open C13Order49JointShoreRoutes (rightThreshold)
open C13Order49JointRimContacts (fee)
open C13Order49ImprovedShore (saving)
open C13WideSuffixBudget (reducedCut)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem joint {m : Nat} (G : Graph 49) (L : Fin m ↪ Fin 49)
    (chain : Chain G m L [5,7]) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (lo hi f g : Nat)
    (sizes : (side part c).card≤20 ∧ (side part (!c)).card≤20)
    (checked : Joint (side part c).card (side part (!c)).card lo hi f g)
    (lower : lo≤(side part c).card*(side part (!c)).card-(G.induced L L.injective).edgeCount)
    (upper : (side part c).card*(side part (!c)).card-(G.induced L L.injective).edgeCount≤hi) :
    False := by
  let H := relation (G.induced L L.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-(G.induced L L.injective).edgeCount
  have mass := C13TerminalCharges.Chain.size chain
  have mSize : m=37 := by change 49=m+12 at mass;omega
  have e : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  obtain ⟨S⟩ := C13Order49JointShoreRoutes.recruit H part c proper hi f g (by rwa [e]) checked.1
  have apart := C13Order46ShoreRoutes.opposite_disjoint part c S.leftSide S.rightSide
  have paid := C13Order49HeptagonJointLedger.account chain S.left S.right apart avoid (by simp)
    S.leftOnly S.rightOnly S.across
  have uFit : S.left.card≤a := Finset.card_le_card S.leftSide
  have vFit : S.right.card≤b := Finset.card_le_card S.rightSide
  have aFit : a≤20 := sizes.1
  have bFit : b≤20 := sizes.2
  let u : Fin 21 := ⟨a-S.left.card,by omega⟩
  let v : Fin 21 := ⟨b-S.right.card,by omega⟩
  have uCount : a-u.val=S.left.card := by change a-(a-S.left.card)=S.left.card;omega
  have vCount : b-v.val=S.right.card := by change b-(b-S.right.card)=S.right.card;omega
  have small := checked.2 u v (Nat.sub_le _ _) (Nat.sub_le _ _) S.debt
  change a*b-lo+26+2*fee 37 (a-u.val) (b-v.val)<392 at small
  rw [uCount,vCount] at small
  have edges := oriented H part proper c
  change H.edgeCount+_=a*b at edges
  rw [e] at edges
  have exact : (G.induced L L.injective).edgeCount=a*b-d := by dsimp [d];omega
  have cut : [5,7].sum+crossCycles [5,7]=26 := by decide
  change G.edgeCount≤(G.induced L L.injective).edgeCount+([5,7].sum+crossCycles [5,7])+
    2*fee m S.left.card S.right.card at paid
  have feeEq := congrArg (fun k=>fee k S.left.card S.right.card) mSize
  rw [exact,cut,feeEq] at paid
  change lo≤d at lower
  omega

private theorem better {m : Nat} (G : Graph 49) (L : Fin m ↪ Fin 49)
    (chain : Chain G m L [5,7]) (short : MissingShorterOdd G 5)
    (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (lo hi f g : Nat) (checked : Better (side part c).card (side part (!c)).card lo hi f g)
    (lower : lo≤(side part c).card*(side part (!c)).card-(G.induced L L.injective).edgeCount)
    (upper : (side part c).card*(side part (!c)).card-(G.induced L L.injective).edgeCount≤hi) : False := by
  let H := relation (G.induced L L.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-(G.induced L L.injective).edgeCount
  have aBill := oriented H part proper c
  have bBill := oriented H part proper (!c)
  have hE : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  rw [hE] at aBill
  rw [hE,Bool.not_not,Nat.mul_comm] at bBill
  change _+(∑ x∈side part c,(defects H part c x).card)=a*b at aBill
  change _+(∑ x∈side part (!c),(defects H part (!c) x).card)=a*b at bBill
  change d≤hi at upper
  have debtA : (∑ x∈side part c,(defects H part c x).card)≤hi := by dsimp [d] at upper;omega
  have debtB : (∑ x∈side part (!c),(defects H part (!c) x).card)≤hi := by dsimp [d] at upper;omega
  obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order49ImprovedShore.select H part c hi f debtA
  obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order49ImprovedShore.select H part (!c) hi g debtB
  have gainU : saving a b hi f≤U.card-1 := uGain
  have gainV : saving b a hi g≤V.card-1 := by simpa only [Bool.not_not] using vGain
  have whole := C13Order49ImprovedAttachments.same_shores (p:=1) G L [7] chain
    (by simp) short avoid U V (C13Order46ShoreRoutes.opposite_disjoint part c uSub vSub) uRoutes vRoutes
  have capped : reducedCut m U.card V.card≤2*m-saving a b hi f-saving b a hi g :=
    (Nat.sub_le_sub_right (Nat.sub_le_sub_left gainU (2*m)) (V.card-1)).trans
      (Nat.sub_le_sub_left gainV _)
  have mass := C13TerminalCharges.Chain.size chain
  have mSize : m=37 := by change 49=m+12 at mass;omega
  have exact : (G.induced L L.injective).edgeCount=a*b-d := by dsimp [d];omega
  have packing : C13Order49MixedLedger.packing 1 [7]=26 := by decide
  rw [show 2*m=74 by omega] at capped
  rw [packing,exact] at whole
  change G.edgeCount≤a*b-d+26+2*reducedCut m U.card V.card at whole
  change a*b-lo+26+2*(74-saving a b hi f-saving b a hi g)<392 at checked
  change lo≤d at lower
  omega

private theorem stable_interval {m : Nat} (G : Graph 49) (L : Fin m ↪ Fin 49)
    (chain : Chain G m L [5,7]) (short : MissingShorterOdd G 5)
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (sizes : ((side part c).card=17 ∧ (side part (!c)).card=20) ∨
      ((side part c).card=18 ∧ (side part (!c)).card=19))
    (small : (side part c).card*(side part (!c)).card-(G.induced L L.injective).edgeCount≤18) : False := by
  let H := relation (G.induced L L.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  have hE : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  have ready : C13Order49JointShoreRoutes.Ready a b 18 2 2 := by
    change (a=17 ∧ b=20) ∨ (a=18 ∧ b=19) at sizes
    rcases sizes with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> decide
  obtain ⟨S⟩ := C13Order49JointShoreRoutes.recruit H part c proper 18 2 2 (by rwa [hE]) ready
  have stableV (x : Fin m) (hx : x∈S.right) (y : Fin m) (hy : y∈S.right) :
      ¬H.Adj x y := independent H part proper (!c) _ (S.rightSide hx) _ (S.rightSide hy)
  have cap := C13Order49HeptagonJointLedger.stable_bound chain S.right stable short avoid S.rightOnly stableV
  have loss := (max_le_iff.mp (max_le_iff.mp S.debt).1).2
  change (b-S.right.card)*(a-C13Order49JointShoreRoutes.rightThreshold 18 2 2+1)≤18 at loss
  change (a=17 ∧ b=20) ∨ (a=18 ∧ b=19) at sizes
  have need : 10≤a-C13Order49JointShoreRoutes.rightThreshold 18 2 2+1 := by
    rcases sizes with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> decide
  have bad : 2≤b-S.right.card := by omega
  exact (by decide : ¬(20≤18)) ((Nat.mul_le_mul bad need).trans loss)

theorem excludes {m : Nat} (G : Graph 49) (L : Fin m ↪ Fin 49)
    (chain : Chain G m L [5,7]) (short : MissingShorterOdd G 5)
    (stable : StableCap (relation G) 20) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (limits : let a := (side part c).card
      let b := (side part (!c)).card
      let d := a*b-(G.induced L L.injective).edgeCount
      a=17 ∧ d≤102 ∨ a=18 ∧ d≤106) : False := by
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-(G.induced L L.injective).edgeCount
  have count := C13TerminalCharges.Chain.size chain
  have size : m=37 := by change 49=m+12 at count;omega
  have sides : a+b=37 := (size_sum part c).trans size
  have cases : a=17 ∧ b=20 ∧ d≤102 ∨ a=18 ∧ b=19 ∧ d≤106 := by
    change a=17 ∧ d≤102 ∨ a=18 ∧ d≤106 at limits
    omega
  have fitA : a≤20 := by omega
  have fitB : b≤20 := by omega
  by_cases low : d≤18
  · exact stable_interval G L chain short stable avoid part c proper (by omega) low
  obtain ⟨I,lower,upper,valid⟩ : ∃ I : Interval,I.lo≤d ∧ d≤I.hi ∧ Valid a b I := by
    rcases cases with ⟨e,f,cap⟩|⟨e,f,cap⟩
    · rw [e,f]
      exact C13Order49OneHeptagonNumbers.rows17 d (by omega) cap
    rw [e,f]
    exact C13Order49OneHeptagonNumbers.rows18 d (by omega) cap
  cases I with
  | mk method lo hi f g =>
    cases method
    · exact joint G L chain dense avoid part c proper lo hi f g ⟨fitA,fitB⟩ valid lower upper
    · exact joint G L chain dense avoid part (!c) proper lo hi f g ⟨fitB,by simpa only [Bool.not_not] using fitA⟩
        (by simpa only [Bool.not_not] using (show Joint b a lo hi f g from valid))
        (by simpa only [Bool.not_not,Nat.mul_comm] using lower)
        (by simpa only [Bool.not_not,Nat.mul_comm] using upper)
    · exact better G L chain short dense avoid part c proper lo hi f g valid lower upper

#print axioms excludes
end Erdos556External.C13Order49OneHeptagon
