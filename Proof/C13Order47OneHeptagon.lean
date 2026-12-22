module
import all C13Order46LastCuts

/-! Christian Hissibini, private. Consume the only surviving mixed
terminal shape of the order-47 reduction, using the actual opposite
routes on the degree-filtered shores. -/
namespace Erdos556External.C13Order47OneHeptagon

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13Order46ShoreRoutes (marked_loss bounded_losses opposite_disjoint)
open C13Order46Numbers (debt6)
open C13OddRimOppositeContacts (Opposite)
open C13OppositeTerminalBudget (rate)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem calculation (a b p q d : Nat) (total : a+b=35)
    (left : 15≤a) (right : 18≤b) (fits : d≤23) (paid : debt6 p q≤d) :
    a*b-d+26+2*rate 35 (a-p) (b-q)<389 := by
  have upper := max_le_iff.mp (max_le_iff.mp paid).1
  have checked : ∀ i : Fin 3,∀ j k : Fin 4,∀ h : Fin 24,
      let a := 15+i.val
      let b := 35-a
      debt6 j.val k.val≤h.val → a*b-h.val+26+2*rate 35 (a-j.val) (b-k.val)<389 := by
    decide +kernel
  have close := checked ⟨a-15,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ ⟨d,by omega⟩
  simpa only [Nat.add_sub_of_le left,show 35-a=b by omega] using close paid

theorem excludes {m : Nat} (G : Graph 47) (label : Fin m ↪ Fin 47)
    (chain : C13TerminalChain.Chain G m label [5,7]) (shorter : MissingShorterOdd G 5)
    (dense : 389≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced label label.injective)).Adj x y →
      part x≠part y)
    (total : (side part c).card+(side part (!c)).card=35)
    (left : 15≤(side part c).card) (right : 18≤(side part (!c)).card)
    (budget : (side part c).card*(side part (!c)).card-(relation (G.induced label label.injective)).edgeCount≤23) :
    False := by
  classical
  let H := relation (G.induced label label.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-H.edgeCount
  change a+b=35 at total
  change 15≤a at left
  change 18≤b at right
  change d≤23 at budget
  have actualM : m=35 := (size_sum part c).symm.trans total
  let U := retained H part c (b-5)
  let V := retained H part (!c) (a-5)
  let p := (weak H part c (b-5)).card
  let q := (weak H part (!c) (a-5)).card
  have uSub : U⊆side part c := Finset.filter_subset _ _
  have vSub : V⊆side part (!c) := Finset.filter_subset _ _
  have uCount : U.card=a-p := retained_card H part c (b-5)
  have vCount : V.card=b-q := by simpa only [Bool.not_not] using retained_card H part (!c) (a-5)
  have paid := bills H part proper c (b-5) (a-5) (Nat.sub_le _ _) (by change a-5≤a;exact Nat.sub_le _ _)
  change max (max (p*(b-(b-5)+1)) (q*(a-(a-5)+1)))
    (p*(b-(b-5)+1)+q*(a-(a-5)+1)-p*q)≤d at paid
  rw [show b-(b-5)+1=6 by omega,show a-(a-5)+1=6 by omega,
    Nat.mul_comm p 6,Nat.mul_comm q 6] at paid
  change debt6 p q≤d at paid
  have countBound := max_le_iff.mp (max_le_iff.mp (paid.trans budget)).1
  have uRoom : 7≤U.card := by omega
  have vRoom : 5≤V.card := by omega
  have uLoss : ∀ x∈U,(defects H part c x).card≤5 := fun x hx=>marked_loss H part c hx
  have vLoss : ∀ y∈V,(defects H part (!c) y).card≤5 := fun y hy=>
    marked_loss H part (!c) (by simpa only [Bool.not_not] using hy)
  have uPaths := bounded_losses H part c uSub (by omega) 5 (by change 14≤b;omega) uLoss
  have vPaths := bounded_losses H part (!c) vSub vRoom 5
    (by rw [Bool.not_not];change 14≤a;omega) vLoss
  have opposite : Opposite H U V := by
    intro x hx y hy
    exact C13OppositeThresholdRoutes.paths H part c U uSub 5 5 (by omega) uRoom
      (by change 16≤b;omega) uLoss hx (vSub hy) (vLoss y hy)
  have actual : C13TerminalChain.Chain G m label (List.replicate 1 5 ++ [7]) := chain
  have ledger := C13OppositeTerminalBudget.mixed G label [7] actual shorter avoid
    (by simp) U V (opposite_disjoint part c uSub vSub) uPaths vPaths opposite
  have edges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have endCap := oriented H part proper c
  change H.edgeCount+_=a*b at endCap
  have size : H.edgeCount=a*b-d := by dsimp [d];omega
  have packing : C13HeavyMixedBudget.packing 1 [7]=26 := by decide +kernel
  rw [edges,size,packing,uCount,vCount,actualM] at ledger
  change G.edgeCount≤a*b-d+26+2*rate 35 (a-p) (b-q) at ledger
  have lt := calculation a b p q d total left right budget paid
  omega

#print axioms excludes
end Erdos556External.C13Order47OneHeptagon
