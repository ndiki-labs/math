module
import all C13Order46Numbers
import all C13Order46ShoreRoutes

/-! Christian Hissibini, private. Close both exceptional terminal profiles
at order 46 using actual paths on the two retained shores. -/
namespace Erdos556External.C13Order46LastCuts

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList size_sum oriented defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13Order46ShoreRoutes (marked_loss bounded_losses opposite_disjoint)
open C13Order46Numbers (debt6 two_final mixed_final)
open C13OddRimOppositeContacts (Opposite)
open C13OppositeTerminalBudget (rate)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

theorem two {m : Nat} (G : Graph 46) (label : Fin m ↪ Fin 46)
    (chain : C13TerminalChain.Chain G m label [5,5]) (shorter : MissingShorterOdd G 5)
    (dense : 386≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced label label.injective)).Adj x y →
      part x≠part y)
    (size : (side part c).card+(side part (!c)).card=36)
    (left : 16≤(side part c).card) (right : (side part c).card≤18)
    (budget : (side part c).card*(side part (!c)).card-(relation (G.induced label label.injective)).edgeCount≤67) :
    False := by
  classical
  let H := relation (G.induced label label.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-H.edgeCount
  have actualM : m=36 := (size_sum part c).symm.trans size
  have bLow : 18≤b := by change a+b=36 at size;change a≤18 at right;omega
  change 16≤a at left
  change a≤18 at right
  change d≤67 at budget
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
  have counts := max_le_iff.mp (max_le_iff.mp (paid.trans budget)).1
  have uRoom : 5≤U.card := by omega
  have vRoom : 7≤V.card := by omega
  have uLoss : ∀ x∈U,(defects H part c x).card≤5 := fun x hx=>marked_loss H part c hx
  have vLoss : ∀ y∈V,(defects H part (!c) y).card≤5 := fun y hy=>
    marked_loss H part (!c) (by simpa only [Bool.not_not] using hy)
  have uPaths := bounded_losses H part c uSub uRoom 5 (by change 14≤b;omega) uLoss
  have vPaths := bounded_losses H part (!c) vSub (by omega) 5
    (by rw [Bool.not_not];change 14≤a;omega) vLoss
  have opposite : Opposite H U V := by
    intro x hx y hy l lo hi parity
    obtain ⟨P⟩ := C13OppositeThresholdRoutes.paths H part (!c) V vSub 5 5
      (by omega) vRoom (by rw [Bool.not_not];change 16≤a;exact left)
      vLoss hy (by simpa only [Bool.not_not] using uSub hx)
      (by simpa only [Bool.not_not] using uLoss x hx) l lo hi parity
    exact ⟨P.reverse⟩
  have total := C13HeavyPentagonBudget.accounts G label (t:=2) chain shorter avoid
    (rate m U.card V.card) (fun r clean=>C13OppositeTerminalBudget.pentagon G r label shorter avoid clean
      U V (opposite_disjoint part c uSub vSub) uPaths vPaths opposite)
  have edges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have h := oriented H part proper c
  change H.edgeCount+_=a*b at h
  have endCap : H.edgeCount≤a*b-debt6 p q := by dsimp [d] at paid;omega
  have packing : C13HeavyPentagonBudget.heavyPack 2=20 := by decide +kernel
  have actualRate := congrArg (fun n=>rate n (a-p) (b-q)) actualM
  rw [edges,packing,uCount,vCount,actualRate] at total
  have lt := two_final a b p q size left right (paid.trans budget)
  omega

theorem mixed {m : Nat} (G : Graph 46) (label : Fin m ↪ Fin 46)
    (chain : C13TerminalChain.Chain G m label [5,7]) (shorter : MissingShorterOdd G 5)
    (dense : 386≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced label label.injective)).Adj x y →
      part x≠part y)
    (size : (side part c).card+(side part (!c)).card=34)
    (order : (side part c).card≤(side part (!c)).card)
    (left : 16≤(side part c).card) (right : 17≤(side part (!c)).card)
    (small : (side part (!c)).card≤20)
    (budget : (side part c).card*(side part (!c)).card-(relation (G.induced label label.injective)).edgeCount≤1) :
    False := by
  classical
  let H := relation (G.induced label label.injective)
  let U := side part c
  let V := side part (!c)
  let a := U.card
  let b := V.card
  have actualM : m=34 := (size_sum part c).symm.trans size
  have rowsA := oriented H part proper c
  have rowsB := oriented H part proper (!c)
  rw [Bool.not_not] at rowsB
  change H.edgeCount+(∑ x∈U,(defects H part c x).card)=a*b at rowsA
  change H.edgeCount+(∑ x∈V,(defects H part (!c) x).card)=b*a at rowsB
  rw [Nat.mul_comm b a] at rowsB
  change a*b-H.edgeCount≤1 at budget
  have lossA : ∀ x∈U,(defects H part c x).card≤1 := by
    intro x hx
    have h := Finset.single_le_sum (s:=U) (fun y _=>Nat.zero_le (defects H part c y).card) hx
    omega
  have lossB : ∀ x∈V,(defects H part (!c) x).card≤1 := by
    intro x hx
    have h := Finset.single_le_sum (s:=V) (fun y _=>Nat.zero_le (defects H part (!c) y).card) hx
    omega
  change 16≤a at left
  change 17≤b at right
  have uPaths := bounded_losses H part c (W:=U) (Finset.Subset.refl U)
    (by change 5≤a;omega) 1 (by change 6≤b;omega) lossA
  have vPaths := bounded_losses H part (!c) (W:=V) (Finset.Subset.refl V)
    (by change 5≤b;omega) 1 (by rw [Bool.not_not];change 6≤a;omega) lossB
  have opposite : Opposite H U V := by
    intro x hx y hy l lo hi parity
    exact C13OppositeThresholdRoutes.paths H part c U (Finset.Subset.refl U) 1 1
      (by change 6≤a;omega) (by change 3≤a;omega) (by change 8≤b;omega)
      lossA hx hy (lossB y hy) l lo hi parity
  have total := C13OppositeTerminalBudget.mixed G label (p:=1) [7] chain shorter avoid
    (fun k hk=>by cases List.mem_singleton.mp hk;decide) U V
    (opposite_disjoint part c (Finset.Subset.refl U) (Finset.Subset.refl V)) uPaths vPaths opposite
  have edges : (G.induced label label.injective).edgeCount=H.edgeCount := (edge_count _).symm
  have packing : C13HeavyMixedBudget.packing 1 [7]=26 := by decide +kernel
  have actualRate := congrArg (fun n=>rate n U.card V.card) actualM
  rw [edges,packing,actualRate] at total
  have lt := mixed_final a b size order small
  change G.edgeCount≤H.edgeCount+26+2*rate 34 a b at total
  omega

#print axioms two
#print axioms mixed
end Erdos556External.C13Order46LastCuts
