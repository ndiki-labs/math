module
import all C13Order47PureSupport
import all C13Order47OneHeptagon

/-! Christian Hissibini, private. Reuse the terminal path constructors
with asymmetric loss budgets in the actual bipartite graph. -/
namespace Erdos556External.C13Order47OppositeCharge

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects)
open C13TerminalMarking (retained weak retained_card bills)
open C13Order46ShoreRoutes (marked_loss bounded_losses opposite_disjoint)
open C13OddRimOppositeContacts (Opposite)
open C13OppositeTerminalBudget (rate)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
set_option autoImplicit false

def debt (l r p q : Nat) : Nat :=
  max (max (p*(l+1)) (q*(r+1))) (p*(l+1)+q*(r+1)-p*q)

abbrev ready (a b l r u v : Nat) : Prop :=
  5≤u ∧ 5≤v ∧ 2*l+4≤b ∧ 2*r+4≤a ∧
    ((6≤u ∧ r+2≤u ∧ 2*l+6≤b) ∨ (6≤v ∧ l+2≤v ∧ 2*r+6≤a))

theorem charge {n m : Nat} (G : Graph n) (L : Fin m ↪ Fin n)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (l r : Nat)
    (fitsA : l≤(side part (!c)).card) (fitsB : r≤(side part c).card) :
    ∃ p q : Nat,
      let a := (side part c).card
      let b := (side part (!c)).card
      p≤a ∧ q≤b ∧ debt l r p q≤a*b-(G.induced L L.injective).edgeCount ∧
      (ready a b l r (a-p) (b-q) → ∀ P : Rim G 5,
        Disjoint (Set.range P.vertices) (Set.range L) → MissingShorterOdd G 5 →
        ¬G.ContainsCycle 13 → directed G (image P.vertices) (image L)≤rate m (a-p) (b-q)) := by
  let H := relation (G.induced L L.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let U := retained H part c (b-l)
  let V := retained H part (!c) (a-r)
  let p := (weak H part c (b-l)).card
  let q := (weak H part (!c) (a-r)).card
  have pFit : p≤a := Finset.card_le_card (Finset.filter_subset _ _)
  have qFit : q≤b := Finset.card_le_card (Finset.filter_subset _ _)
  have uSub : U⊆side part c := Finset.filter_subset _ _
  have vSub : V⊆side part (!c) := Finset.filter_subset _ _
  have uCount : U.card=a-p := retained_card H part c (b-l)
  have vCount : V.card=b-q := by simpa only [Bool.not_not] using retained_card H part (!c) (a-r)
  have uLoss : ∀ x∈U,(defects H part c x).card≤l := by
    intro x hx
    exact marked_loss H part c hx
  have vLoss : ∀ y∈V,(defects H part (!c) y).card≤r := by
    intro y hy
    exact marked_loss H part (!c) (by simpa only [Bool.not_not] using hy)
  have paid := bills H part proper c (b-l) (a-r) (Nat.sub_le _ _) (by change a-r≤a;exact Nat.sub_le _ _)
  change max (max (p*(b-(b-l)+1)) (q*(a-(a-r)+1)))
    (p*(b-(b-l)+1)+q*(a-(a-r)+1)-p*q)≤a*b-H.edgeCount at paid
  change l≤b at fitsA
  change r≤a at fitsB
  rw [show b-(b-l)+1=l+1 by omega,show a-(a-r)+1=r+1 by omega] at paid
  have hEdge : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  rw [hEdge] at paid
  refine ⟨p,q,pFit,qFit,paid,?_⟩
  rw [←uCount,←vCount]
  rintro ⟨uFive,vFive,roomU,roomV,direction⟩ P clean short avoid
  have uPaths := bounded_losses H part c uSub uFive l roomU uLoss
  have vPaths := bounded_losses H part (!c) vSub vFive r (by rw [Bool.not_not];exact roomV) vLoss
  have opposite : Opposite H U V := by
    intro x hx y hy len lo hi parity
    rcases direction with ⟨size,ending,common⟩|⟨size,ending,common⟩
    · exact C13OppositeThresholdRoutes.paths H part c U uSub l r size ending common uLoss
        hx (vSub hy) (vLoss y hy) len lo hi parity
    obtain ⟨path⟩ := C13OppositeThresholdRoutes.paths H part (!c) V vSub r l size ending
      (by rwa [Bool.not_not]) vLoss hy (by simpa only [Bool.not_not] using uSub hx)
      (by simpa only [Bool.not_not] using uLoss x hx) len lo hi parity
    exact ⟨path.reverse⟩
  exact C13OppositeTerminalBudget.pentagon G P L short avoid clean U V
    (opposite_disjoint part c uSub vSub) uPaths vPaths opposite

#print axioms charge
end Erdos556External.C13Order47OppositeCharge

