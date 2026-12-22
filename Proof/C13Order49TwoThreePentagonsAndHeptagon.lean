module
import all C13Order49ImprovedAttachments
import all C13ColourOrder49MixedFrontier

/-! The improved one-shore returns exclude the two mixed profiles
with at least two pentagons. -/
namespace Erdos556External.C13Order49TwoThreePentagonsAndHeptagon

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C13TerminalChain C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13Order46ShoreRoutes (opposite_disjoint)
open C13Order49ImprovedShore (saving)
open C13WideSuffixBudget (reducedCut)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cap (p a m d l r : Nat) : Nat :=
  let b := m-a
  a*b-d+C13Order49MixedLedger.packing p [7]+
    (p+1)*(2*m-saving a b d l-saving b a d r)

private def Check (p a m lo hi : Nat) : Prop :=
  ∀ d : Fin 83,lo≤d.val→d.val≤hi→∃ l r : Fin 9,cap p a m d.val l.val r.val<392

private instance (p a m lo hi : Nat) : Decidable (Check p a m lo hi) := by unfold Check;infer_instance

private theorem twoThirteen : Check 2 13 32 48 73 := by decide +kernel
private theorem twoFourteen : Check 2 14 32 50 74 := by decide +kernel
private theorem twoFifteen : Check 2 15 32 54 81 := by decide +kernel
private theorem twoSixteen : Check 2 16 32 60 82 := by decide +kernel
private theorem threeEleven : Check 3 11 27 49 54 := by decide +kernel
private theorem threeThirteen : Check 3 13 27 50 50 := by decide +kernel

private theorem budget (p a m d : Nat) (size : m=42-5*p)
    (shape : (p=2 ∧ (a=13 ∧ 48≤d ∧ d≤73 ∨ a=14 ∧ 50≤d ∧ d≤74 ∨
      a=15 ∧ 54≤d ∧ d≤81 ∨ a=16 ∧ 60≤d ∧ d≤82)) ∨
      (p=3 ∧ (a=11 ∧ 49≤d ∧ d≤54 ∨ a=13 ∧ d=50))) :
    ∃ l r : Fin 9,cap p a m d l.val r.val<392 := by
  subst m
  rcases shape with ⟨rfl,⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩⟩|
    ⟨rfl,⟨rfl,lo,hi⟩|⟨rfl,rfl⟩⟩
  · exact twoThirteen ⟨d,by omega⟩ lo hi
  · exact twoFourteen ⟨d,by omega⟩ lo hi
  · exact twoFifteen ⟨d,by omega⟩ lo hi
  · exact twoSixteen ⟨d,by omega⟩ lo hi
  · exact threeEleven ⟨d,by omega⟩ lo hi
  exact threeThirteen 50 (by decide) (by decide)

theorem excludes {m p : Nat} (G : Graph 49) (L : Fin m ↪ Fin 49)
    (chain : Chain G m L (List.replicate p 5++[7])) (short : MissingShorterOdd G 5)
    (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced L L.injective)).Adj x y→part x≠part y)
    (shape :
      let a := (side part c).card
      let b := (side part (!c)).card
      let d := a*b-(G.induced L L.injective).edgeCount
      (p=2 ∧ (a=13 ∧ 48≤d ∧ d≤73 ∨ a=14 ∧ 50≤d ∧ d≤74 ∨
        a=15 ∧ 54≤d ∧ d≤81 ∨ a=16 ∧ 60≤d ∧ d≤82)) ∨
        (p=3 ∧ (a=11 ∧ 49≤d ∧ d≤54 ∨ a=13 ∧ d=50))) : False := by
  classical
  let H := relation (G.induced L L.injective)
  let a := (side part c).card
  let b := (side part (!c)).card
  let d := a*b-(G.induced L L.injective).edgeCount
  have sum : a+b=m := size_sum part c
  have size : m=42-5*p := by
    have bill := C13TerminalCharges.Chain.size chain
    have len : (List.replicate p 5).sum=5*p := by simp [Nat.mul_comm]
    rw [List.sum_append,len] at bill
    change 49=m+(5*p+7) at bill
    omega
  have aBill := oriented H part proper c
  have bBill := oriented H part proper (!c)
  have hE : H.edgeCount=(G.induced L L.injective).edgeCount := edge_count _
  rw [hE] at aBill
  rw [hE,Bool.not_not,Nat.mul_comm] at bBill
  change _+(∑ x∈side part c,(defects H part c x).card)=a*b at aBill
  change _+(∑ x∈side part (!c),(defects H part (!c) x).card)=a*b at bBill
  have debtA : (∑ x∈side part c,(defects H part c x).card)≤d := by dsimp [d];omega
  have debtB : (∑ x∈side part (!c),(defects H part (!c) x).card)≤d := by dsimp [d];omega
  obtain ⟨l,r,below⟩ := budget p a m d size shape
  obtain ⟨U,uSub,uRoutes,uGain⟩ := C13Order49ImprovedShore.select H part c d l.val debtA
  obtain ⟨V,vSub,vRoutes,vGain⟩ := C13Order49ImprovedShore.select H part (!c) d r.val debtB
  have gainU : saving a b d l.val≤U.card-1 := uGain
  have gainV : saving b a d r.val≤V.card-1 := by simpa only [Bool.not_not] using vGain
  have ledger := C13Order49ImprovedAttachments.same_shores G L [7] chain
    (by simp) short avoid U V (opposite_disjoint part c uSub vSub) uRoutes vRoutes
  have capped : reducedCut m U.card V.card≤2*m-saving a b d l.val-saving b a d r.val :=
    (Nat.sub_le_sub_right (Nat.sub_le_sub_left gainU (2*m)) (V.card-1)).trans
      (Nat.sub_le_sub_left gainV _)
  have exact : (G.induced L L.injective).edgeCount=a*b-d := by dsimp [d];omega
  have total := Nat.mul_le_mul_left (p+1) capped
  rw [exact] at ledger
  change G.edgeCount≤a*b-d+C13Order49MixedLedger.packing p [7]+(p+1)*reducedCut m U.card V.card at ledger
  have bEq : m-a=b := by omega
  unfold cap at below
  rw [bEq] at below
  change a*b-d+C13Order49MixedLedger.packing p [7]+
    (p+1)*(2*m-saving a b d l.val-saving b a d r.val)<392 at below
  omega

#print axioms excludes
end Erdos556External.C13Order49TwoThreePentagonsAndHeptagon
