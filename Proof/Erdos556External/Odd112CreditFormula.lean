module
import all Erdos556External.SeparatorCreditActual
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.DiscreteConvexCreditCut

/-! Christian Hissibini, private. Evaluate the exact separator credit
on the two lowest hereditary pieces. It is nonincreasing in the size
of the glued side, so the two smallest sides pay the two largest
credits in an ordered three-part partition. -/
namespace Erdos556External.Odd112CreditFormula

open AdaptiveCutCaps SeparatorCreditActual SeparatorCreditArithmetic
set_option autoImplicit false

def formula (m t r : Nat) : Nat :=
  if r≤2*m then Nat.choose t 2
  else if r=2*m+1 then Nat.choose t 2-(2*m-1)
  else 0

theorem «matches» {m C t r : Nat} (positive : 1≤m) :
    sizeCredit m r t (cap m C r)=formula m t r := by
  by_cases low : r≤2*m
  · rw [sizeCredit,if_pos (by omega : r≤2*m+1),cap_small low,formula,if_pos low]
    simp only [credit,Nat.sub_self,Nat.sub_zero]
  by_cases edge : r=2*m+1
  · subst r
    have choice : Nat.choose (2*m+1) 2=Nat.choose (2*m) 2+2*m := by
      calc
        _ = 2*m+Nat.choose (2*m) 2 := by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (2*m) 1
        _ = _ := Nat.add_comm _ _
    rw [sizeCredit,if_pos (Nat.le_refl _),cap_middle (by omega : 2*m≤2*m+1) (by omega),
      formula,if_neg low,if_pos (rfl : 2*m+1=2*m+1),show 2*m+1-2*m+1=2 by omega,show Nat.choose 2 2=1 by decide]
    unfold credit
    rw [choice]
    omega
  rw [sizeCredit,if_neg (by omega : ¬r≤2*m+1),formula,if_neg low,if_neg edge]

theorem decreases {m t a b : Nat} (ordered : a≤b) :
    formula m t b≤formula m t a := by
  unfold formula
  by_cases low : a≤2*m
  · rw [if_pos low]
    split
    · exact Nat.le_refl _
    split <;> omega
  have high : ¬b≤2*m := by omega
  rw [if_neg low,if_neg high]
  split <;> split <;> omega

theorem two_smallest {m t a b c : Nat} (ab : a≤b) (bc : b≤c) :
    DiscreteConvexCreditCut.bestTwo (formula m t a) (formula m t b) (formula m t c)=
      formula m t a+formula m t b := by
  have one := decreases (m := m) (t := t) ab
  have two := decreases (m := m) (t := t) bc
  unfold DiscreteConvexCreditCut.bestTwo
  omega

#print axioms «matches»
#print axioms two_smallest

end Erdos556External.Odd112CreditFormula
