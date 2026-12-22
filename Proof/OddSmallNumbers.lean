module
import all Erdos556External.OddSaturatedBudget188
namespace Erdos556External.OddSmallSelection
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def top (m : Nat) := if m=12 then 1603 else if m=13 then 1872 else 11*m^2+8

def second (m : Nat) := (32*m^2+4*m-top m+1)/2

def good (m : Nat) : Prop :=
  (6*m)^2/4+5*m+Nat.choose (2*m+1) 2 ≤
    top m+((2*m+1)-2+(Nat.choose (m-6) 2+Nat.choose (m-6) 2)) ∧
  (6*m-1)^2/4+(5*m+1)+Nat.choose (2*m+2) 2 ≤
    top m+((2*m+2)-2+Nat.choose (m-5) 2) ∧
  (6*m-1)^2/4+(4*m+5)+(Nat.choose (2*m) 2+Nat.choose 3 2) ≤ top m ∧
  ∀ a : Fin 6, 3≤a.val →
    (6*m+1-a.val)^2/4+(5*m+a.val-1)+(Nat.choose (2*m) 2+Nat.choose (a.val+1) 2)≤top m

instance (m : Nat) : Decidable (good m) := by unfold good;infer_instance

theorem checks {m : Nat} (lo : 12≤m) (hi : m≤19) : good m := by
  have all : ∀ j : Fin 20,12≤j.val → good j.val := by decide +kernel
  exact all ⟨m,by omega⟩ lo

theorem rate {m a d e : Nat} (partition : a+d+e=32*m^2+4*m) (best : a≤top m)
    (order : e≤d) : second m≤d := by unfold second;omega

#print axioms checks
#print axioms rate
end Erdos556External.OddSmallSelection
