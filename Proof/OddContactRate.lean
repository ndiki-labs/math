module
import all C13TriangleBook

namespace Erdos556External.OddContactBound
open RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

def cutoff (c : Nat) := c/4+1
def extra (c : Nat) := if c%4=3 then c/4+2 else 0
def rate (c d : Nat) := c/4*(d-c/4)+extra c
def cost (c d m : Nat) := rate c d*m/(d-c/4)

theorem three {t c : Nat} (paid : t*cutoff c≤c) : t≤3 := by
  by_contra bad
  have large := Nat.mul_le_mul_right (cutoff c) (by omega : 4≤t)
  unfold cutoff at *
  omega

theorem payment {c d t w y a s : Nat} (lo : 5≤c) (odd : c%2=1)
    (stock : 2*(c/4)+7≤d)
    (positive : 1≤t) (minimum : cutoff c≤w) (_maximum : w≤c/2)
    (mass : w+(t-1)*cutoff c≤s) (cap : s≤w+(t-1)*(c/2))
    (volume : d≤w+(t-1)+y) (pair : w+a≤c/2) (low : a<cutoff c)
    (path : s+a≤c) : (d-c/4)*(s+y*a)≤rate c d*(t+y) := by
  let k := c/4
  have small : t≤3 := by
    apply three (c:=c)
    have ht : t=t-1+1 := by omega
    calc
      _ = (t-1)*cutoff c+cutoff c := by rw [←Nat.succ_mul,show (t-1).succ=t from ht.symm]
      _ ≤ _ := by omega
  unfold cutoff at minimum low
  let g := k-a
  have le : a≤k := by unfold k;omega
  have account : a+g=k := by unfold g;omega
  have h : c/2≤2*k+1 := by unfold k;omega
  have quarter : 4*k+1≤c ∧ c≤4*k+3 := by unfold k;omega
  have toll : s≤k*t+(k+2)+g := by
    have alternatives : t=1 ∨ t=2 ∨ t=3 := by omega
    rcases alternatives with rfl|rfl|rfl <;> norm_num at cap ⊢ <;> omega
  have pay : s+y*a≤k*(t+y)+(k+2)+g := by
    rw [Nat.mul_add]
    have := Nat.mul_le_mul_left y le
    rw [Nat.mul_comm y k] at this
    omega
  change (d-k)*(s+y*a)≤(k*(d-k)+extra c)*(t+y)
  rw [Nat.add_mul]
  by_cases same : a=k
  · have shape : c%4=3 := by unfold k at *;omega
    have enough : d-k≤t+y := by omega
    have smallFee : s+y*a≤k*(t+y)+(k+2) := by unfold g at pay;omega
    calc
      _ ≤ (d-k)*(k*(t+y)+(k+2)) := Nat.mul_le_mul_left _ smallFee
      _ = k*(d-k)*(t+y)+(k+2)*(d-k) := by ring
      _ ≤ _ := by
        rw [show extra c=k+2 by simp [extra,shape,k]]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ enough) _
  have paid : k+2+g≤y*g := by
    have gy : 1≤g := by omega
    have level : k-g+4≤y := by unfold k at *;omega
    have first : (k-g+4)*g≤y*g := Nat.mul_le_mul_right _ level
    have aa : g=1+(g-1) := by omega
    have bb : k=g+(k-g) := by omega
    have identity : (k-g+4)*g=k+2+g+(g-1)*(k-g+2) := by
      let j:=k-g
      have hk : k=g+j := bb
      change (j+4)*g=k+2+g+(g-1)*(j+2)
      rw [hk]
      conv_lhs => rw [aa]
      calc
        _ = (1+(g-1)+j)+2+(1+(g-1))+(g-1)*(j+2) := by ring
        _ = _ := by rw [show 1+(g-1)=g from aa.symm]
    omega
  have exactCost : s+y*a≤k*(t+y) := by
    have split : y*a+y*g=k*y := by rw [←Nat.mul_add,account,Nat.mul_comm]
    rw [Nat.mul_add]
    omega
  calc
    _ ≤ (d-k)*(k*(t+y)) := Nat.mul_le_mul_left _ exactCost
    _ = k*(d-k)*(t+y) := by ring
    _ ≤ _ := Nat.le_add_right _ _

#print axioms payment
end Erdos556External.OddContactBound
