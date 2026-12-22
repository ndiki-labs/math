module
import all OddContactStrong

namespace Erdos556External.OddContactTight
open OddContactBound (cutoff three)
set_option autoImplicit false
set_option maxHeartbeats 2400000

def extra (c : Nat) := if c%4=3 then 3 else 0
def rate (c d : Nat) := c/4*(d-c/4)+extra c
def cost (c d m : Nat) := (2*rate c d*m-(d-c/4)*(d-c/4-4))/(2*(d-c/4))

theorem product {a b : Nat} (ha : 1≤a) (hb : 1≤b) : a+b≤a*b+1 := by
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le hb
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem payment {c d t w y a s : Nat} (odd : c%2=1) (stock : 2*(c/4)+7≤d) (more : c/4+12≤d)
    (positive : 1≤t) (minimum : cutoff c≤w) (mass : w+(t-1)*cutoff c≤s)
    (cap : s≤w+(t-1)*(c/2)) (ordered : t=2 → s≤2*w)
    (volume : d≤w+(t-1)+y) (pair : w+a≤c/2) (low : a<cutoff c)
    (path : s+a≤c) : (d-c/4)*(2*s+y*(c/4+a))≤2*rate c d*(t+y) := by
  let k:=c/4
  have small : t≤3 := by
    apply three (c:=c)
    calc
      _ = (t-1)*cutoff c+cutoff c := by rw [←Nat.succ_mul,show (t-1).succ=t by omega]
      _ ≤ _ := by omega
  unfold cutoff at minimum low
  let g:=k-a
  have account : a+g=k := by unfold g k;omega
  have upper : w≤k+1+g := by unfold k at *;omega
  have top : c≤4*k+3 := by unfold k;omega
  have charge : s≤k*t+3+2*g := by
    rcases (by omega : t=1 ∨ t=2 ∨ t=3) with rfl|rfl|rfl
    · norm_num at cap ⊢;omega
    · have := ordered rfl
      omega
    omega
  change (d-k)*(2*s+y*(k+a))≤2*(k*(d-k)+extra c)*(t+y)
  rw [Nat.mul_add 2, Nat.add_mul _ _ (t+y)]
  by_cases same : a=k
  · have shape : c%4=3 := by unfold k at *;omega
    have enough : d-k≤t+y := by omega
    have fee : s≤k*t+3 := by unfold g at charge;omega
    have bound : 2*s+y*(k+a)≤2*k*(t+y)+6 := by
      rw [same]
      calc
        _ ≤ 2*(k*t+3)+y*(k+k) := Nat.add_le_add_right (Nat.mul_le_mul_left 2 fee) _
        _ = _ := by ring
    calc
      _ ≤ (d-k)*(2*k*(t+y)+6) := Nat.mul_le_mul_left _ bound
      _ = 2*(k*(d-k))*(t+y)+2*3*(d-k) := by ring
      _ ≤ _ := by
        rw [show extra c=3 by simp [extra,shape]]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ enough) _
  have pos : 1≤g := by omega
  have due : 2*s≤2*(k*t)+y*g := by
    by_cases short : t≤2
    · have feet : s≤k*t+2+2*g := by
        rcases (by omega : t=1 ∨ t=2) with rfl|rfl
        · norm_num at cap ⊢;omega
        have := ordered rfl
        omega
      have enough : 5≤y ∧ 10≤y+g := by unfold k at *;omega
      have h:=product (by omega : 1≤y-4) pos
      have eq := Nat.add_mul (y-4) 4 g
      rw [show y-4+4=y by omega] at eq
      omega
    have last : t=3 := by omega
    have feet : s≤k*t+3+g := by rw [last];omega
    have enough : 4≤y ∧ 9≤y+g := by unfold k at *;omega
    have h:=product (by omega : 1≤y-2) pos
    have eq:=Nat.add_mul (y-2) 2 g
    rw [show y-2+2=y by omega] at eq
    omega
  have less : 2*s+y*(k+a)≤2*k*(t+y) := by
    calc
      _ ≤ 2*(k*t)+y*g+y*(k+a) := Nat.add_le_add_right due _
      _ = 2*(k*t)+y*(k+(a+g)) := by ring
      _ = _ := by rw [account];ring
  calc
    _ ≤ (d-k)*(2*k*(t+y)) := Nat.mul_le_mul_left _ less
    _ = 2*(k*(d-k))*(t+y) := by ring
    _ ≤ _ := Nat.le_add_right _ _

#print axioms payment
end Erdos556External.OddContactTight
