module
import all OddSmallLedger

namespace Erdos556External.OddSmallThree
open OddSmallLedger
open OddContactBound (cutoff)
open OddContactTight (product)
set_option autoImplicit false
set_option maxHeartbeats 5200000

def factor (c d : Nat) := if 2*(c/4)+7≤d then 2 else if 2*(c/4)+6≤d then 3 else 6
def cost (c d n : Nat) :=
  let q:=factor c d
  let k:=c/4
  let u:=d-k
  (q*(k*u+3)*n-u*(u-4))/(q*u)

private theorem ticket {k d t w s a y q : Nat}
    (base : 4≤k) (stock : 2*k+5≤d)
    (mode : q=2 ∧ 2*k+7≤d ∨ q=3 ∧ 2*k+6≤d ∨ q=6)
    (positive : 1≤t) (short : t≤3)
    (mass : k+1≤w) (cap : s≤w+(t-1)*(2*k+1)) (ordered : t=2 → s≤2*w)
    (volume : d≤w+(t-1)+y) (pair : w+a≤2*k+1) (path : s+a≤4*k+3) :
    ∃ e, q*s≤q*k*t+(q-1)*y*(k-a)+e ∧ (d-k)*e ≤ q*3*(t+y) := by
  let g:=k-a
  have eq : a+g=k := by unfold g;omega
  have bound : w≤k+1+g := by omega
  change ∃ e, q*s≤q*k*t+(q-1)*y*g+e ∧ (d-k)*e ≤ q*3*(t+y)
  by_cases same : g=0
  · have feet : s≤k*t+3 := by
      rcases (by omega : t=1 ∨ t=2 ∨ t=3) with rfl|rfl|rfl
      · norm_num at cap ⊢;omega
      · have:=ordered rfl;omega
      omega
    refine ⟨q*3,?_,?_⟩
    · rw [same,Nat.mul_zero,Nat.add_zero,Nat.mul_assoc q k t,←Nat.mul_add]
      exact Nat.mul_le_mul_left _ feet
    rw [Nat.mul_comm (d-k)]
    exact Nat.mul_le_mul_left _ (by omega)
  have pos : 1≤g := by omega
  by_cases early : t≤2
  · have feet : s≤k*t+2+2*g := by
      rcases (by omega : t=1 ∨ t=2) with rfl|rfl
      · norm_num at cap ⊢;omega
      have:=ordered rfl;omega
    refine ⟨0,?_,by simp⟩
    rw [Nat.mul_assoc q k t,Nat.mul_assoc (q-1) y g]
    rcases mode with ⟨rfl,h⟩|⟨rfl,h⟩|rfl
    · have factor := product (by omega : 1≤y-4) pos
      have H:=Nat.add_mul (y-4) 4 g
      rw [show y-4+4=y by omega] at H
      omega
    · have factor := product (by omega : 1≤y-3) pos
      have H:=Nat.add_mul (y-3) 3 g
      rw [show y-3+3=y by omega] at H
      omega
    have factor := product (by omega : 1≤y-2) pos
    have H:=Nat.add_mul (y-2) 2 g
    rw [show y-2+2=y by omega] at H
    have hi:=Nat.mul_le_mul_right g (by omega : 3≤y)
    omega
  have last : t=3 := by omega
  have feet : s≤k*t+3+g := by rw [last];omega
  simp only [Nat.mul_assoc q k t,Nat.mul_assoc (q-1) y g]
  rcases mode with ⟨rfl,h⟩|⟨rfl,h⟩|rfl
  · have factor := product (by omega : 1≤y-2) pos
    have H:=Nat.add_mul (y-2) 2 g
    rw [show y-2+2=y by omega] at H
    by_cases strict : 9≤y+g
    · exact ⟨0,by omega,by simp⟩
    exact ⟨1,by omega,by omega⟩
  · have factor := product (by omega : 1≤y-2) pos
    have H:=Nat.add_mul (y-2) 2 g
    rw [show y-2+2=y by omega] at H
    exact ⟨0,by omega,by simp⟩
  by_cases low : y=2
  · subst y
    by_cases enough : 5≤g
    · exact ⟨0,by omega,by simp⟩
    exact ⟨2,by omega,by omega⟩
  have first := product (by omega : 1≤y-2) pos
  have H:=Nat.add_mul (y-2) 2 g
  rw [show y-2+2=y by omega] at H
  have other := product (by omega : 1≤y-1) pos
  have J:=Nat.add_mul (y-1) 1 g
  rw [show y-1+1=y by omega] at J
  exact ⟨0,by omega,by simp⟩

theorem payment {c d : Nat} (lo : 19≤c) (form : c%4=3) (stock : 2*(c/4)+5≤d) :
    Applies c d (factor c d*(d-c/4)) (d-c/4) (factor c d*(c/4*(d-c/4)+3)) := by
  let k:=c/4
  let D:=d-k
  let q:=factor c d
  have mode : q=2 ∧ 2*k+7≤d ∨ q=3 ∧ 2*k+6≤d ∨ q=6 := by
    unfold q factor k;split_ifs<;>omega
  have full : 1≤q := by omega
  refine ⟨?_,?_,?_⟩
  · exact (show D≤1*D by simp).trans (Nat.mul_le_mul_right D full)
  · change q*D*k≤q*(k*D+3)
    rw [Nat.mul_assoc,Nat.mul_comm D k]
    exact Nat.mul_le_mul_left _ (by omega)
  intro t w y a s positive minimum mass cap ordered volume pair low path
  have short : t≤3 := by
    apply OddContactBound.three (c:=c)
    calc
      _ = (t-1)*cutoff c+cutoff c := by rw [←Nat.succ_mul,show (t-1).succ=t by omega]
      _ ≤ _ := by omega
  have half : c/2=2*k+1 := by unfold k;omega
  have top : c=4*k+3 := by unfold k;omega
  rw [half] at cap pair
  rw [top] at path
  obtain ⟨e,paid,room⟩ := ticket (by omega : 4≤k) stock mode positive short minimum cap ordered volume pair path
  have eq : a+(k-a)=k := by unfold cutoff at low;unfold k;omega
  change q*D*s+y*(q*D*a+D*(k-a))≤q*(k*D+3)*(t+y)
  have identity : D*(q*k*t+(q-1)*y*(k-a)+e)+y*(q*D*a+D*(k-a))=q*(k*D)*(t+y)+D*e := by
    let g:=k-a
    have separate (A B : Nat) (sum : A+B=k) :
        D*(q*k*t+(q-1)*y*B+e)+y*(q*D*A+D*B)=q*(k*D)*(t+y)+D*e := by
      have split : q=(q-1)+1 := by omega
      calc
        _ = D*(q*k*t+e)+y*D*(q*A+(q-1+1)*B) := by ring
        _ = _ := by rw [←split,←Nat.mul_add,sum];ring
    exact separate a g eq
  calc
    _ = D*(q*s)+y*(q*D*a+D*(k-a)) := by ring
    _ ≤ D*(q*k*t+(q-1)*y*(k-a)+e)+y*(q*D*a+D*(k-a)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ paid) le_rfl
    _ = _ := identity
    _ ≤ q*(k*D)*(t+y)+q*3*(t+y) := Nat.add_le_add le_rfl room
    _ = _ := by ring

#print axioms payment
end Erdos556External.OddSmallThree
