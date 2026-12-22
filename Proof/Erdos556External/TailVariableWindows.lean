module
import Std

/-! Private #556, Christian Hissibini. Numerical interfaces only for
the four remaining real windows in r85 IMPAIRS-HALL-FERMETURE-UNIFORME.
No graph recruitment or master theorem is claimed by this module.
These supports are not separate progress units. -/
namespace Erdos556External.TailVariableWindows
set_option autoImplicit false

def g (m : Nat) := (7*m+11)/12
def d (m : Nat) := 2*m+1-2*g m
def free (m : Nat) := 53*m/20-8
def q (m n : Nat) := min ((n+1)/2) (2*(n-2*m)+1)
def b (m : Nat) := q m (free m)-d m
def loss1 (m : Nat) := g m-3-b m
def f0 (m L : Nat) := q m (L-loss1 m)-d m-4
def loss2 (m L : Nat) := g m-5-f0 m L
def u0 (m L : Nat) := q m (L-loss2 m L)-d m-8
def loss3 (m L : Nat) := g m-3-u0 m L
def f1 (m L : Nat) := q m (L-loss3 m L)-d m-4
def u1 (m L : Nat) := q m L-d m-8

theorem first_order_source {m : Nat} (tail : 1499≤m) :
    q m (free m)=2*(free m-2*m)+1 := by
  unfold q free
  omega

/-- Every requested order on an actual domain of size at least
(8m+1)/3 lies in the proved path-cycle domain, and meets its exact
threshold. The upper size is the actual cleaned-side cap. -/
theorem q_domain {m n : Nat} (tail : 1499≤m) (lower : 8*m+1≤3*n) (upper : n≤3*m+1) :
    q m n=(n+1)/2 ∧ 14≤q m n ∧ m+2≤q m n ∧ q m n≤2*m+1 ∧
      max (2*q m n-1) (2*m+q m n/2)≤n := by
  unfold q
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem all_window_profiles {m L : Nat} (tail : 1499≤m)
    (lower : 72*m/25-1≤L) (upper : L≤3*m+1) :
    7*m≤15*b m+270 ∧
    60*loss1 m≤7*m+960 ∧ 329*m≤600*f0 m L+8400 ∧
    200*loss2 m L≤7*m+2000 ∧ 707*m≤1200*u0 m L+18000 ∧
    loss3 m L≤4 ∧ 91*m≤150*f1 m L+1200 ∧ g m-5≤f1 m L ∧
    91*m≤150*u1 m L+1500 ∧
    3*m≤5*min (f1 m L) (u1 m L)+5 ∧
    (8*m+1≤3*(L-loss1 m)) ∧ (8*m+1≤3*(L-loss2 m L)) ∧
    (8*m+1≤3*(L-loss3 m L)) ∧ (8*m+1≤3*L) ∧
    (d m+4<q m (L-loss1 m) ∧ q m (L-loss1 m)≤2*(d m+4)) ∧
    (d m+8<q m (L-loss2 m L) ∧ q m (L-loss2 m L)≤2*(d m+8)) ∧
    (d m+4<q m (L-loss3 m L) ∧ q m (L-loss3 m L)≤2*(d m+4)) ∧
    (d m+8<q m L ∧ q m L≤2*(d m+8)) := by
  have firstEq := first_order_source tail
  have initial : 7*m≤15*b m+270 ∧ 60*loss1 m≤7*m+960 := by
    unfold loss1 b
    rw [firstEq]
    unfold free d g
    omega
  have stock1 : 8*m+1≤3*(L-loss1 m) := by
    have bound := initial.2
    omega
  have dom1 := q_domain tail stock1 (show L-loss1 m≤3*m+1 by omega)
  have f0Bound : 329*m≤600*f0 m L+8400 := by
    unfold f0
    rw [dom1.1]
    unfold loss1 b
    rw [firstEq]
    unfold free d g
    omega
  have loss2Bound : 200*loss2 m L≤7*m+2000 := by
    unfold loss2 g
    omega
  have stock2 : 8*m+1≤3*(L-loss2 m L) := by omega
  have dom2 := q_domain tail stock2 (show L-loss2 m L≤3*m+1 by omega)
  have u0Bound : 707*m≤1200*u0 m L+18000 := by
    unfold u0
    rw [dom2.1]
    unfold loss2 f0
    rw [dom1.1]
    unfold loss1 b
    rw [firstEq]
    unfold free d g
    omega
  have loss3Bound : loss3 m L≤4 := by
    unfold loss3 g
    omega
  have stock3 : 8*m+1≤3*(L-loss3 m L) := by omega
  have stock0 : 8*m+1≤3*L := by omega
  have dom3 := q_domain tail stock3 (show L-loss3 m L≤3*m+1 by omega)
  have dom0 := q_domain tail stock0 upper
  have final : 91*m≤150*f1 m L+1200 ∧ g m-5≤f1 m L ∧ 91*m≤150*u1 m L+1500 := by
    unfold f1 u1
    rw [dom3.1,dom0.1]
    unfold d g
    omega
  have margin : 3*m≤5*min (f1 m L) (u1 m L)+5 := by omega
  have gaps :
      (d m+4<q m (L-loss1 m) ∧ q m (L-loss1 m)≤2*(d m+4)) ∧
      (d m+8<q m (L-loss2 m L) ∧ q m (L-loss2 m L)≤2*(d m+8)) ∧
      (d m+4<q m (L-loss3 m L) ∧ q m (L-loss3 m L)≤2*(d m+4)) ∧
      (d m+8<q m L ∧ q m L≤2*(d m+8)) := by
    rw [dom1.1,dom2.1,dom3.1,dom0.1]
    unfold d g
    omega
  exact ⟨initial.1,initial.2,f0Bound,loss2Bound,u0Bound,loss3Bound,
    final.1,final.2.1,final.2.2,margin,stock1,stock2,stock3,stock0,gaps⟩

#print axioms Erdos556External.TailVariableWindows.all_window_profiles
end Erdos556External.TailVariableWindows
