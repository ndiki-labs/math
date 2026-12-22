module
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import all Erdos556External.PeelingBudgetIdentity

/-! Private #556, Christian Hissibini.
Kopylov1977/Luo2017: convexity of the actual core deletion budget.
No bounded graph or integer enumeration; arbitrary m,n in the stated
range. Named consumer: general odd-threshold Kopylov edge theorem.
-/
namespace Erdos556External.KopylovBudget
set_option autoImplicit false

def value (n r s : Nat) : Nat := Nat.choose r 2+s*(n-r)

private theorem choose_double (r : Nat) : 2*Nat.choose r 2=r*(r-1) := by
  cases r with
  | zero => rfl
  | succ r =>
    simpa only [Nat.choose_one_right,Nat.add_sub_cancel,Nat.mul_comm] using
      (Nat.add_one_mul_choose_eq r 1).symm

private theorem value_double (n r s : Nat) (positive : 1 ≤ r) (room : r ≤ n) :
    2*(value n r s : Int)=(r : Int)*((r : Int)-1)+2*(s : Int)*((n : Int)-(r : Int)) := by
  have doubled := congrArg (fun x : Nat => (x : Int)) (choose_double r)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ r from positive),Nat.cast_one] at doubled
  unfold value
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub room]
  calc
    _ = 2*(Nat.choose r 2 : Int)+2*(s : Int)*((n : Int)-(r : Int)) := by ring
    _ = _ := by rw [doubled]

private def curve (n k s : Int) : Int := 3*s*s+(2*n-4*k+1)*s+k*(k-1)

private theorem curve_endpoints (n k m s : Int) (left : 2 ≤ s) (right : s ≤ m) :
    curve n k s ≤ curve n k 2 ∨ curve n k s ≤ curve n k m := by
  by_cases decreasing : 2*n-4*k+1+3*(s+2) ≤ 0
  · have product : (s-2)*(2*n-4*k+1+3*(s+2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) decreasing
    have identity : curve n k s=curve n k 2+(s-2)*(2*n-4*k+1+3*(s+2)) := by
      unfold curve;ring
    exact Or.inl (by omega)
  · have product : 0 ≤ (m-s)*(2*n-4*k+1+3*(m+s)) :=
      mul_nonneg (by omega) (by omega)
    have identity : curve n k m=curve n k s+(m-s)*(2*n-4*k+1+3*(m+s)) := by
      unfold curve;ring
    exact Or.inr (by omega)

/-- Convexity picks the two actual extremal budgets, not a looser
linear estimate. The empty-core case uses the first endpoint as well. -/
theorem endpoint_budget (m n r : Nat) (two : 2 ≤ m) (large : 2*m+1 ≤ n)
    (lower : m+1 ≤ r) (upper : r ≤ 2*m-1) :
    value n r (2*m+1-r) ≤ max (value n m m) (value n (2*m-1) 2) := by
  let s := 2*m+1-r
  have sBounds : 2 ≤ s ∧ s ≤ m := by omega
  have sCast : (s : Int)=2*(m : Int)+1-(r : Int) := by
    dsimp only [s]
    rw [Nat.cast_sub (by omega : r ≤ 2*m+1)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have rCast : ((2*m-1 : Nat) : Int)=2*(m : Int)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have current := value_double n r s (by omega) (by omega)
  have first := value_double n m m (by omega) (by omega)
  have last := value_double n (2*m-1) 2 (by omega) (by omega)
  have currentCurve : 2*(value n r s : Int)=curve n (2*(m : Int)+1) s := by
    rw [current,sCast]
    unfold curve
    ring
  have firstCurve : 2*(value n m m : Int)=curve n (2*(m : Int)+1) m := by
    rw [first]
    unfold curve
    ring
  have lastCurve : 2*(value n (2*m-1) 2 : Int)=curve n (2*(m : Int)+1) 2 := by
    rw [last,rCast]
    unfold curve
    ring
  rcases curve_endpoints n (2*(m : Int)+1) m s (by omega) (by omega) with left | right
  · have bound : value n r s ≤ value n (2*m-1) 2 := by omega
    exact Nat.le_trans bound (Nat.le_max_right _ _)
  · have bound : value n r s ≤ value n m m := by omega
    exact Nat.le_trans bound (Nat.le_max_left _ _)

#check endpoint_budget
#print axioms endpoint_budget

theorem deletion_budget_endpoint (m n : Nat) (positive : 1 ≤ m) (room : m ≤ n) :
    RamseyC9.deletionBudget m n=value n m m := by
  have deletion := PeelingBudgetIdentity.budget_twice m n room
  have choose := choose_double m
  have previous : m*(m-1)+m=m*m := by
    calc
      _ = m*((m-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel positive]
  have product : m*(n-m)+m*m=m*n := by
    rw [← Nat.mul_add,Nat.sub_add_cancel room]
  have successor : m*(m+1)=m*m+m := by ring
  unfold value
  omega

#check deletion_budget_endpoint
#print axioms deletion_budget_endpoint

end Erdos556External.KopylovBudget
