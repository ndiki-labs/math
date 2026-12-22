module
import all Erdos556.FiniteReserves

/-! Private #556, Christian Hissibini.
Fast binomial computation is proved equal to the structural subset count.
Finite numerical certificates can therefore be checked without expanding
the exponentially large reserve family. No native_decide axiom is used.
-/
namespace Erdos556.BinomialCertificates

open FiniteReserves

theorem chooseCount_one (n : Nat) : chooseCount n 1=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chooseCount, ih]

theorem chooseCount_successor_mul (n r : Nat) :
    (r+1)*chooseCount (n+1) (r+1) = (n+1)*chooseCount n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [chooseCount]
  | succ n ih =>
    cases r with
    | zero => simp [chooseCount_one, chooseCount]
    | succ r =>
      change (r+2)*(chooseCount (n+1) (r+2)+chooseCount (n+1) (r+1)) =
        (n+2)*chooseCount (n+1) (r+1)
      rw [Nat.mul_add, ih (r+1)]
      have step : (r+2)*chooseCount (n+1) (r+1) =
          (n+1)*chooseCount n r + chooseCount (n+1) (r+1) := by
        rw [show r+2=(r+1)+1 by omega, Nat.add_mul, Nat.one_mul, ih r]
      rw [step]
      change (n+1)*chooseCount n (r+1) +
        ((n+1)*chooseCount n r+(chooseCount n (r+1)+chooseCount n r)) =
        (n+2)*(chooseCount n (r+1)+chooseCount n r)
      simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega

def chooseFast : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, r+1 => (n+1)*chooseFast n r/(r+1)

theorem chooseFast_correct (n r : Nat) : chooseFast n r=chooseCount n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [chooseFast, ih, ← chooseCount_successor_mul n r]
      exact Nat.mul_div_cancel_left _ (by omega)

def badFast (order reserve marked cutoff : Nat) : Nat :=
  ((List.range cutoff).map (fun j => if j ≤ reserve then
    chooseFast marked j * chooseFast (order-marked) (reserve-j) else 0)).sum

theorem badFast_correct (order reserve marked cutoff : Nat) :
    badFast order reserve marked cutoff=badCount order reserve marked cutoff := by
  simp only [badFast, badCount, chooseFast_correct]

theorem reserve_exists_of_fast (vertices : List V) (distinct : vertices.Nodup) (r : Nat)
    (events : List (ReserveEvent V))
    (strict : (events.map (fun event => badFast vertices.length r
      (vertices.filter event.marked).length event.cutoff)).sum < chooseFast vertices.length r) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=r ∧
      ∀ event ∈ events, event.cutoff ≤ (reserve.filter event.marked).length := by
  apply reserve_exists vertices distinct r events
  simpa only [badFast_correct, chooseFast_correct] using strict

end Erdos556.BinomialCertificates
