module
import all C13LateDisjointCuts

/-! Christian Hissibini, private. Check the ledgers for five and six
pentagons with the matching cut budget. -/
namespace Erdos556External.C13Order49FiveSixNumbers
open C13Order49ThreePentagonNumbers (path)
open C13Order49FourPentagonNumbers (shoreLoss)
open C13LateWindowSchedule (credit)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def cutCap (t : Nat) (matched : Bool) : Nat :=
  if matched then C13PentagonTrianglePacking.general t else (t+18)*(t-1)

def loss (t a b e : Nat) (matched : Bool) : Nat :=
  max (t*shoreLoss a b e) (credit t (if matched then t-4 else t) (path a b e))

private def score (t a b e : Nat) (matched : Bool) : Nat :=
  2*e+10*t+cutCap t matched+2*(2*(49-5*t)*t-loss t a b e matched)

private def row (t : Nat) : Bool :=
  let m := 49-5*t
  (List.range (m/2+1)).all fun a=>
    let b := m-a
    if b≤20 then
      (List.range (a*b+1)).all fun e=>decide (score t a b e false<784 ∧ score t a b e true<784)
    else true

private theorem five : row 5=true := by decide +kernel
private theorem six : row 6=true := by decide +kernel

theorem strict (t a b e : Nat) (within : t=5 ∨ t=6)
    (sum : a+b=49-5*t) (sorted : a≤b) (big : b≤20) (fit : e≤a*b) (matched : Bool) :
    2*e+10*t+cutCap t matched+2*(2*(a+b)*t-loss t a b e matched)<784 := by
  have rows : row t=true := within.elim (fun h=>h.symm ▸ five) (fun h=>h.symm ▸ six)
  unfold row at rows
  rw [←sum] at rows
  have rowA := List.all_eq_true.mp rows a (List.mem_range.mpr (by omega))
  rw [show a+b-a=b by omega,ite_eq_left big] at rowA
  have both : score t a b e false<784 ∧ score t a b e true<784 :=
    of_decide_eq_true (List.all_eq_true.mp rowA e (List.mem_range.mpr (by omega)))
  unfold score at both
  rw [←sum] at both
  cases matched
  · exact both.1
  exact both.2

#print axioms strict
end Erdos556External.C13Order49FiveSixNumbers
