module
import all C13Order49FourPentagonCuts

/-! Christian Hissibini, private. Check the edge ledger using both
the actual bipartite shore deficits and the disjoint path windows. -/
namespace Erdos556External.C13Order49FourPentagonNumbers
open C13Order49ThreePentagonNumbers (path)
open C13Order48ShoreSaving (saving)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def shoreLoss (a b e : Nat) : Nat := saving a b (a*b-e)+saving b a (a*b-e)

def windowLoss (q : Nat) (matching : Bool) : Nat :=
  max (C13LateWindowSchedule.credit 4 4 q)
    (if matching then 2*C13Order49PairWindowSchedule.credit q else 0)

def attachmentCap (a b e : Nat) (matching : Bool) : Nat :=
  let ordinary := 232-max (4*shoreLoss a b e) (windowLoss (path a b e) matching)
  if 13≤a ∧ a*b-e≤2 then min ordinary (4*b) else ordinary

private def budget (a b e : Nat) (matching : Bool) : Nat :=
  e+20+(if matching then 40 else 25)+attachmentCap a b e matching

private def row (a : Nat) : Bool :=
  let b := 29-a
  (List.range (a*b+1)).all fun e=>decide (budget a b e false<392 ∧ budget a b e true<392)

private theorem certified : ∀ a : Fin 6,row (a.val+9)=true := by decide +kernel

theorem strict (a b e : Nat) (minA : 9≤a) (maxA : a≤14) (size : a+b=29)
    (fit : e≤a*b) (matching : Bool) :
    e+20+(if matching then 40 else 25)+attachmentCap a b e matching <392 := by
  have checked := certified ⟨a-9,by omega⟩
  change row (a-9+9)=true at checked
  rw [show a-9+9=a by omega] at checked
  unfold row at checked
  rw [show 29-a=b by omega] at checked
  have both : budget a b e false<392 ∧ budget a b e true<392 :=
    of_decide_eq_true (List.all_eq_true.mp checked e (List.mem_range.mpr (by omega)))
  cases matching
  · exact both.1
  exact both.2

#print axioms strict
end Erdos556External.C13Order49FourPentagonNumbers
