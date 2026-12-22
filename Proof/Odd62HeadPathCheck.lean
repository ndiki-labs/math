module
import all Odd62HeadCuts
import all Odd67ClosurePaths

/-! The surviving high-surplus profiles support spanning paths on the
smaller side and the required two-length window on the larger side.
The larger side's deletion-connectivity is supplied by the cut geometry. -/
namespace Erdos556External.Odd62HeadPathCheck

open Odd62Ramp Odd62HeadCuts Odd62LateCutArithmetic
open Odd62LateCuts (exactCap)
open Odd62PostHeadCuts (credit)
open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def degreeAfter (m s t : Nat) : Nat := (s+3)/4+surplus m s-t

def missingCap (m s t a z : Nat) : Nat := smallSideBase m t a z-(ceiling m s+1)

def ClosureFits (m s t a z : Nat) : Prop :=
  let d := degreeAfter m s t
  let k := 2*m-a-2
  4≤a ∧ 3≤z ∧ 3≤d ∧ 10≤k ∧ k+3≤d ∧ z+k+10≤4*d ∧
  Odd67ClosurePaths.verify a d (missingCap m s t a z)=true ∧
  Odd67ClosurePaths.verify (a-1) (d-1) (missingCap m s t a z)=true

def Paid (m s t a z : Nat) : Prop :=
  exactCap m (a+t)+exactCap m (z+t)≤ceiling m s+
    max (credit m t (a+t)) (credit m t (z+t))

private def pairs (s : Nat) : Nat := s*(s-1)/2

private theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def fastCredit (m t s : Nat) : Nat := pairs t-(pairs s-fastCap m s)

private theorem fastCredit_eq {m : Nat} (lo : 62≤m) (t s : Nat) :
    fastCredit m t s=credit m t s := by
  unfold fastCredit credit SeparatorCreditArithmetic.credit
  rw [pairs_eq,pairs_eq,fast_eq lo]

private def fastMissing (m s t a z : Nat) : Nat :=
  (fastCap m (z+t)+t*a+pairs a)-(fastCap m s+1)

private theorem fastMissing_eq {m s : Nat} (lo : 62≤m) (later : 4*m+2≤s) (t a z : Nat) :
    fastMissing m s t a z=missingCap m s t a z := by
  have capS : exactCap m s=ceiling m s := ite_eq_right (by omega)
  unfold fastMissing missingCap smallSideBase
  rw [fast_eq lo,fast_eq lo,pairs_eq,capS]

private def paidDecision (m s t a z : Nat) : Bool :=
  decide (fastCap m (a+t)+fastCap m (z+t) ≤ fastCap m s+
    max (fastCredit m t (a+t)) (fastCredit m t (z+t)))

private def closureDecision (m s t a z : Nat) : Bool :=
  let d := degreeAfter m s t
  let k := 2*m-a-2
  decide (4≤a ∧ 3≤z ∧ 3≤d ∧ 10≤k ∧ k+3≤d ∧ z+k+10≤4*d) &&
    Odd67ClosurePaths.verify a d (fastMissing m s t a z) &&
    Odd67ClosurePaths.verify (a-1) (d-1) (fastMissing m s t a z)

private def check (m s t a z : Nat) : Bool :=
  paidDecision m s t a z || closureDecision m s t a z

private def row (m s t : Nat) : Bool :=
  let lo := degreeAfter m s t+1
  let hi := (s-t)/2
  (List.range (hi+1-lo)).all fun j=>
    let a := lo+j
    check m s t a (s-t-a)

def verify (m : Nat) : Bool :=
  (List.range 120).all fun i=>row m (4*m+2+i/30) (i%30)

private theorem extract {m s t a z : Nat} (lo : 62≤m) (start : 4*m+2≤s)
    (top : s≤4*m+5) (few : t<30) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) (pass : verify m=true) : Paid m s t a z ∨ ClosureFits m s t a z := by
  let idx := (s-(4*m+2))*30+t
  have allowed : idx<120 := by dsimp only [idx];omega
  have idxDiv : idx/30=s-(4*m+2) := by dsimp only [idx];omega
  have idxMod : idx%30=t := by dsimp only [idx];omega
  have ok := List.all_eq_true.mp pass idx (List.mem_range.mpr allowed)
  change row m (4*m+2+idx/30) (idx%30)=true at ok
  rw [idxDiv,idxMod,show 4*m+2+(s-(4*m+2))=s by omega] at ok
  let lower := degreeAfter m s t+1
  have order : a≤(s-t)/2 := by omega
  have position : a-lower∈List.range ((s-t)/2+1-lower) := by
    change lower≤a at aLower
    exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp ok (a-lower) position
  change check m s t (lower+(a-lower)) (s-t-(lower+(a-lower)))=true at entry
  rw [show lower+(a-lower)=a by change lower≤a at aLower;omega,show s-t-a=z by omega] at entry
  rcases Bool.or_eq_true_iff.mp entry with paid | close
  · left
    have roof := of_decide_eq_true paid
    have capS : exactCap m s=ceiling m s := ite_eq_right (by omega)
    change fastCap m (a+t)+fastCap m (z+t)≤fastCap m s+
      max (fastCredit m t (a+t)) (fastCredit m t (z+t)) at roof
    rw [fast_eq lo,fast_eq lo,fast_eq lo,capS,fastCredit_eq lo,fastCredit_eq lo] at roof
    exact roof
  right
  unfold closureDecision at close
  obtain ⟨initial,shorter⟩ := Bool.and_eq_true_iff.mp close
  obtain ⟨linear,spans⟩ := Bool.and_eq_true_iff.mp initial
  have bounds := of_decide_eq_true linear
  obtain ⟨aSize,zSize,dSize,kSize,stock,density⟩ := bounds
  rw [fastMissing_eq lo start] at spans shorter
  exact ⟨aSize,zSize,dSize,kSize,stock,density,spans,shorter⟩

theorem verify62 : verify 62=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<8 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verify63 : verify 63=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<8 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 62≤m) (hi : m≤63) (start : 4*m+2≤s)
    (top : s≤4*m+5) (few : t<30) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ ClosureFits m s t a z := by
  have cases : m=62 ∨ m=63 := by omega
  rcases cases with rfl|rfl
  · exact extract lo start top few aLower sorted mass verify62
  · exact extract lo start top few aLower sorted mass verify63

#print axioms verify62
#print axioms verify63
#print axioms covers
end Erdos556External.Odd62HeadPathCheck
