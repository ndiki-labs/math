module
import all Odd60Ramp
import all Odd67ClosurePaths
import all Erdos556External.FiniteBooleanRows

/-! Check the six exceptional head orders of the source C121/C123
ramps. Full separator credit leaves only large shores. Below 30
deletions the left spanning-path bounds and the right prescribed-path
alternatives apply. -/
namespace Erdos556External.Odd60HeadNumbers

open Odd60Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def degreeAfter (m s t : Nat) : Nat := minimumDegree m s-t

def missingCap (m s t a z : Nat) : Nat :=
  (ceiling m (z+t)+t*a+Nat.choose a 2)-(ceiling m s+1)

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def Paid (m s t a z : Nat) : Prop :=
  ceiling m (a+t)+ceiling m (z+t)≤ceiling m s+max (credit m t (a+t)) (credit m t (z+t))

def Fits (m s t a z : Nat) : Prop :=
  let d := degreeAfter m s t
  let k := 2*m-a-2
  4≤a ∧ 3≤z ∧ 3≤d ∧ 2≤k ∧ k<z ∧
  ((9≤k ∧ k+3≤d ∧ z+max 20 (k+10)≤4*d) ∨ z+2≤2*d) ∧
  Odd67ClosurePaths.verify a d (missingCap m s t a z)=true ∧
  Odd67ClosurePaths.verify (a-1) (d-1) (missingCap m s t a z)=true

private def pairs (s : Nat) : Nat := s*(s-1)/2

private theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def fastCap (m s : Nat) : Nat :=
  if s<4*m then
    if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1)
  else ceiling m s

private theorem fastCap_eq (m s : Nat) : fastCap m s=ceiling m s := by
  by_cases small : s<4*m
  · rw [fastCap,ite_eq_left small,below_first small]
    by_cases tiny : s≤2*m
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small tiny]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) (by omega)]
  exact ite_eq_right small

private def fastCredit (m t s : Nat) : Nat := pairs t-(pairs s-fastCap m s)

private theorem fastCredit_eq (m t s : Nat) : fastCredit m t s=credit m t s := by
  unfold fastCredit credit
  rw [pairs_eq,pairs_eq,fastCap_eq]

private def fastMissing (m s t a z : Nat) : Nat :=
  (fastCap m (z+t)+t*a+pairs a)-(fastCap m s+1)

private theorem fastMissing_eq (m s t a z : Nat) : fastMissing m s t a z=missingCap m s t a z := by
  unfold fastMissing missingCap
  rw [fastCap_eq,fastCap_eq,pairs_eq]

private def paidDecision (m s t a z : Nat) : Bool :=
  decide (fastCap m (a+t)+fastCap m (z+t)≤fastCap m s+
    max (fastCredit m t (a+t)) (fastCredit m t (z+t)))

private def closureDecision (m s t a z : Nat) : Bool :=
  let d := degreeAfter m s t
  let k := 2*m-a-2
  decide (4≤a ∧ 3≤z ∧ 3≤d ∧ 2≤k ∧ k<z ∧
    ((9≤k ∧ k+3≤d ∧ z+max 20 (k+10)≤4*d) ∨ z+2≤2*d)) &&
    Odd67ClosurePaths.verify a d (fastMissing m s t a z) &&
    Odd67ClosurePaths.verify (a-1) (d-1) (fastMissing m s t a z)

/-- The seven first head-order profiles that need an additional argument
under the source ramp. The pair describes the sorted component sizes. -/
def Exceptional (m s t a z : Nat) : Prop :=
  s=4*m+1 ∧
    ((m=60 ∧ ((t=27 ∧ a=107 ∧ z=107) ∨ (t=28 ∧ a=106 ∧ z=107) ∨
      (t=29 ∧ ((a=104 ∧ z=108) ∨ (a=105 ∧ z=107) ∨ (a=106 ∧ z=106))))) ∨
     (m=61 ∧ t=29 ∧ ((a=107 ∧ z=109) ∨ (a=108 ∧ z=108))))

instance (m s t a z : Nat) : Decidable (Exceptional m s t a z) := by
  unfold Exceptional
  infer_instance

private def check (m s t a z : Nat) : Bool :=
  paidDecision m s t a z ||
    (decide (2*m+1≤a+t ∧ 2*m+1≤z+t) && (if t<30 then closureDecision m s t a z || decide (Exceptional m s t a z) else true))

private def row (m s t : Nat) : Bool :=
  let lo := degreeAfter m s t+1
  let hi := (s-t)/2
  (List.range (hi+1-lo)).all fun j=>
    let a := lo+j
    check m s t a (s-t-a)

def verify (m : Nat) : Bool :=
  (List.range 192).all fun i=>row m (4*m+1+i/32) (i%32)

private theorem extract {m s t a z : Nat} (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<32) (aLower : degreeAfter m s t+1≤a)
    (sorted : a≤z) (mass : a+z+t=s) (pass : verify m=true) :
    Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z ∨ Exceptional m s t a z)) := by
  let idx := (s-(4*m+1))*32+t
  have allowed : idx<192 := by dsimp only [idx];omega
  have idxDiv : idx/32=s-(4*m+1) := by dsimp only [idx];omega
  have idxMod : idx%32=t := by dsimp only [idx];omega
  have ok := List.all_eq_true.mp pass idx (List.mem_range.mpr allowed)
  change row m (4*m+1+idx/32) (idx%32)=true at ok
  rw [idxDiv,idxMod,show 4*m+1+(s-(4*m+1))=s by omega] at ok
  let lower := degreeAfter m s t+1
  have order : a≤(s-t)/2 := by omega
  have position : a-lower∈List.range ((s-t)/2+1-lower) := by
    change lower≤a at aLower
    exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp ok (a-lower) position
  change check m s t (lower+(a-lower)) (s-t-(lower+(a-lower)))=true at entry
  rw [show lower+(a-lower)=a by change lower≤a at aLower;omega,show s-t-a=z by omega] at entry
  rcases Bool.or_eq_true_iff.mp entry with paid | surviving
  · left
    have roof := of_decide_eq_true paid
    change fastCap m (a+t)+fastCap m (z+t)≤fastCap m s+
      max (fastCredit m t (a+t)) (fastCredit m t (z+t)) at roof
    rw [fastCap_eq,fastCap_eq,fastCap_eq,fastCredit_eq,fastCredit_eq] at roof
    exact roof
  right
  obtain ⟨shores,decision⟩ := Bool.and_eq_true_iff.mp surviving
  obtain ⟨left,right⟩ := of_decide_eq_true shores
  refine ⟨left,right,?_⟩
  intro small
  change (if t<30 then closureDecision m s t a z || decide (Exceptional m s t a z) else true)=true at decision
  rw [ite_eq_left small] at decision
  rcases Bool.or_eq_true_iff.mp decision with standard | exceptional
  swap
  · exact Or.inr (of_decide_eq_true exceptional)
  left
  unfold closureDecision at standard
  obtain ⟨initial,shorter⟩ := Bool.and_eq_true_iff.mp standard
  obtain ⟨linear,spans⟩ := Bool.and_eq_true_iff.mp initial
  obtain ⟨aSize,zSize,dSize,kSize,room,path⟩ := of_decide_eq_true linear
  rw [fastMissing_eq] at spans shorter
  exact ⟨aSize,zSize,dSize,kSize,room,path,spans,shorter⟩

theorem verify60 : verify 60=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<12 at hj
  have split : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verify61 : verify 61=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<12 at hj
  have split : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 60≤m) (hi : m≤61) (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<32) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z ∨ Exceptional m s t a z)) := by
  have cases : m=60 ∨ m=61 := by omega
  rcases cases with rfl|rfl
  · exact extract start top few aLower sorted mass verify60
  · exact extract start top few aLower sorted mass verify61

#print axioms covers
end Erdos556External.Odd60HeadNumbers
