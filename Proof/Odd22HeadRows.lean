module
import all Odd22Ramp
import all Odd67ClosurePaths
import all Erdos556External.FiniteBooleanRows

/-! Check the three initial orders of the C45 ramp. Below 18 deletions, full separator credit leaves only large shores. Below 16
deletions the left spanning-path bounds and the right prescribed-path
alternatives apply. -/
namespace Erdos556External.Odd22HeadRows

open Odd22Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def headLimit (m s : Nat) : Nat := if s=4*m+2 then 15 else 16

theorem headLimit_le (m s : Nat) : headLimit m s≤16 := by
  unfold headLimit
  split <;> decide

def degreeAfter (m s t : Nat) : Nat := minimumDegree m s-t

def missingCap (m s t a z : Nat) : Nat :=
  (ceiling m (z+t)+t*a+Nat.choose a 2)-(ceiling m s+1)

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def Paid (m s t a z : Nat) : Prop :=
  ceiling m (a+t)+ceiling m (z+t)≤ceiling m s+max (credit m t (a+t)) (credit m t (z+t))

def shoreFloor (m s t : Nat) : Nat :=
  2*m+1+if s=4*m+3 ∧ t=25 then 1 else 0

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

private def check (m s t a z : Nat) : Bool :=
  paidDecision m s t a z ||
    (decide (shoreFloor m s t≤a+t ∧ shoreFloor m s t≤z+t) && (if t<headLimit m s then closureDecision m s t a z else true))

private def row (m s t : Nat) : Bool :=
  let lo := degreeAfter m s t+1
  let hi := (s-t)/2
  (List.range (hi+1-lo)).all fun j=>
    let a := lo+j
    check m s t a (s-t-a)

def verify (m : Nat) : Bool :=
  (List.range 84).all fun i=>if i%28<18 then row m (4*m+1+i/28) (i%28) else true

theorem extract {m s t a z : Nat} (start : 4*m+1≤s)
    (top : s≤4*m+3) (few : t<18) (aLower : degreeAfter m s t+1≤a)
    (sorted : a≤z) (mass : a+z+t=s) (pass : verify m=true) :
    Paid m s t a z ∨ (shoreFloor m s t≤a+t ∧ shoreFloor m s t≤z+t ∧ (t<headLimit m s → Fits m s t a z)) := by
  let idx := (s-(4*m+1))*28+t
  have allowed : idx<84 := by dsimp only [idx];omega
  have idxDiv : idx/28=s-(4*m+1) := by dsimp only [idx];omega
  have idxMod : idx%28=t := by dsimp only [idx];omega
  have ok := List.all_eq_true.mp pass idx (List.mem_range.mpr allowed)
  change (if idx%28<18 then row m (4*m+1+idx/28) (idx%28) else true)=true at ok
  rw [idxDiv,idxMod,ite_eq_left few,show 4*m+1+(s-(4*m+1))=s by omega] at ok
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
  change (if t<headLimit m s then closureDecision m s t a z else true)=true at decision
  rw [ite_eq_left small] at decision
  have standard := decision
  unfold closureDecision at standard
  obtain ⟨initial,shorter⟩ := Bool.and_eq_true_iff.mp standard
  obtain ⟨linear,spans⟩ := Bool.and_eq_true_iff.mp initial
  obtain ⟨aSize,zSize,dSize,kSize,room,path⟩ := of_decide_eq_true linear
  rw [fastMissing_eq] at spans shorter
  exact ⟨aSize,zSize,dSize,kSize,room,path,spans,shorter⟩

end Erdos556External.Odd22HeadRows
