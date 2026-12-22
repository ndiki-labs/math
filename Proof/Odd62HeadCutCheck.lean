module
import all Odd62PostHeadCuts
import all Odd62LateCutArithmetic

/-! Partial certificate for the four high-surplus orders. The full
shared-cut credit forces any surviving separation to have two large sides. -/
namespace Erdos556External.Odd62HeadCutCheck

open Odd62Ramp Odd62PostHeadCuts Odd62LateCutArithmetic
open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def pairs (s : Nat) : Nat := s*(s-1)/2

private theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def fastCredit (m t s : Nat) : Nat :=
  pairs t-(pairs s-fastCap m s)

private theorem fastCredit_eq {m : Nat} (lo : 62≤m) (t s : Nat) :
    fastCredit m t s=credit m t s := by
  unfold fastCredit credit SeparatorCreditArithmetic.credit
  rw [pairs_eq,pairs_eq,fast_eq lo]

def minimumCutSize (m s : Nat) : Nat :=
  if s=4*m+2 then 20 else if s=4*m+3 then 23 else if s=4*m+4 then 26 else 28

def survives (m s t a b : Nat) : Prop :=
  minimumCutSize m s≤t ∧ 2*m+2≤a ∧ 2*m+2≤b

instance (m s t a b : Nat) : Decidable (survives m s t a b) := by unfold survives;infer_instance

def row (m s t : Nat) : Bool :=
  let lo := (s+3)/4+surplus m s+1
  let hi := (s+t)/2
  (List.range (if lo≤hi then hi-lo+1 else 0)).all fun i=>
    let a := lo+i
    let b := s+t-a
    decide (fastCap m a+fastCap m b≤fastCap m s+max (fastCredit m t a) (fastCredit m t b) ∨
      survives m s t a b)

def verify (m : Nat) : Bool :=
  (List.range 128).all fun i=>row m (4*m+2+i/32) (i%32)

def HeadCertificate (m : Nat) : Prop :=
  ∀ s t a b : Nat,4*m+2≤s → s≤4*m+5 → t<32 →
    (s+3)/4+surplus m s+1≤a → (s+3)/4+surplus m s+1≤b → a+b=s+t →
    Odd62LateCuts.exactCap m a+Odd62LateCuts.exactCap m b≤ceiling m s+
        max (credit m t a) (credit m t b) ∨ survives m s t a b

private theorem checked {m : Nat} (lo : 62≤m) (_hi : m≤63) (pass : verify m=true) :
    HeadCertificate m := by
  intro s t a b start top few aLower bLower total
  let idx := (s-(4*m+2))*32+t
  have allowed : idx<128 := by dsimp only [idx];omega
  have idxDiv : idx/32=s-(4*m+2) := by dsimp only [idx];omega
  have idxMod : idx%32=t := by dsimp only [idx];omega
  have ok := List.all_eq_true.mp pass idx (List.mem_range.mpr allowed)
  change row m (4*m+2+idx/32) (idx%32)=true at ok
  rw [idxDiv,idxMod,show 4*m+2+(s-(4*m+2))=s by omega] at ok
  let x := min a b
  let y := max a b
  have small : (s+3)/4+surplus m s+1≤x := Nat.le_min.mpr ⟨aLower,bLower⟩
  have order : x≤y := (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  have sum : x+y=a+b := by dsimp only [x,y];omega
  have high : x≤(s+t)/2 := by omega
  have position : x-((s+3)/4+surplus m s+1)∈List.range ((s+t)/2-((s+3)/4+surplus m s+1)+1) :=
    List.mem_range.mpr (by omega)
  unfold row at ok
  simp only [ite_eq_left (show (s+3)/4+surplus m s+1≤(s+t)/2 by omega)] at ok
  have pair := List.all_eq_true.mp ok _ position
  simp only [show (s+3)/4+surplus m s+1+(x-((s+3)/4+surplus m s+1))=x by omega,show s+t-x=y by omega] at pair
  have roof := of_decide_eq_true pair
  have capS : Odd62LateCuts.exactCap m s=ceiling m s := ite_eq_right (by omega)
  rw [fast_eq lo,fast_eq lo,fast_eq lo,capS,fastCredit_eq lo,fastCredit_eq lo] at roof
  by_cases ordered : a≤b
  · simpa only [x,y,Nat.min_eq_left ordered,Nat.max_eq_right ordered] using roof
  have reverse : b≤a := by omega
  simpa only [x,y,Nat.min_eq_right reverse,Nat.max_eq_left reverse,Nat.add_comm,
    Nat.max_comm (credit m t b) (credit m t a),survives,and_left_comm,And.comm] using roof

theorem verify62 : verify 62=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<8 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verify63 : verify 63=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<8 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m : Nat} (lo : 62≤m) (hi : m≤63) : HeadCertificate m := by
  have cases : m=62 ∨ m=63 := by omega
  rcases cases with rfl|rfl
  · exact checked lo hi verify62
  · exact checked lo hi verify63

#print axioms verify62
#print axioms verify63
#print axioms covers
end Erdos556External.Odd62HeadCutCheck
