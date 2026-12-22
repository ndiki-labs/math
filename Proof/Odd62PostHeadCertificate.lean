module
import all Odd62PostHeadCuts
import all Odd62LateCutArithmetic

/-! Kernel check for the few surplus-eight orders below 265. Count the
separator credit in both unions and take the larger saving. -/
namespace Erdos556External.Odd62PostHeadCertificate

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

def row (m s t : Nat) : Bool :=
  let lo := (s+3)/4+9
  let hi := (s+t)/2
  (List.range (if lo≤hi then hi-lo+1 else 0)).all fun i=>
    let a := lo+i
    let b := s+t-a
    decide (fastCap m a+fastCap m b≤fastCap m s+max (fastCredit m t a) (fastCredit m t b))

def verify (m : Nat) : Bool :=
  (List.range ((265-(4*m+6))*30)).all fun i=>row m (4*m+6+i/30) (i%30)

private theorem checked {m : Nat} (lo : 62≤m) (hi : m≤63) (pass : verify m=true) :
    WindowCertificate m := by
  intro s t a b start top few aLower bLower aUpper bUpper total
  let idx := (s-(4*m+6))*30+t
  have allowed : idx<(265-(4*m+6))*30 := by dsimp only [idx];omega
  have idxDiv : idx/30=s-(4*m+6) := by dsimp only [idx];omega
  have idxMod : idx%30=t := by dsimp only [idx];omega
  have ok := List.all_eq_true.mp pass idx (List.mem_range.mpr allowed)
  change row m (4*m+6+idx/30) (idx%30)=true at ok
  rw [idxDiv,idxMod,show 4*m+6+(s-(4*m+6))=s by omega] at ok
  let x := min a b
  let y := max a b
  have small : (s+3)/4+9≤x := Nat.le_min.mpr ⟨aLower,bLower⟩
  have order : x≤y := (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  have sum : x+y=a+b := by dsimp only [x,y];omega
  have high : x≤(s+t)/2 := by omega
  have position : x-((s+3)/4+9)∈List.range ((s+t)/2-((s+3)/4+9)+1) :=
    List.mem_range.mpr (by omega)
  unfold row at ok
  simp only [ite_eq_left (show (s+3)/4+9≤(s+t)/2 by omega)] at ok
  have pair := List.all_eq_true.mp ok _ position
  simp only [show (s+3)/4+9+(x-((s+3)/4+9))=x by omega,show s+t-x=y by omega] at pair
  have roof := of_decide_eq_true pair
  have capS : Odd62LateCuts.exactCap m s=ceiling m s := ite_eq_right (by omega)
  rw [fast_eq lo,fast_eq lo,fast_eq lo,capS,fastCredit_eq lo,fastCredit_eq lo] at roof
  by_cases ordered : a≤b
  · simpa only [x,y,Nat.min_eq_left ordered,Nat.max_eq_right ordered] using roof
  have reverse : b≤a := by omega
  simpa only [x,y,Nat.min_eq_right reverse,Nat.max_eq_left reverse,Nat.add_comm,
    Nat.max_comm (credit m t b) (credit m t a)] using roof

theorem verify62 : verify 62=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<22 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verify63 : verify 63=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<14 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m : Nat} (lo : 62≤m) (hi : m≤63) : WindowCertificate m := by
  have cases : m=62 ∨ m=63 := by omega
  rcases cases with rfl|rfl
  · exact checked lo hi verify62
  · exact checked lo hi verify63

#print axioms verify62
#print axioms verify63
#print axioms covers
end Erdos556External.Odd62PostHeadCertificate
