module
import all Odd60LateCap
import all Odd60RaisedHeadNumbers

/-! Tail separator certificates for the raised C121 ramp. Both degree regimes are certified for up to 29 deletions.
From order 251 onward, the uncredited budget at 29 deletions suffices. -/
namespace Erdos556External.Odd60LateCutNumbers

open Odd60LateCap FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev credit (t s : Nat) : Nat := Odd60RaisedHeadNumbers.credit 60 t s

def orderFloor (s : Nat) : Nat := (s+3)/4+(if Odd60Ramp.seven 60 s then 7 else 8)+1

private def fastCredit (t s : Nat) : Nat := pairs t-(pairs s-fastCap s)

theorem fastCredit_eq (t s : Nat) : fastCredit t s=credit t s := by
  unfold fastCredit credit Odd60RaisedHeadNumbers.credit
  rw [pairs_eq,pairs_eq,fastCap_eq]

private def row (s t : Nat) (useCredit : Bool) : Bool :=
  let lo := orderFloor s
  let hi := (s+t)/2
  (List.range (hi+1-lo)).all fun i=>
    let a := lo+i
    let b := s+t-a
    decide (fastCap a+fastCap b≤fastCap s+
      if useCredit then max (fastCredit t a) (fastCredit t b) else 0)

def verifyPrefix : Bool :=
  (List.range 120).all fun i=>row (247+i/30) (i%30) true

def verifyTail : Bool :=
  (List.range 231).all fun i=>row (251+i) 29 false

theorem verifiedPrefix : verifyPrefix=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<8 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verifiedTail : verifyTail=true := by
  apply of_slices (width:=8) (by decide)
  intro j hj
  change j<29 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem row_sound {s t a b : Nat} {useCredit : Bool}
    (aLower : orderFloor s≤a) (sorted : a≤b) (mass : a+b=s+t)
    (ok : row s t useCredit=true) :
    cap a+cap b≤cap s+(if useCredit then max (credit t a) (credit t b) else 0) := by
  let j := orderFloor s
  have below : a-j∈List.range ((s+t)/2+1-j) := by
    change j≤a at aLower
    exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp ok (a-j) below
  change decide (fastCap (j+(a-j))+fastCap (s+t-(j+(a-j)))≤fastCap s+
    (if useCredit then max (fastCredit t (j+(a-j))) (fastCredit t (s+t-(j+(a-j)))) else 0))=true at entry
  rw [show j+(a-j)=a by change j≤a at aLower;omega,show s+t-a=b by omega] at entry
  have roof := of_decide_eq_true entry
  simpa only [fastCap_eq,fastCredit_eq] using roof

private theorem sorted_check {s t a b : Nat} (low : 247≤s) (top : s≤481)
    (few : t<30) (aLower : orderFloor s≤a) (sorted : a≤b)
    (mass : a+b=s+t) : cap a+cap b≤cap s+max (credit t a) (credit t b) := by
  by_cases early : s<251
  · let i := (s-247)*30+t
    have inside : i<120 := by dsimp only [i];omega
    have div : i/30=s-247 := by dsimp only [i];omega
    have mod : i%30=t := by dsimp only [i];omega
    have ok := List.all_eq_true.mp verifiedPrefix i (List.mem_range.mpr inside)
    change row (247+i/30) (i%30) true=true at ok
    rw [div,mod,show 247+(s-247)=s by omega] at ok
    exact row_sound aLower sorted mass ok
  have inside : s-251∈List.range 231 := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp verifiedTail (s-251) inside
  change row (251+(s-251)) 29 false=true at ok
  rw [show 251+(s-251)=s by omega] at ok
  have sorted' : a≤s+29-a := by omega
  have mass' : a+(s+29-a)=s+29 := by omega
  have roof : cap a+cap (s+29-a)≤cap s := by
    simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using row_sound aLower sorted' mass' ok
  have enlarging : cap b≤cap (s+29-a) := cap_mono (by omega)
  exact ((Nat.add_le_add_left enlarging _).trans roof).trans (Nat.le_add_right _ _)

theorem covers {s t a b : Nat} (low : 247≤s) (top : s≤481)
    (few : t<30) (aLower : orderFloor s≤a) (bLower : orderFloor s≤b)
    (mass : a+b=s+t) :
    cap a+cap b≤cap s+max (credit t a) (credit t b) := by
  by_cases sorted : a≤b
  · exact sorted_check low top few aLower sorted mass
  have swapped := sorted_check low top few bLower (by omega : b≤a) (by omega : b+a=s+t)
  simpa only [Nat.add_comm (cap b) (cap a),Nat.max_comm (credit t b) (credit t a)] using swapped

#print axioms covers
end Erdos556External.Odd60LateCutNumbers
