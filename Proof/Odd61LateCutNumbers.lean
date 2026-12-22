module
import all Odd60RaisedHeadNumbers

/-! C123 has uniform surplus eight after order 250. Use credit for
orders 251--254. From 255 onwards the worst-size deletion budget
already holds without the credit. -/
namespace Erdos556External.Odd61LateCutNumbers

open Odd60RaisedRamp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

abbrev cap (s : Nat) : Nat := ceiling 61 s
abbrev credit (t s : Nat) : Nat := Odd60RaisedHeadNumbers.credit 61 t s

theorem late_degree {s : Nat} (late : 251≤s) :
    minimumDegree 61 s=(s+3)/4+8 := by
  unfold minimumDegree Odd60Ramp.minimumDegree Odd60Ramp.surplus Odd60Ramp.seven
  split_ifs <;> simp_all <;> omega

private theorem compensated (s : Nat) (late : 250≤s) :
    cap s+52=VariableHereditaryCore.ceiling 61 7 s := by
  induction s with
  | zero => omega
  | succ p ih =>
    by_cases boundary : p+1=250
    · rw [boundary]
      decide +kernel
    have old := ih (by omega)
    have actual := step 61 p (by omega)
    have generic := VariableHereditaryCore.ceiling_step 61 7 p (by omega)
    change cap (p+1)=cap p+(minimumDegree 61 (p+1)-1) at actual
    rw [late_degree (by omega : 251≤p+1)] at actual
    rw [actual,generic]
    omega

private def pairs (s : Nat) : Nat := s*(s-1)/2

private theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def fastCap (s : Nat) : Nat :=
  if s<244 then
    if s≤122 then pairs s else pairs 122+pairs (s-122+1)
  else if s<250 then cap s else VariableHereditaryCore.ceiling 61 7 s-52

private theorem fastCap_eq (s : Nat) : fastCap s=cap s := by
  by_cases small : s<244
  · rw [fastCap,ite_eq_left small,cap,before_raise 61 s (by omega),Odd60Ramp.below_first (by omega)]
    by_cases tiny : s≤122
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small (by omega : s≤2*61)]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,
      AdaptiveCutCaps.cap_middle (by omega : 2*61≤s) (by omega : s≤4*61)]
  rw [fastCap,ite_eq_right small]
  by_cases before : s<250
  · exact ite_eq_left before
  rw [ite_eq_right before,←compensated s (by omega)]
  omega

private theorem cap_step_mono (s : Nat) : cap s≤cap (s+1) := by
  by_cases before : s+1<244
  · rw [cap,cap,before_raise 61 s (by omega),before_raise 61 (s+1) (by omega),
      Odd60Ramp.below_first (by omega : s<4*61),Odd60Ramp.below_first (by omega : s+1<4*61)]
    by_cases tiny : s+1≤122
    · rw [AdaptiveCutCaps.cap_small (by omega : s≤2*61),AdaptiveCutCaps.cap_small (by omega : s+1≤2*61)]
      exact Nat.choose_le_choose 2 (by omega)
    rw [AdaptiveCutCaps.cap_middle (by omega : 2*61≤s) (by omega : s≤4*61),
      AdaptiveCutCaps.cap_middle (by omega : 2*61≤s+1) (by omega : s+1≤4*61)]
    exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _
  by_cases boundary : s+1=244
  · have h : s=243 := by omega
    rw [h]
    decide +kernel
  change ceiling 61 s≤ceiling 61 (s+1)
  rw [step 61 s (by omega)]
  exact Nat.le_add_right _ _

theorem cap_mono {a b : Nat} (h : a≤b) : cap a≤cap b := by
  induction b with
  | zero =>
    have eq : a=0 := by omega
    rw [eq]
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]
    exact (ih (by omega)).trans (cap_step_mono b)

private def fastCredit (t s : Nat) : Nat := pairs t-(pairs s-fastCap s)

private theorem fastCredit_eq (t s : Nat) : fastCredit t s=credit t s := by
  unfold fastCredit credit Odd60RaisedHeadNumbers.credit
  rw [pairs_eq,pairs_eq,fastCap_eq]

private def row (s t : Nat) (useCredit : Bool) : Bool :=
  let lo := (s+3)/4+9
  let hi := (s+t)/2
  (List.range (hi+1-lo)).all fun i=>
    let a := lo+i
    let b := s+t-a
    decide (fastCap a+fastCap b≤fastCap s+
      if useCredit then max (fastCredit t a) (fastCredit t b) else 0)

def verifyPrefix : Bool :=
  (List.range 120).all fun i=>row (251+i/30) (i%30) true

def verifyTail : Bool :=
  (List.range 235).all fun i=>row (255+i) 29 false

theorem verifiedPrefix : verifyPrefix=true := by
  apply of_slices (width:=15) (by decide)
  intro j hj
  change j<8 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verifiedTail : verifyTail=true := by
  apply of_slices (width:=8) (by decide)
  intro j hj
  change j<30 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨
      j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨
      j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem sorted_check {s t a b : Nat} (low : 251≤s) (top : s≤489)
    (few : t<30) (aLower : (s+3)/4+9≤a) (sorted : a≤b)
    (mass : a+b=s+t) : cap a+cap b≤cap s+max (credit t a) (credit t b) := by
  let j := (s+3)/4+9
  by_cases early : s<255
  · let i := (s-251)*30+t
    have inside : i<120 := by dsimp only [i];omega
    have div : i/30=s-251 := by dsimp only [i];omega
    have mod : i%30=t := by dsimp only [i];omega
    have ok := List.all_eq_true.mp verifiedPrefix i (List.mem_range.mpr inside)
    change row (251+i/30) (i%30) true=true at ok
    rw [div,mod,show 251+(s-251)=s by omega] at ok
    have below : a-j∈List.range ((s+t)/2+1-j) := by dsimp only [j];exact List.mem_range.mpr (by omega)
    have entry := List.all_eq_true.mp ok (a-j) below
    change decide (fastCap (j+(a-j))+fastCap (s+t-(j+(a-j)))≤fastCap s+
      max (fastCredit t (j+(a-j))) (fastCredit t (s+t-(j+(a-j)))))=true at entry
    rw [show j+(a-j)=a by dsimp only [j];omega,show s+t-a=b by omega] at entry
    have roof := of_decide_eq_true entry
    simpa only [fastCap_eq,fastCredit_eq] using roof
  have inside : s-255∈List.range 235 := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp verifiedTail (s-255) inside
  change row (255+(s-255)) 29 false=true at ok
  rw [show 255+(s-255)=s by omega] at ok
  have below : a-j∈List.range ((s+29)/2+1-j) := by dsimp only [j];exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp ok (a-j) below
  change decide (fastCap (j+(a-j))+fastCap (s+29-(j+(a-j)))≤fastCap s+0)=true at entry
  rw [show j+(a-j)=a by dsimp only [j];omega] at entry
  have roof : cap a+cap (s+29-a)≤cap s := by simpa only [fastCap_eq,Nat.add_zero] using (of_decide_eq_true entry)
  have enlarging : cap b≤cap (s+29-a) := cap_mono (by omega)
  exact ((Nat.add_le_add_left enlarging _).trans roof).trans (Nat.le_add_right _ _)

theorem covers {s t a b : Nat} (low : 251≤s) (top : s≤489)
    (few : t<30) (aLower : (s+3)/4+9≤a) (bLower : (s+3)/4+9≤b)
    (mass : a+b=s+t) :
    cap a+cap b≤cap s+max (credit t a) (credit t b) := by
  by_cases sorted : a≤b
  · exact sorted_check low top few aLower sorted mass
  have swapped := sorted_check low top few bLower (by omega : b≤a) (by omega : b+a=s+t)
  simpa only [Nat.add_comm (cap b) (cap a),Nat.max_comm (credit t b) (credit t a)] using swapped

#print axioms covers
end Erdos556External.Odd61LateCutNumbers
