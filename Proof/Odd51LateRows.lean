module
import all Odd51Ramp
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.Odd51LateRows

open Odd51Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

def prefixCount (m : Nat) : Nat := 59-m
def creditLow (m : Nat) : Nat := 7*m-94
def creditHigh (m : Nat) : Nat := 5*m+37
def creditCount (m : Nat) : Nat := prefixCount m+(creditHigh m-creditLow m+1)

def needsCredit (m s : Nat) : Prop := s≤4*m+8+prefixCount m ∨ (creditLow m≤s ∧ s≤creditHigh m)
instance (m s : Nat) : Decidable (needsCredit m s) := by unfold needsCredit; infer_instance

def creditOrder (m i : Nat) : Nat := if i<prefixCount m then 4*m+9+i else creditLow m+(i-prefixCount m)

private def fastCredit (m t s : Nat) : Nat := pairs t-(pairs s-fastCap m s)

private theorem fastCredit_eq {m : Nat} (lo : 51≤m) (hi : m≤52) (t s : Nat) :
    fastCredit m t s=credit m t s := by
  unfold fastCredit credit
  rw [pairs_eq,pairs_eq,fastCap_eq lo hi]

def row (m s t : Nat) (useCredit : Bool) : Bool :=
  let lo := orderFloor m s
  let hi := (s+t)/2
  (List.range (hi+1-lo)).all fun i=>
    let a := lo+i
    let b := s+t-a
    decide (fastCap m a+fastCap m b≤fastCap m s+
      if useCredit then max (fastCredit m t a) (fastCredit m t b) else 0)

def verifyCredit (m : Nat) : Bool :=
  (List.range (30*creditCount m)).all fun i=>row m (creditOrder m (i/30)) (i%30) true

def verifyTail (m : Nat) : Bool :=
  (List.range (4*m-7)).all fun i=>
    let s := 4*m+9+i
    if needsCredit m s then true else row m s 29 false

private theorem row_sound {m s t a b : Nat} {useCredit : Bool}
    (lo : 51≤m) (hi : m≤52) (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t)
    (ok : row m s t useCredit=true) :
    ceiling m a+ceiling m b≤ceiling m s+(if useCredit then max (credit m t a) (credit m t b) else 0) := by
  let j := orderFloor m s
  have below : a-j∈List.range ((s+t)/2+1-j) := by
    change j≤a at aLower
    exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp ok (a-j) below
  change decide (fastCap m (j+(a-j))+fastCap m (s+t-(j+(a-j)))≤fastCap m s+
    (if useCredit then max (fastCredit m t (j+(a-j))) (fastCredit m t (s+t-(j+(a-j)))) else 0))=true at entry
  rw [show j+(a-j)=a by change j≤a at aLower;omega,show s+t-a=b by omega] at entry
  have roof := of_decide_eq_true entry
  simpa only [fastCap_eq lo hi,fastCredit_eq lo hi] using roof

private theorem ceiling_mono (m : Nat) {a b : Nat} (hab : a≤b) : ceiling m a≤ceiling m b := by
  induction b with
  | zero =>
    have equal : a=0 := by omega
    rw [equal]
  | succ j ih =>
    by_cases last : a=j+1
    · rw [last]
    apply (ih (by omega)).trans
    by_cases before : j+1<4*m
    · rw [below_first (by omega : j<4*m),below_first before]
      by_cases tiny : j+1≤2*m
      · rw [AdaptiveCutCaps.cap_small (by omega : j≤2*m),AdaptiveCutCaps.cap_small tiny]
        exact Nat.choose_le_choose 2 (by omega)
      rw [AdaptiveCutCaps.cap_middle (by omega : 2*m≤j) (by omega : j≤4*m),
        AdaptiveCutCaps.cap_middle (by omega : 2*m≤j+1) (by omega : j+1≤4*m)]
      exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _
    by_cases boundary : j+1=4*m
    · have prior : j<4*m := by omega
      by_cases tiny : j≤2*m
      · have atMost : m≤1 := by omega
        rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
        · omega
        have J : j=3 := by omega
        subst j
        decide
      rw [boundary,first,below_first prior,
        AdaptiveCutCaps.cap_middle (by omega : 2*m≤j) (by omega : j≤4*m)]
      have eqj : j-2*m+1=2*m := by omega
      rw [eqj,←pairs_eq]
      unfold pairs
      have twice : (2*m)*(2*m-1)=4*m*m-2*m := by
        have positive : 1≤2*m := by omega
        have multiply := Nat.mul_sub_left_distrib (2*m) (2*m) 1
        rw [Nat.mul_one,show (2*m)*(2*m)=4*m*m by ring] at multiply
        exact multiply
      omega
    rw [step m j (by omega)]
    exact Nat.le_add_right _ _

private theorem index_credit {m s : Nat} (later : 4*m+9≤s) (inCase : needsCredit m s) :
    ∃ i, i<creditCount m ∧ creditOrder m i=s := by
  rcases inCase with first | other
  · refine ⟨s-(4*m+9),by unfold creditCount;omega,?_⟩
    rw [creditOrder,ite_eq_left (by omega)]
    omega
  refine ⟨prefixCount m+(s-creditLow m),by unfold creditCount;omega,?_⟩
  rw [creditOrder,ite_eq_right (by omega)]
  omega

private theorem sorted_check {m s t a b : Nat} (lo : 51≤m) (hi : m≤52)
    (passCredit : verifyCredit m=true) (passTail : verifyTail m=true)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<30)
    (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t) :
    ceiling m a+ceiling m b≤ceiling m s+max (credit m t a) (credit m t b) := by
  by_cases inCase : needsCredit m s
  · obtain ⟨j,valid,same⟩ := index_credit later inCase
    let i := j*30+t
    have inside : i<30*creditCount m := by dsimp only [i];omega
    have div : i/30=j := by dsimp only [i];omega
    have mod : i%30=t := by dsimp only [i];omega
    have ok := List.all_eq_true.mp passCredit i (List.mem_range.mpr inside)
    change row m (creditOrder m (i/30)) (i%30) true=true at ok
    rw [div,mod,same] at ok
    exact row_sound lo hi aLower sorted mass ok
  have inside : s-(4*m+9)∈List.range (4*m-7) := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp passTail (s-(4*m+9)) inside
  change (if needsCredit m (4*m+9+(s-(4*m+9))) then true
    else row m (4*m+9+(s-(4*m+9))) 29 false)=true at ok
  rw [show 4*m+9+(s-(4*m+9))=s by omega,ite_eq_right inCase] at ok
  have sorted' : a≤s+29-a := by omega
  have mass' : a+(s+29-a)=s+29 := by omega
  have roof : ceiling m a+ceiling m (s+29-a)≤ceiling m s := by
    simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using row_sound lo hi aLower sorted' mass' ok
  have enlarging : ceiling m b≤ceiling m (s+29-a) := ceiling_mono m (by omega)
  exact ((Nat.add_le_add_left enlarging _).trans roof).trans (Nat.le_add_right _ _)

theorem covers {m s t a b : Nat} (lo : 51≤m) (hi : m≤52)
    (passCredit : verifyCredit m=true) (passTail : verifyTail m=true)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<30)
    (aLower : orderFloor m s≤a) (bLower : orderFloor m s≤b) (mass : a+b=s+t) :
    ceiling m a+ceiling m b≤ceiling m s+max (credit m t a) (credit m t b) := by
  by_cases sorted : a≤b
  · exact sorted_check lo hi passCredit passTail later top few aLower sorted mass
  have swapped := sorted_check lo hi passCredit passTail later top few bLower (by omega : b≤a)
    (by omega : b+a=s+t)
  simpa only [Nat.add_comm (ceiling m b),Nat.max_comm (credit m t b)] using swapped

#print axioms covers
end Erdos556External.Odd51LateRows
