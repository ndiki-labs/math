module
import all Odd41Ramp
import all Erdos556External.FiniteBooleanRows
import all OddPaidCuts

namespace Erdos556External.Odd41LateRows

open Odd41Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

def creditLow (_m : Nat) : Nat := 199
def creditHigh (_m : Nat) : Nat := 242
def creditCount (m : Nat) : Nat := 11+(creditHigh m-creditLow m+1)

def needsCredit (m s : Nat) : Prop := s≤4*m+19 ∨ (creditLow m≤s ∧ s≤creditHigh m)
instance (m s : Nat) : Decidable (needsCredit m s) := by unfold needsCredit; infer_instance

def creditOrder (m i : Nat) : Nat := if i<11 then 4*m+9+i else creditLow m+(i-11)

private def paidRow (m s t a b : Nat) (useCredit : Bool) : Bool :=
  if useCredit then
    OddPaidCuts.reflects (2*m+1) (fastCap m) s (minimumDegree m s) t a b
  else decide (fastCap m a+fastCap m b≤fastCap m s)

def row (m s t : Nat) (useCredit : Bool) : Bool :=
  let lo := orderFloor m s
  let hi := (s+t)/2
  (List.range (hi+1-lo)).all fun i=>
    let a := lo+i
    paidRow m s t a (s+t-a) useCredit

def verifyCredit (m : Nat) : Bool :=
  (List.range (26*creditCount m)).all fun i=>row m (creditOrder m (i/26)) (i%26) true

def verifyTail (m : Nat) : Bool :=
  (List.range (4*m-7)).all fun i=>
    let s := 4*m+9+i
    if needsCredit m s then true else row m s 25 false

private theorem row_sound {m s t a b : Nat} {useCredit : Bool}
    (lo : 41≤m) (hi : m≤41) (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t)
    (ok : row m s t useCredit=true) :
    if useCredit then OddPaidCuts.Paid (2*m+1) (ceiling m) s (minimumDegree m s) t a b
    else ceiling m a+ceiling m b≤ceiling m s := by
  let j := orderFloor m s
  have below : a-j∈List.range ((s+t)/2+1-j) := by
    change j≤a at aLower
    exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp ok (a-j) below
  change paidRow m s t (j+(a-j)) (s+t-(j+(a-j))) useCredit=true at entry
  rw [show j+(a-j)=a by change j≤a at aLower;omega,show s+t-a=b by omega] at entry
  have exactCap : fastCap m=ceiling m := funext (fastCap_eq lo hi)
  cases useCredit
  · simp only [Bool.false_eq_true,ite_false] at ⊢
    have roof := of_decide_eq_true (show decide (fastCap m a+fastCap m b≤fastCap m s)=true from entry)
    simpa only [exactCap] using roof
  · simp only [ite_true] at ⊢
    have paid := OddPaidCuts.sound (show
      OddPaidCuts.reflects (2*m+1) (fastCap m) s (minimumDegree m s) t a b=true from entry)
    simpa only [exactCap] using paid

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
  refine ⟨11+(s-creditLow m),by unfold creditCount;omega,?_⟩
  rw [creditOrder,ite_eq_right (by omega)]
  omega

private theorem sorted_check {m s t a b : Nat} (lo : 41≤m) (hi : m≤41)
    (passCredit : verifyCredit m=true) (passTail : verifyTail m=true)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<26)
    (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t) :
    OddPaidCuts.Paid (2*m+1) (ceiling m) s (minimumDegree m s) t a b := by
  by_cases inCase : needsCredit m s
  · obtain ⟨j,valid,same⟩ := index_credit later inCase
    let i := j*26+t
    have inside : i<26*creditCount m := by dsimp only [i];omega
    have div : i/26=j := by dsimp only [i];omega
    have mod : i%26=t := by dsimp only [i];omega
    have ok := List.all_eq_true.mp passCredit i (List.mem_range.mpr inside)
    change row m (creditOrder m (i/26)) (i%26) true=true at ok
    rw [div,mod,same] at ok
    exact row_sound lo hi aLower sorted mass ok
  have inside : s-(4*m+9)∈List.range (4*m-7) := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp passTail (s-(4*m+9)) inside
  change (if needsCredit m (4*m+9+(s-(4*m+9))) then true
    else row m (4*m+9+(s-(4*m+9))) 25 false)=true at ok
  rw [show 4*m+9+(s-(4*m+9))=s by omega,ite_eq_right inCase] at ok
  have sorted' : a≤s+25-a := by omega
  have mass' : a+(s+25-a)=s+25 := by omega
  have roof : ceiling m a+ceiling m (s+25-a)≤ceiling m s :=
    row_sound lo hi aLower sorted' mass' ok
  have enlarging : ceiling m b≤ceiling m (s+25-a) := ceiling_mono m (by omega)
  exact OddPaidCuts.plain ((Nat.add_le_add_left enlarging _).trans roof)

theorem covers {m s t a b : Nat} (lo : 41≤m) (hi : m≤41)
    (passCredit : verifyCredit m=true) (passTail : verifyTail m=true)
    (later : 4*m+9≤s) (top : s≤8*m+1) (few : t<26)
    (aLower : orderFloor m s≤a) (bLower : orderFloor m s≤b) (mass : a+b=s+t) :
    OddPaidCuts.Paid (2*m+1) (ceiling m) s (minimumDegree m s) t a b := by
  by_cases sorted : a≤b
  · exact sorted_check lo hi passCredit passTail later top few aLower sorted mass
  exact (sorted_check lo hi passCredit passTail later top few bLower (by omega : b≤a)
    (by omega : b+a=s+t)).swap

#print axioms covers
end Erdos556External.Odd41LateRows
