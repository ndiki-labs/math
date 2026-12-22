module
import all Odd26Ramp
import all Erdos556External.FiniteBooleanRows
import all OddPaidCuts

namespace Erdos556External.Odd26LateRows

open Odd26Ramp FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def orderFloor (m s : Nat) : Nat := minimumDegree m s+1

private def linkRows : Array Nat := #[24, 24, 24, 20, 20, 21, 20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 21, 20, 20, 20, 20, 21, 21, 21, 20, 20, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 23, 22, 22, 22, 23, 24, 21, 22, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24, 26, 26, 23, 24]

def links (s : Nat) : Nat :=
  if 105≤s ∧ s≤209 then linkRows[s-105]?.getD 26 else 26

theorem links_range (s : Nat) : 20≤links s ∧ links s≤26 := by
  by_cases inside : 105≤s ∧ s≤209
  · have all : ∀ j : Fin 210, 105≤j.val →
        20≤linkRows[j.val-105]?.getD 26 ∧ linkRows[j.val-105]?.getD 26≤26 := by decide +kernel
    rw [links,ite_eq_left inside]
    exact all ⟨s,by omega⟩ inside.1
  simp [links,inside]

def creditHigh : Nat := 195
def creditCount (m : Nat) : Nat := creditHigh-(4*m+4)+1

def needsCredit (_m s : Nat) : Prop := s≤creditHigh
instance (m s : Nat) : Decidable (needsCredit m s) := by unfold needsCredit; infer_instance

def creditOrder (m i : Nat) : Nat := 4*m+4+i

def AtHybrid (s d t a b : Nat) : Prop :=
  d=40 ∧ t=20 ∧ b=103 ∧ ((s=136 ∧ a=53) ∨ (s=137 ∧ a=54) ∨ (s=138 ∧ a=55))

instance (s d t a b : Nat) : Decidable (AtHybrid s d t a b) := by
  unfold AtHybrid
  infer_instance

def Paid (m s d t a b : Nat) : Prop :=
  OddPaidCuts.Paid (2*m+1) (ceiling m) s d t a b ∨ AtHybrid s d t a b ∨ AtHybrid s d t b a

theorem Paid.swap {m s d t a b : Nat} : Paid m s d t a b → Paid m s d t b a := by
  rintro (ordinary|left|right)
  · exact Or.inl ordinary.swap
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

private def paidRow (m s t a b : Nat) (useCredit : Bool) : Bool :=
  if useCredit then
    OddPaidCuts.reflects (2*m+1) (fastCap m) s (minimumDegree m s) t a b ||
      decide (AtHybrid s (minimumDegree m s) t a b)
  else decide (fastCap m a+fastCap m b≤fastCap m s)

def row (m s t : Nat) (useCredit : Bool) : Bool :=
  let lo := orderFloor m s
  let hi := (s+t)/2
  (List.range (hi+1-lo)).all fun i=>
    let a := lo+i
    paidRow m s t a (s+t-a) useCredit

def verifyCredit (m : Nat) : Bool :=
  (List.range (12*creditCount m)).all fun i=>
    let s := creditOrder m (i/12)
    let cut := i%12
    if 14+cut<links s then row m s (14+cut) (decide (cut≠0)) else true

def verifyTail (m : Nat) : Bool :=
  (List.range (4*m-2)).all fun i=>
    let s := 4*m+4+i
    if needsCredit m s then true else row m s (links s-1) false

private theorem row_sound {m s t a b : Nat} {useCredit : Bool}
    (lo : 26≤m) (hi : m≤26) (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t)
    (ok : row m s t useCredit=true) :
    if useCredit then Paid m s (minimumDegree m s) t a b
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
    have sum : (OddPaidCuts.reflects (2*m+1) (fastCap m) s (minimumDegree m s) t a b ||
        decide (AtHybrid s (minimumDegree m s) t a b))=true := entry
    rcases Bool.or_eq_true_iff.mp sum with paid|hybrid
    · exact Or.inl (by simpa only [exactCap] using OddPaidCuts.sound paid)
    exact Or.inr (Or.inl (of_decide_eq_true hybrid))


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

private theorem index_credit {m s : Nat} (later : 4*m+4≤s) (inCase : needsCredit m s) :
    ∃ i, i<creditCount m ∧ creditOrder m i=s := by
  unfold needsCredit at inCase
  refine ⟨s-(4*m+4),by unfold creditCount;omega,?_⟩
  unfold creditOrder
  omega

private theorem lift_plain {m s t a b cap : Nat} (lo : 26≤m) (hi : m≤26)
    (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t)
    (less : t≤cap) (ok : row m s cap false=true) :
    Paid m s (minimumDegree m s) t a b := by
  have sorted' : a≤s+cap-a := by omega
  have mass' : a+(s+cap-a)=s+cap := by omega
  have roof : ceiling m a+ceiling m (s+cap-a)≤ceiling m s :=
    row_sound lo hi aLower sorted' mass' ok
  have enlarging : ceiling m b≤ceiling m (s+cap-a) := ceiling_mono m (by omega)
  exact Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left enlarging _).trans roof))

private theorem sorted_check {m s t a b : Nat} (lo : 26≤m) (hi : m≤26)
    (passCredit : verifyCredit m=true) (passTail : verifyTail m=true)
    (later : 4*m+4≤s) (top : s≤8*m+1) (few : t<links s)
    (aLower : orderFloor m s≤a) (sorted : a≤b) (mass : a+b=s+t) :
    Paid m s (minimumDegree m s) t a b := by
  by_cases inCase : needsCredit m s
  · obtain ⟨j,valid,same⟩ := index_credit later inCase
    have entry (k : Nat) (hk : k<12) (within : 14+k<links s) :
        row m s (14+k) (decide (k≠0))=true := by
      let i := j*12+k
      have inside : i<12*creditCount m := by dsimp only [i];omega
      have div : i/12=j := by dsimp only [i];omega
      have mod : i%12=k := by dsimp only [i];omega
      have ok := List.all_eq_true.mp passCredit i (List.mem_range.mpr inside)
      change (if 14+i%12<links (creditOrder m (i/12)) then
        row m (creditOrder m (i/12)) (14+i%12) (decide (i%12≠0)) else true)=true at ok
      rwa [div,mod,same,ite_eq_left within] at ok
    have limits := links_range s
    by_cases routine : t≤14
    · exact lift_plain lo hi aLower sorted mass routine (entry 0 (by decide) (by omega))
    have ok := entry (t-14) (by omega) (by omega)
    rw [show 14+(t-14)=t by omega, decide_eq_true (by omega : t-14≠0)] at ok
    exact row_sound lo hi aLower sorted mass ok
  have inside : s-(4*m+4)∈List.range (4*m-2) := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp passTail (s-(4*m+4)) inside
  change (if needsCredit m (4*m+4+(s-(4*m+4))) then true
    else row m (4*m+4+(s-(4*m+4))) (links (4*m+4+(s-(4*m+4)))-1) false)=true at ok
  rw [show 4*m+4+(s-(4*m+4))=s by omega,ite_eq_right inCase] at ok
  exact lift_plain lo hi aLower sorted mass (by omega) ok

theorem covers {m s t a b : Nat} (lo : 26≤m) (hi : m≤26)
    (passCredit : verifyCredit m=true) (passTail : verifyTail m=true)
    (later : 4*m+4≤s) (top : s≤8*m+1) (few : t<links s)
    (aLower : orderFloor m s≤a) (bLower : orderFloor m s≤b) (mass : a+b=s+t) :
    Paid m s (minimumDegree m s) t a b := by
  by_cases sorted : a≤b
  · exact sorted_check lo hi passCredit passTail later top few aLower sorted mass
  exact (sorted_check lo hi passCredit passTail later top few bLower (by omega : b≤a)
    (by omega : b+a=s+t)).swap

#print axioms covers
end Erdos556External.Odd26LateRows
