module
import all C13Order47TwoLowBudget
import all C13Order47PureNumbers

/-! Christian Hissibini, private. Reflect the exact order-47 two-pentagon
attachment budgets. Only the six frozen boundary profiles can survive. -/
namespace Erdos556External.C13Order47TwoNumbers

open C13Order44PureNumbers (sidesDebt)
open C13Order45PureNumbers (saving)
open C13Order47TwoShoreBudget (auxLoss lowLoss rowCap)
open C13Order47TwoLowBudget (lowCap)
open C13Order47OppositeCharge (debt ready)
open C13OppositeTerminalBudget (rate)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def rowFloor (b p r k : Nat) : Nat :=
  p*(auxLoss b+1)+r*(lowLoss b k-(auxLoss b+1))

def rows (a b d k : Nat) : List Nat :=
  (List.range (a+1)).flatMap (fun p => (List.range (p+1)).filterMap
    (fun r=>if rowFloor b p r k≤d then some (rowCap a p r k) else none))

def rowMax (a b d k : Nat) : Nat := (rows a b d k).foldl max 0

private theorem fold_dominates (xs : List Nat) (start : Nat) :
    start≤xs.foldl max start := by
  induction xs generalizing start with
  | nil => rfl
  | cons x rest ih =>
    exact (Nat.le_max_left start x).trans (ih _)

private theorem fold_member (xs : List Nat) (start x : Nat) (hx : x∈xs) :
    x≤xs.foldl max start := by
  induction xs generalizing start with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst x
      exact (Nat.le_max_right start y).trans (fold_dominates rest _)
    exact ih _ h

theorem row_bound (a b d k p r : Nat) (pp : p≤a) (rr : r≤p) (debt : rowFloor b p r k≤d) :
    rowCap a p r k≤rowMax a b d k := by
  apply fold_member
  apply List.mem_flatMap.mpr
  refine ⟨p,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨r,List.mem_range.mpr (by omega),by simp [debt]⟩

abbrev shores (a b : Nat) : Prop := (a=17 ∧ b=20) ∨ (a=18 ∧ b=19)
abbrev cuts (k : Nat) : Prop := k=0 ∨ k=1 ∨ k=10

def plain (a b d k : Nat) : Nat := a*b-d+10+k
def marked (a b d k p q : Nat) : Nat := plain a b d k+2*(74-saving a b p d-saving b a q d)

private def phase (a b d k : Nat) : Bool :=
  if d≤23 ∨ (k=0 ∧ d≤57) then true else
  if 389≤plain a b d k+144 ∧ 389≤plain a b d k+rowMax a b d k+rowMax b a d k then
    (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
      decide (sidesDebt a b p q≤d → marked a b d k p q<389)))
  else true

private theorem phase_checked : ∀ x : Fin 2,∀ d : Fin 123,([0,1,10] : List Nat).all
    (phase (17+x.val) (20-x.val) d.val)=true := by decide +kernel

theorem phase_one (a b d k p q : Nat)
    (size : shores a b) (cut : cuts k) (dFit : d≤122) (pFit : p≤a) (qFit : q≤b)
    (bill : sidesDebt a b p q≤d) (save : 389≤marked a b d k p q)
    (windows : 389≤plain a b d k+144)
    (rows : 389≤plain a b d k+rowMax a b d k+rowMax b a d k) :
    d≤23 ∨ (k=0 ∧ d≤57) := by
  have aMin : 17≤a := by rcases size with h|h <;> omega
  have aMax : a≤18 := by rcases size with h|h <;> omega
  have shape : b=20-(a-17) := by rcases size with h|h <;> omega
  have test := phase_checked ⟨a-17,by omega⟩ ⟨d,by omega⟩
  have inCut : k∈([0,1,10] : List Nat) := by simpa using cut
  have one := List.all_eq_true.mp test k inCut
  change phase (17+(a-17)) (20-(a-17)) d k=true at one
  rw [show 17+(a-17)=a by omega,←shape] at one
  by_contra dead
  unfold phase at one
  rw [ite_eq_right dead,ite_eq_left ⟨windows,rows⟩] at one
  have atP := List.all_eq_true.mp one p (List.mem_range.mpr (by omega))
  have atQ := List.all_eq_true.mp atP q (List.mem_range.mpr (by omega))
  have impossible := (of_decide_eq_true atQ : _ → _) bill
  omega

private theorem middle_checked : ∀ x : Fin 2,∀ d : Fin 58,∀ p q : Fin 9,
    let a := 17+x.val
    let b := 20-x.val
    23<d.val → debt 7 6 p.val q.val≤d.val →
    ready a b 7 6 (a-p.val) (b-q.val) ∧ plain a b d.val 0+2*rate 37 (a-p.val) (b-q.val)<389 := by
  decide +kernel

theorem middle (a b d p q : Nat) (size : shores a b) (lo : 23<d) (hi : d≤57)
    (paid : debt 7 6 p q≤d) :
    ready a b 7 6 (a-p) (b-q) ∧ plain a b d 0+2*rate 37 (a-p) (b-q)<389 := by
  have aMin : 17≤a := by rcases size with h|h <;> omega
  have aMax : a≤18 := by rcases size with h|h <;> omega
  have shape : b=20-(a-17) := by rcases size with h|h <;> omega
  have caps := max_le_iff.mp (max_le_iff.mp paid).1
  change p*8≤d ∧ q*7≤d at caps
  have test := middle_checked ⟨a-17,by omega⟩ ⟨d,by omega⟩
    ⟨p,by omega⟩ ⟨q,by omega⟩ lo paid
  simpa only [Nat.add_sub_of_le aMin,←shape] using test

private theorem low_checked : ∀ x : Fin 2,∀ d : Fin 24,∀ p q : Fin 4,
    ([0,1,10] : List Nat).all (fun k=>
      let a := 17+x.val
      let b := 20-x.val
      decide ((debt 5 5 p.val q.val≤d.val ∧ 389≤plain a b d.val k+lowCap a b p.val q.val k) →
        d.val≤1 ∧ k≤1))=true := by decide +kernel

theorem boundary (a b d p q k : Nat) (size : shores a b) (cut : cuts k)
    (dFit : d≤23) (paid : debt 5 5 p q≤d)
    (possible : 389≤plain a b d k+lowCap a b p q k) : d≤1 ∧ k≤1 := by
  have aMin : 17≤a := by rcases size with h|h <;> omega
  have aMax : a≤18 := by rcases size with h|h <;> omega
  have shape : b=20-(a-17) := by rcases size with h|h <;> omega
  have caps := max_le_iff.mp (max_le_iff.mp paid).1
  change p*6≤d ∧ q*6≤d at caps
  have test := low_checked ⟨a-17,by omega⟩ ⟨d,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩
  have inCut : k∈([0,1,10] : List Nat) := by simpa using cut
  have one := List.all_eq_true.mp test k inCut
  change decide ((debt 5 5 p q≤d ∧
    389≤plain (17+(a-17)) (20-(a-17)) d k+lowCap (17+(a-17)) (20-(a-17)) p q k) → d≤1 ∧ k≤1)=true at one
  rw [show 17+(a-17)=a by omega,←shape] at one
  exact (of_decide_eq_true one : _ → _) ⟨paid,possible⟩

#print axioms phase_one
#print axioms middle
#print axioms boundary
end Erdos556External.C13Order47TwoNumbers

