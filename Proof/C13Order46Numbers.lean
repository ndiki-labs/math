module
import all C13OppositeTerminalBudget
import all C13Order45PureNumbers

/-! Christian Hissibini, private. Reflect the actual terminal cut bounds at
order 46. The terminal cases are two pentagons or a pentagon and a heptagon. -/
namespace Erdos556External.C13Order46Numbers

open C13TerminalCutNumbers C13TerminalChain
open C13Order44PureNumbers (sidesDebt)
open C13Order45PureNumbers (saving)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pentagons (f : Frame) : Nat := f.removed.count 5
def tail (f : Frame) : List Nat := f.removed.drop (pentagons f)
def packing (f : Frame) : Nat := C13HeavyMixedBudget.packing (pentagons f) (tail f)
def plain (f : Frame) (a b : Nat) : Nat := a*b+packing f+f.removed.length*(2*f.left)
def marked (f : Frame) (a b p q d : Nat) : Nat :=
  a*b-d+packing f+f.removed.length*(2*f.left-saving a b p d-saving b a q d)
def windows (f : Frame) (a b d : Nat) : Nat :=
  a*b-d+packing f+f.removed.length*(2*f.left)-2*pentagons f
abbrev first (f : Frame) (a b d : Nat) : Prop :=
  f.removed=[5,5] ∧ a+b=36 ∧ 16≤a ∧ a≤18 ∧ d≤67
abbrev second (f : Frame) (a b d : Nat) : Prop :=
  f.removed=[5,7] ∧ a+b=34 ∧ 16≤a ∧ 17≤b ∧ d≤1
abbrev shape (f : Frame) : Prop :=
  f.removed=List.replicate (pentagons f) 5++tail f
abbrev short (f : Frame) : Prop := (tail f).all (fun k=>decide (k≤11))=true

private def tests (f : Frame) (a b p q d : Nat) : Bool :=
  decide ((386≤marked f a b p q d ∧ (4*f.left<a*b-d → 386≤windows f a b d)) →
    first f a b d ∨ second f a b d)

private def row (f : Frame) (a b : Nat) : Bool :=
  if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b ∧ 386≤plain f a b then
    decide (4≤a ∧ short f) &&
      (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
        let lo:=sidesDebt a b p q
        let hi:=min (a*b-f.edges) (plain f a b-386)
        (List.range (hi+1-lo)).all (fun j=>tests f a b p q (j+lo))))
  else true

private def audit (f : Frame) : Bool :=
  decide (f.removed.length≤9 ∧ shape f) &&
    (if 2≤f.removed.length then (List.range 21).all (fun a=>row f a (f.left-a)) else true)

deriving instance DecidableEq for Frame

private def frames : List Frame := (reachable 9 (origin 46 5)).eraseDups

private theorem checked : frames.all audit=true := by decide +kernel

private theorem checked_frame (f : Frame) (seen : f∈reachable 9 (origin 46 5)) : audit f=true :=
  List.all_eq_true.mp checked f (List.mem_eraseDups.mpr seen)

theorem depth_shape (f : Frame) (seen : f∈reachable 9 (origin 46 5)) :
    f.removed.length≤9 ∧ shape f :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (checked_frame f seen)).1

theorem terminal (f : Frame) (seen : f∈reachable 9 (origin 46 5)) (count : 2≤f.removed.length)
    (a b : Nat) (sizes : a+b=f.left) (order : a≤b) (small : b≤20) (bound : f.edges≤a*b)
    (necessary : 386≤plain f a b) :
    (4≤a ∧ short f) ∧ ∀ p q d,p≤a → q≤b → sidesDebt a b p q≤d →
      d≤a*b-f.edges → d+386≤plain f a b →
      386≤marked f a b p q d → (4*f.left<a*b-d → 386≤windows f a b d) →
      first f a b d ∨ second f a b d := by
  have rows := (Bool.and_eq_true_iff.mp (checked_frame f seen)).2
  change (if 2≤f.removed.length then (List.range 21).all (fun a=>row f a (f.left-a)) else true)=true at rows
  rw [ite_eq_left count] at rows
  have line := List.all_eq_true.mp rows a (List.mem_range.mpr (by omega))
  rw [show f.left-a=b by omega] at line
  unfold row at line
  rw [ite_eq_left ⟨sizes,order,small,bound,necessary⟩] at line
  obtain ⟨shows,arithmetic⟩ := Bool.and_eq_true_iff.mp line
  refine ⟨of_decide_eq_true shows,?_⟩
  intro p q d pOK qOK lo led coarse markedBound windowBound
  have source := List.all_eq_true.mp arithmetic p (List.mem_range.mpr (by omega))
  have item := List.all_eq_true.mp source q (List.mem_range.mpr (by omega))
  have hi : d≤min (a*b-f.edges) (plain f a b-386) := le_min led (by omega)
  have entry := List.all_eq_true.mp item (d-sidesDebt a b p q) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at entry
  exact (of_decide_eq_true entry : _ → _) ⟨markedBound,windowBound⟩

def debt6 (p q : Nat) : Nat := max (max (6*p) (6*q)) (6*p+6*q-p*q)

private def twoTable : Bool :=
  (List.range 19).all (fun a=>let b:=36-a
    if 16≤a then (List.range 12).all (fun p=>(List.range 12).all (fun q=>
      decide (debt6 p q≤67 →
        a*b-debt6 p q+20+2*C13OppositeTerminalBudget.rate 36 (a-p) (b-q)<386))) else true)

private theorem twoChecked : twoTable=true := by decide +kernel

theorem two_final (a b p q : Nat) (size : a+b=36) (left : 16≤a) (right : a≤18)
    (d : debt6 p q≤67) :
    a*b-debt6 p q+20+2*C13OppositeTerminalBudget.rate 36 (a-p) (b-q)<386 := by
  have individual := max_le_iff.mp (max_le_iff.mp d).1
  have row := List.all_eq_true.mp twoChecked a (List.mem_range.mpr (by omega))
  rw [show 36-a=b by omega,ite_eq_left left] at row
  have pRow := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
  have qRow := List.all_eq_true.mp pRow q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true qRow : _ → _) d

theorem mixed_final (a b : Nat) (size : a+b=34) (order : a≤b) (small : b≤20) :
    a*b+26+2*C13OppositeTerminalBudget.rate 34 a b<386 := by
  have h : ∀ a b : Fin 21, a.val+b.val=34 → a.val≤b.val →
      a.val*b.val+26+2*C13OppositeTerminalBudget.rate 34 a.val b.val<386 := by decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ size order

#print axioms terminal
#print axioms two_final
#print axioms mixed_final
end Erdos556External.C13Order46Numbers
