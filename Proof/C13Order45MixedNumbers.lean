module
import all C13WideMixedBudget

/-! Christian Hissibini, private. Reflect the mixed terminal cut bounds
for order 45, using the stronger packing on its pentagon prefix. -/
namespace Erdos556External.C13Order45MixedNumbers

open C13TerminalCutNumbers C13TerminalChain
open C13Order44PureNumbers (gain sidesDebt)
open C13WideSuffixBudget (reducedCut)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pentagons (f : Frame) : Nat := f.removed.count 5
def tail (f : Frame) : List Nat := f.removed.drop (pentagons f)
abbrev pureRims (f : Frame) : Prop := f.removed=List.replicate f.removed.length 5
abbrev mix (f : Frame) : Prop :=
  f.removed=List.replicate (pentagons f) 5++tail f ∧ (tail f).all (fun k=>decide (k≤11))=true

def packing (f : Frame) : Nat := C13WideMixedBudget.packing (pentagons f) (tail f)
def plain (f : Frame) (a b : Nat) : Nat := a*b+packing f+2*f.left*f.removed.length
def useful (f : Frame) (a b p q : Nat) : Nat :=
  a*b-sidesDebt a b p q+packing f+
    f.removed.length*(2*f.left-gain (a-p)-gain (b-q))

private def row (f : Frame) (a b : Nat) : Bool :=
  if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b ∧ 382≤plain f a b then
    decide (4≤a) && (List.range (a+1)).all (fun p=>
      (List.range (b+1)).all (fun q=>
        decide (sidesDebt a b p q≤a*b-f.edges → useful f a b p q<382)))
  else true

private def audit (f : Frame) : Bool :=
  decide (f.removed.length≤9) &&
    (if pureRims f then true else decide (mix f) &&
      (List.range 21).all (fun a=>row f a (f.left-a)))

private theorem checked : (reachable 9 (origin 45 5)).all audit=true := by decide +kernel

theorem depth (f : Frame) (seen : f∈reachable 9 (origin 45 5)) : f.removed.length≤9 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked f seen)).1

private theorem mixed_row (f : Frame) (seen : f∈reachable 9 (origin 45 5)) (mixed : ¬pureRims f) :
    decide (mix f)=true ∧ (List.range 21).all (fun a=>row f a (f.left-a))=true := by
  have found := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked f seen)).2
  change (if pureRims f then true else decide (mix f) &&
    (List.range 21).all (fun a=>row f a (f.left-a)))=true at found
  rw [ite_eq_right mixed] at found
  exact Bool.and_eq_true_iff.mp found

theorem shape (f : Frame) (seen : f∈reachable 9 (origin 45 5)) (mixed : ¬pureRims f) : mix f :=
  of_decide_eq_true (mixed_row f seen mixed).1

theorem terminal (f : Frame) (seen : f∈reachable 9 (origin 45 5)) (mixed : ¬pureRims f)
    (a b : Nat) (sizes : a+b=f.left) (ordered : a≤b) (small : b≤20) (bound : f.edges≤a*b)
    (necessary : 382≤plain f a b) :
    4≤a ∧ ∀ p q,p≤a → q≤b → sidesDebt a b p q≤a*b-f.edges → useful f a b p q<382 := by
  have line := List.all_eq_true.mp (mixed_row f seen mixed).2 a (List.mem_range.mpr (by omega))
  rw [show f.left-a=b by omega] at line
  unfold row at line
  rw [ite_eq_left ⟨sizes,ordered,small,bound,necessary⟩] at line
  obtain ⟨shows,arithmetic⟩ := Bool.and_eq_true_iff.mp line
  refine ⟨of_decide_eq_true shows,?_⟩
  intro p q pOK qOK paid
  have source := List.all_eq_true.mp arithmetic p (List.mem_range.mpr (by omega))
  have item := List.all_eq_true.mp source q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true item : _→_) paid

#print axioms depth
#print axioms shape
#print axioms terminal
end Erdos556External.C13Order45MixedNumbers
