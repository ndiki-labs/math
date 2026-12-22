module
import all C13Order47Chain
import all C13Order47MixedLedger

/-! Christian Hissibini, private. Check the endpoint of the first
order-47 reduction. A terminal counterexample has only pentagons
or exactly one pentagon followed by one heptagon. -/
namespace Erdos556External.C13Order47ProfileNumbers

open C13TerminalCutNumbers C13TerminalChain
open C13Order44PureNumbers (sidesDebt)
open C13Order45PureNumbers (saving)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def plain (f : Frame) (a b : Nat) : Nat :=
  a*b+C13Order47MixedLedger.packing (C13Order46Numbers.pentagons f) (C13Order46Numbers.tail f)
    +f.removed.length*(2*f.left)

def marked (f : Frame) (a b p q d : Nat) : Nat :=
  a*b-d+C13Order47MixedLedger.packing (C13Order46Numbers.pentagons f) (C13Order46Numbers.tail f)
    +f.removed.length*(2*f.left-saving a b p d-saving b a q d)

abbrev Pure (f : Frame) : Prop :=
  f.removed=List.replicate f.removed.length 5 ∧ 2≤f.removed.length ∧ f.removed.length≤6

abbrev Mixed (f : Frame) (a b d : Nat) : Prop :=
  f.removed=[5,7] ∧ a+b=35 ∧ 15≤a ∧ 18≤b ∧ d≤23

private def line (f : Frame) (a b : Nat) : Bool :=
  if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b ∧ 389≤plain f a b then
    decide (4≤a ∧ C13Order46Numbers.short f) &&
      (List.range (a+1)).all (fun p => (List.range (b+1)).all (fun q =>
        let lo := sidesDebt a b p q
        let hi := min (a*b-f.edges) (plain f a b-389)
        (List.range (hi+1-lo)).all (fun j =>
          let d := j+lo
          decide (389≤marked f a b p q d → Pure f ∨ Mixed f a b d))))
  else true

private def frame (f : Frame) : Bool :=
  decide (C13Order46Numbers.shape f) &&
    (if 2≤f.removed.length then (List.range 21).all (fun a => line f a (f.left-a)) else true)

private def frames : List Frame := (reachable 9 (origin 47 5)).eraseDups

private theorem verified : frames.all frame=true := by decide +kernel

private theorem verified_frame (f : Frame) (seen : f∈reachable 9 (origin 47 5)) : frame f=true :=
  List.all_eq_true.mp verified f (List.mem_eraseDups.mpr seen)

theorem shape (f : Frame) (seen : f∈reachable 9 (origin 47 5)) : C13Order46Numbers.shape f :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (verified_frame f seen)).1

theorem terminal (f : Frame) (seen : f∈reachable 9 (origin 47 5)) (count : 2≤f.removed.length)
    (a b : Nat) (sizes : a+b=f.left) (order : a≤b) (small : b≤20) (bound : f.edges≤a*b)
    (necessary : 389≤plain f a b) :
    (4≤a ∧ C13Order46Numbers.short f) ∧ ∀ p q d,p≤a → q≤b → sidesDebt a b p q≤d →
      d≤a*b-f.edges → d+389≤plain f a b →
      389≤marked f a b p q d → Pure f ∨ Mixed f a b d := by
  have rows := (Bool.and_eq_true_iff.mp (verified_frame f seen)).2
  change (if 2≤f.removed.length then (List.range 21).all (fun a=>line f a (f.left-a)) else true)=true at rows
  rw [ite_eq_left count] at rows
  have row := List.all_eq_true.mp rows a (List.mem_range.mpr (by omega))
  rw [show f.left-a=b by omega] at row
  unfold line at row
  rw [ite_eq_left ⟨sizes,order,small,bound,necessary⟩] at row
  obtain ⟨ready,arithmetic⟩ := Bool.and_eq_true_iff.mp row
  refine ⟨of_decide_eq_true ready,?_⟩
  intro p q d pOK qOK lo led coarse paid
  have source := List.all_eq_true.mp arithmetic p (List.mem_range.mpr (by omega))
  have item := List.all_eq_true.mp source q (List.mem_range.mpr (by omega))
  have hi : d≤min (a*b-f.edges) (plain f a b-389) := le_min led (by omega)
  have entry := List.all_eq_true.mp item (d-sidesDebt a b p q) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at entry
  exact (of_decide_eq_true entry : _ → _) paid

#print axioms terminal
end Erdos556External.C13Order47ProfileNumbers
