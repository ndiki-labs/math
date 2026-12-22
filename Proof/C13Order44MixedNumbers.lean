module
import all C13MixedPentagonBudget

/-! Christian Hissibini, private. The reflected order-44 terminal profiles
use precisely the sharper packing bound on the actual mixed chain. -/
namespace Erdos556External.C13Order44MixedNumbers

open C13TerminalCutNumbers C13TerminalChain
open C13MixedPentagonBudget (mixedPack)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pentagons (f : Frame) : Nat := f.removed.count 5
def last (f : Frame) : Nat := f.removed.getLastD 0
abbrev pureRims (f : Frame) : Prop := f.removed=List.replicate f.removed.length 5
abbrev mix (f : Frame) : Prop :=
  1≤pentagons f ∧ last f≤11 ∧ f.removed=List.replicate (pentagons f) 5++[last f]

def packing (f : Frame) : Nat := mixedPack (pentagons f) (last f)
def effective (f : Frame) : Frame :=
  { f with edges := max f.edges (377-packing f-2*f.left*f.removed.length) }

def marked (f : Frame) (a b p q : Nat) : Nat :=
  a*b-twoDebts (effective f) a b p q+packing f+
    f.removed.length*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))

private def auditSide (f : Frame) (a b : Nat) : Bool :=
  if a+b=f.left ∧ a≤b ∧ b≤20 ∧ (effective f).edges≤a*b then
    sideCheck (effective f) a b &&
      (List.range (a+1)).all (fun p=>
        (List.range (b+1)).all (fun q=>decide (
          ¬C13PentagonTerminalNumbers.Valid (effective f) a b p q ∨ marked f a b p q<377)))
  else true

private def audit (f : Frame) : Bool :=
  decide (f.removed.length≤8) &&
    (if pureRims f then true else decide (mix f) &&
      (List.range 21).all (fun a=>auditSide f a (f.left-a)))

private theorem checked : (reachable 8 (origin 44 5)).all audit=true := by decide +kernel

theorem depth (f : Frame) (seen : f∈reachable 8 (origin 44 5)) : f.removed.length≤8 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked f seen)).1

private theorem mixed_row (f : Frame) (seen : f∈reachable 8 (origin 44 5)) (mixed : ¬pureRims f) :
    decide (mix f)=true ∧ (List.range 21).all (fun a=>auditSide f a (f.left-a))=true := by
  have row := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked f seen)).2
  change (if pureRims f then true else decide (mix f) &&
    (List.range 21).all (fun a=>auditSide f a (f.left-a)))=true at row
  rw [ite_eq_right mixed] at row
  exact Bool.and_eq_true_iff.mp row

theorem classification (f : Frame) (seen : f∈reachable 8 (origin 44 5)) :
    pureRims f ∨ mix f := by
  by_cases pure : pureRims f
  · exact .inl pure
  exact .inr (of_decide_eq_true (mixed_row f seen pure).1)

theorem terminal (f : Frame) (seen : f∈reachable 8 (origin 44 5)) (mixed : ¬pureRims f)
    (a b : Nat) (sizes : a+b=f.left) (ordered : a≤b) (small : b≤20) (bound : (effective f).edges≤a*b) :
    sideCheck (effective f) a b=true ∧
      ∀ p q,p≤a → q≤b → C13PentagonTerminalNumbers.Valid (effective f) a b p q → marked f a b p q<377 := by
  have line := List.all_eq_true.mp (mixed_row f seen mixed).2 a (List.mem_range.mpr (by omega))
  rw [show f.left-a=b by omega] at line
  unfold auditSide at line
  rw [ite_eq_left ⟨sizes,ordered,small,bound⟩] at line
  obtain ⟨routes,arithmetic⟩ := Bool.and_eq_true_iff.mp line
  refine ⟨routes,?_⟩
  intro p q pOK qOK valid
  have row := List.all_eq_true.mp arithmetic p (List.mem_range.mpr (by omega))
  have item := List.all_eq_true.mp row q (List.mem_range.mpr (by omega))
  have check : ¬C13PentagonTerminalNumbers.Valid (effective f) a b p q ∨ marked f a b p q<377 :=
    of_decide_eq_true item
  exact check.resolve_left (fun absent=>absent valid)

#print axioms depth
#print axioms classification
#print axioms terminal
end Erdos556External.C13Order44MixedNumbers
