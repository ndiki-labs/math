module
import all C13PentagonTerminalContacts
import all C13SecondOddRim

/-! Christian Hissibini, private. The exhaustive order-43 scalar budget
uses the genuine pentagon coupling whenever all removed rims are pentagons. -/
namespace Erdos556External.C13Order43Numbers

open C13TerminalCutNumbers C13TerminalChain
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def purePentagons (f : Frame) : Prop :=
  f.removed=List.replicate f.removed.length 5

def packing (f : Frame) : Nat :=
  if f.removed=List.replicate f.removed.length 5 then
    let t := f.removed.length
    5*t+9*(t*(t-1)/2)+t/2
  else f.removed.sum+crossCycles f.removed

def effective (f : Frame) : Frame :=
  { f with edges := max f.edges (floorAt 43-packing f-2*f.left*f.removed.length) }

def coarse (f : Frame) (a b : Nat) : Nat :=
  a*b+packing f+2*f.left*f.removed.length

def marked (f : Frame) (a b p q : Nat) : Nat :=
  a*b-twoDebts f a b p q+packing f+
    f.removed.length*(a+b+p+q+(if a-p=1 then 1 else 0)+(if b-q=1 then 1 else 0))

private def auditSide (f : Frame) (a b : Nat) : Bool :=
  if 2≤f.removed.length ∧ a+b=f.left ∧ a≤b ∧ b≤20 ∧ (effective f).edges≤a*b then
    decide (coarse f a b<floorAt 43) ||
    (sideCheck (effective f) a b &&
      (List.range (a+1)).all (fun p=>
        (List.range (b+1)).all (fun q=>decide (
          ¬C13PentagonTerminalNumbers.Valid (effective f) a b p q ∨ marked f a b p q<floorAt 43))))
  else true

private def verified : Bool :=
  (reachable 8 (origin 43 5)).all (fun f=>
    (List.range 21).all (fun a=>auditSide f a (f.left-a))) &&
  (reachable 8 (origin 43 5)).all (fun f=>decide (f.removed.length≤8))

private theorem checked : verified=true := by decide +kernel

theorem depth (f : Frame) (seen : f∈reachable 8 (origin 43 5)) : f.removed.length≤8 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 f seen)

theorem terminal (f : Frame) (seen : f∈reachable 8 (origin 43 5))
    (count : 2≤f.removed.length) (a b : Nat)
    (sizes : a+b=f.left) (ordered : a≤b) (small : b≤20) (bound : (effective f).edges≤a*b) :
    coarse f a b<floorAt 43 ∨ (sideCheck (effective f) a b=true ∧
      ∀ p q,p≤a → q≤b → C13PentagonTerminalNumbers.Valid (effective f) a b p q →
        marked f a b p q<floorAt 43) := by
  have once := (Bool.and_eq_true_iff.mp checked).1
  have h := List.all_eq_true.mp once f seen
  have aOK : a∈List.range 21 := List.mem_range.mpr (by omega)
  have line := List.all_eq_true.mp h a aOK
  rw [show f.left-a=b by omega] at line
  unfold auditSide at line
  rw [ite_eq_left ⟨count,sizes,ordered,small,bound⟩] at line
  rcases Bool.or_eq_true_iff.mp line with direct | available
  · exact .inl (of_decide_eq_true direct)
  obtain ⟨routes,arithmetic⟩ := Bool.and_eq_true_iff.mp available
  refine .inr ⟨routes,?_⟩
  intro p q pOK qOK valid
  have row := List.all_eq_true.mp arithmetic p (List.mem_range.mpr (by omega))
  have item := List.all_eq_true.mp row q (List.mem_range.mpr (by omega))
  have decision : ¬C13PentagonTerminalNumbers.Valid (effective f) a b p q ∨ marked f a b p q<floorAt 43 :=
    of_decide_eq_true item
  exact decision.resolve_left (fun absent=>absent valid)

set_option pp.fullNames true in
#check @terminal
#print axioms terminal
#print axioms depth

end Erdos556External.C13Order43Numbers
