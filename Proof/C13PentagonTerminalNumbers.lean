module
import all C13TerminalCutNumbers
import all C13TerminalChain

/-! Christian Hissibini, private. The reflected cut calculation for the
two pentagon cases at orders 41 and 42. A surviving scalar profile
requires attachments on both retained shores and at most ten missing
edges between those shores. -/
namespace Erdos556External.C13PentagonTerminalNumbers

open C13TerminalCutNumbers
open C13TerminalChain (origin)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev Valid (f : Frame) (a b p q : Nat) : Prop :=
  a-p+stableNeed f.removed≤20 ∧ b-q+stableNeed f.removed≤20 ∧ twoDebts f a b p q≤a*b-f.edges

def sideSlack (a p : Nat) : Nat := a-p+(if a-p=1 then 1 else 0)

abbrev Residual (n : Nat) (f : Frame) (a b p q : Nat) : Prop :=
  f.removed.length=1 ∧
    totalCap f a b p q-sideSlack a p<floorAt n ∧
    totalCap f a b p q-sideSlack b q<floorAt n ∧
    17≤a-p ∧ 17≤b-q ∧ p≤1 ∧ q≤2 ∧ totalCap f a b p q≤floorAt n+10

private def auditFrame (f : Frame) (n : Nat) : Bool :=
  (List.range 21).all (fun a=>
    let b := f.left-a
    if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b then
      sideCheck f a b && (List.range (a+1)).all (fun p=>
        (List.range (b+1)).all (fun q=>
          decide (¬Valid f a b p q ∨ totalCap f a b p q<floorAt n ∨ Residual n f a b p q)))
    else true)

private def audits (n : Nat) : Bool :=
  (reachable 5 (origin n 5)).all (fun f=>auditFrame f n) &&
    (reachable 6 (origin n 5)).all (fun f=>decide (f.removed.length≤5))

private theorem check41 : audits 41=true := by decide +kernel
private theorem check42 : audits 42=true := by decide +kernel

private theorem across (n : Nat) (domain : n=41 ∨ n=42) : audits n=true := by
  rcases domain with rfl|rfl
  · exact check41
  exact check42

theorem depth (n : Nat) (domain : n=41 ∨ n=42) (f : Frame)
    (seen : f∈reachable 6 (origin n 5)) : f.removed.length≤5 := by
  have checked := (Bool.and_eq_true_iff.mp (across n domain)).2
  exact of_decide_eq_true (List.all_eq_true.mp checked f seen)

theorem classify (n : Nat) (domain : n=41 ∨ n=42) (f : Frame)
    (seen : f∈reachable 5 (origin n 5))
    (a b : Nat) (sizes : a+b=f.left) (ordered : a≤b) (small : b≤20) (dense : f.edges≤a*b) :
    sideCheck f a b=true ∧
      ∀ p q,p≤a → q≤b → Valid f a b p q →
        totalCap f a b p q<floorAt n ∨ Residual n f a b p q := by
  have checked := (Bool.and_eq_true_iff.mp (across n domain)).1
  have elected := List.all_eq_true.mp checked f seen
  have aOK : a∈List.range 21 := List.mem_range.mpr (by omega)
  have bDef : f.left-a=b := by omega
  have verify := List.all_eq_true.mp elected a aOK
  rw [bDef,ite_eq_left ⟨sizes,ordered,small,dense⟩] at verify
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp verify
  refine ⟨first,?_⟩
  intro p q pOK qOK valid
  have line := List.all_eq_true.mp rest p (List.mem_range.mpr (by omega))
  have use := List.all_eq_true.mp line q (List.mem_range.mpr (by omega))
  have tested : ¬Valid f a b p q ∨ totalCap f a b p q<floorAt n ∨ Residual n f a b p q :=
    of_decide_eq_true use
  exact tested.resolve_left (fun invalid=>invalid valid)

set_option pp.fullNames true in
#check @classify
#print axioms classify
#print axioms depth

end Erdos556External.C13PentagonTerminalNumbers
