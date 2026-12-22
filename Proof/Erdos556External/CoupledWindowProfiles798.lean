module
import all Erdos556External.UniformOddTail

/-! Private numeric support for ActualIteratedWindows798.recruit.
Christian Hissibini. Source r85 BLOC2-SEUIL-798, exact W_k and three
F/U rounds. The old sufficient3m<=5M+5 is NOT used (false on25indices).
Only the source forest/singleton/absent-seed conditions are selected.
No graph, path, window family or Ramsey conclusion is proved here.
-/
namespace Erdos556External.CoupledWindowProfiles798
open Erdos556 ReserveWindow798
set_option autoImplicit false

def L (m : Nat) := LargeCliqueProfile798.sideLower m
def q (m n : Nat) := TailVariableWindows.q m n
def sourceW (m n k : Nat) := min (q m n) (2*k)-k
def firstOrder (m : Nat) := q m (freeOrder m)
def b (m : Nat) := firstOrder m-gap m

def redInput (m previous : Nat) := L m-(witnessOrder m-3-previous)
def greenInput (m previous : Nat) := L m-(witnessOrder m-5-previous)
def redCount (m previous : Nat) := q m (redInput m previous)-(gap m+4)
def greenCount (m previous : Nat) := q m (greenInput m previous)-(gap m+8)

def stage (m : Nat) : Nat → Nat × Nat
  | 0 => let red := redCount m (b m);(red,greenCount m red)
  | i+1 => let red := redCount m (stage m i).2;(red,greenCount m red)

def previous (m i : Nat) := if i=0 then b m else (stage m (i-1)).2
def margin (m : Nat) := min (stage m 2).1 (stage m 2).2
def number (m : Nat) := (margin m-17)/4

def CallValid (m n k : Nat) : Prop :=
  5*m+4≤2*n ∧ n≤3*m+1 ∧ k<q m n ∧ q m n≤2*k
instance (m n k : Nat) : Decidable (CallValid m n k) := inferInstanceAs (Decidable (_ ∧ _))

def RowValid (m i : Nat) : Prop :=
  CallValid m (redInput m (previous m i)) (gap m+4) ∧
  CallValid m (greenInput m (stage m i).1) (gap m+8) ∧
  witnessOrder m-3≤2*previous m i ∧ witnessOrder m-5≤2*(stage m i).1
instance (m i : Nat) : Decidable (RowValid m i) := inferInstanceAs (Decidable (_ ∧ _))

def Valid (m : Nat) : Prop :=
  9≤witnessOrder m ∧ CallValid m (freeOrder m) (gap m) ∧ 4≤b m ∧
  (∀ i : Fin 3,RowValid m i.val) ∧
  witnessOrder m-5≤(stage m 2).1 ∧ witnessOrder m-3≤(stage m 2).2 ∧
  0<number m ∧ 4*number m+17≤margin m ∧ gap m+11≤6*number m ∧
  (gap m+16)/6+1≤witnessOrder m-6 ∧
  max (m+1) (gap m+13)≤2*margin m ∧
  gap m+11≤L m-(9*m+4)/5
instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem profiles_check : ∀ i : Fin 525,Valid (798+i.val) := by decide

theorem valid_profile {m : Nat} (lower : 798≤m) (upper : m≤1322) : Valid m := by
  have actual := profiles_check ⟨m-798,by omega⟩
  have same : 798+(m-798)=m := by omega
  rw [same] at actual
  exact actual

/-- This is the source formula because the active domains have n>=2m;
Nat subtraction represents the final max(0,...) exactly. -/
theorem source_count {m n k : Nat} (bounded : q m n≤2*k) :
    sourceW m n k=q m n-k := by
  unfold sourceW
  rw [Nat.min_eq_left bounded]

/-- The weaker stock used by the finite windows, rather than the stronger
8m+1<=3n stock of the old uniform-tail caller. Path order counts VERTICES. -/
theorem q_domain {m n : Nat} (large : 12≤m) (lower : 5*m+4≤2*n) (upper : n≤3*m+1) :
    14≤q m n ∧ m+2≤q m n ∧ q m n≤2*m+1 ∧
      max (2*q m n-1) (2*m+q m n/2)≤n := by
  unfold q TailVariableWindows.q
  omega

#check valid_profile
#print axioms valid_profile
#check source_count
#print axioms source_count
#check q_domain
#print axioms q_domain
end Erdos556External.CoupledWindowProfiles798
