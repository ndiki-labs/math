module
import all Erdos556External.SourceParityAttachments798

/-! Private #556, Christian Hissibini.
Exact integer budgets for the large-clique argument of r85
IMPAIRS-SEPARATIONS-ET-CHEMINS.md, specialized to the already recruited
cleaned-side and J bounds of IMPAIRS-BLOC2-SEUIL-798.md. Only integers are
reflected here; all reservoirs and cycles are constructed separately.
-/
namespace Erdos556External.LargeCliqueProfile798

open Erdos556 ReserveWindow798 SourceParityAttachments798

def sideLower (m : Nat) := m+rootCandidate m-1
def maxMissing (m : Nat) := 2*m+1-cliqueCeiling m
def dOrder (m : Nat) := min m (sideLower m-2*m)
def wOrder (m : Nat) := min m (2*witnessOrder m-maxMissing m)
def gapOrder (m : Nat) := 2*m+1-dOrder m-wOrder m

def Valid (m : Nat) : Prop :=
  2 ≤ m ∧ 0 < maxMissing m ∧ 0 < gapOrder m ∧
  gapOrder m+1 ≤ dOrder m ∧ 2*gapOrder m+1 ≤ wOrder m ∧
  wOrder m ≤ m ∧ dOrder m ≤ m ∧
  dOrder m+wOrder m+gapOrder m=2*m+1 ∧
  2*m+gapOrder m ≤ sideLower m ∧ m+1 ≤ dOrder m+wOrder m ∧
  dOrder m+2*m ≤ sideLower m ∧ wOrder m+maxMissing m ≤ 2*witnessOrder m

instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (_ ∧ _))

def profile (m : Nat) : Bool := decide (Valid m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem profiles_check : ∀ i : Fin 525,profile (798+i.val)=true := by decide

theorem valid_profile {m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322) : Valid m := by
  have check := profiles_check ⟨m-798,by omega⟩
  have same : 798+(m-798)=m := by omega
  rw [same] at check
  exact of_decide_eq_true check

theorem parameters {m q : Nat} (large : cliqueCeiling m ≤ q) (small : q ≤ 2*m) :
    0 < 2*m+1-q ∧ 2*m+1-q ≤ maxMissing m ∧
      2*(2*m+1-q) ≤ q ∧ m+2*(2*(2*m+1-q)-1) ≤ q := by
  unfold cliqueCeiling at large
  unfold maxMissing cliqueCeiling
  omega

#check valid_profile
#print axioms valid_profile
#check parameters
#print axioms parameters

end Erdos556External.LargeCliqueProfile798
