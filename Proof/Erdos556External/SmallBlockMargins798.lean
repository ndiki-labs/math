module
import all Erdos556External.SourceParityAttachments798

/-! Private #556, Christian Hissibini.
Conservative absorption budgets for the already checked798--1322 source
profile. Choose d=floor(m/10), rather than claiming to replay the source
optimizer d_*. These stronger-than-needed fixed budgets suffice here.
This arithmetic certificate supplies no graph, path or frame premise.
-/
namespace Erdos556External.SmallBlockMargins798

open Erdos556 ReserveWindow798 SourceParityAttachments798

def marginsB (m : Nat) : Bool := decide
  (cliqueCeiling m+694 ≤ minimumOrder m+134 ∧
    2000*(m+111+3*(m/10))+740*m+610000 < 1000*(2*(minimumOrder m+134)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem margins_check : (List.range 525).all (fun i => marginsB (798+i))=true := by decide

theorem margins (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322) :
    cliqueCeiling m+694 ≤ minimumOrder m+134 ∧
      2000*(m+111+3*(m/10))+740*m+610000 < 1000*(2*(minimumOrder m+134)) := by
  have checked := (List.all_eq_true.mp margins_check) (m-798) (List.mem_range.mpr (by omega))
  have exactMargin := of_decide_eq_true checked
  simpa only [marginsB,show 798+(m-798)=m by omega] using exactMargin

theorem pruning_margin (m total : Nat) (upper : total ≤ 6*m+2) : total < 61*(m/10+1) := by omega

#check margins_check
#print axioms margins_check
#check margins
#print axioms margins
#check pruning_margin
#print axioms pruning_margin

end Erdos556External.SmallBlockMargins798
