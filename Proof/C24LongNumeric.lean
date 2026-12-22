module
import all C28LongRuleMono
import all C24LongTree

namespace Erdos556External.C24LongNumeric
open C28LongRuleData C24LongTree
open C28ChordBounds (chord)
set_option autoImplicit false
universe u

theorem numbers_at_min {q possible minimumP surplus : Nat} (R : Rule q)
    (roof : q≤9) (upperSurplus : surplus≤13) (basePositive : 1≤R.base)
    (checked : C24LongProof.numeric R surplus minimumP (R.basicPCap minimumP)
      (chord possible)=true) :
    Numbers q minimumP surplus possible R := by
  intro p lower
  have upper := p.isLt
  have fixed := of_decide_eq_true checked
  apply decide_eq_true
  refine ⟨fixed.1,?_⟩
  let k := p.val-minimumP
  let before := minimumP+(R.finish-R.start)+1
  let after := p.val+(R.finish-R.start)+1
  have rank : before≤after := by dsimp [before,after];omega
  have shrink : before/(R.count+1)≤after/(R.count+1) := Nat.div_le_div_right rank
  have beforeFits : before/(R.count+1)≤before := Nat.div_le_self _ _
  have pBound : R.basicPCap p.val≤R.basicPCap minimumP+k := by
    change after-after/(R.count+1)≤before-before/(R.count+1)+k
    have diff : after=before+k := by dsimp [after,before,k];omega
    omega
  have basePay : k≤R.base*k := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right k basePositive
  have spare : 68-surplus-(minimumP+q+2)=(68-surplus-(p.val+q+2))+k := by
    dsimp [k]
    omega
  have paid : R.basicPCap p.val+R.base*(68-surplus-(p.val+q+2))≤
      R.basicPCap minimumP+R.base*(68-surplus-(minimumP+q+2)) := by
    rw [spare,Nat.mul_add]
    omega
  omega

theorem leaf {q minimumP surplus required present possible : Nat} (R : Rule q)
    (roof : q≤9) (upperSurplus : surplus≤13) (b : 1≤R.base)
    (checked : R.valid (chord required)=true) (sub : required &&& present=required)
    (numeric : C24LongProof.numeric R surplus minimumP (R.basicPCap minimumP)
      (chord possible)=true) :
    Target.{u} q minimumP surplus present possible :=
  of_basic R (C28LongRuleMono.from_mask R checked sub) (numbers_at_min R roof upperSurplus b numeric)

#print axioms numbers_at_min
#print axioms leaf
end Erdos556External.C24LongNumeric
