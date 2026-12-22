module
import all C28LongRuleMono

namespace Erdos556External.C28LongNumeric
open C28LongRuleData C28LongTree C28LongRuleMono
open C28ChordBounds (chord)
set_option autoImplicit false
universe u

theorem numbers_at_min {q allowed : Nat} (R : Rule q) (roof : q≤9)
    (basePositive : 1≤R.base)
    (checked : R.numeric (q+16) (R.basicPCap (q+16)) (chord allowed)=true) :
    Numbers q allowed R R.basicPCap := by
  intro p floor lower
  have upper := p.isLt
  have fixed := of_decide_eq_true checked
  apply decide_eq_true
  refine ⟨fixed.1,?_⟩
  let k := p.val-(q+16)
  let old := q+16+(R.finish-R.start)+1
  let new := p.val+(R.finish-R.start)+1
  have rank : old≤new := by dsimp [old,new];omega
  have shrink : old/(R.count+1)≤new/(R.count+1) := Nat.div_le_div_right rank
  have oldFits : old/(R.count+1)≤old := Nat.div_le_self _ _
  have boundP : R.basicPCap p.val≤R.basicPCap (q+16)+k := by
    change new-new/(R.count+1)≤old-old/(R.count+1)+k
    have diff : new=old+k := by dsimp [new,old,k];omega
    omega
  have basePay : k≤R.base*k := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right k basePositive
  have spare : 81-(q+16+q+2)=(81-(p.val+q+2))+k := by dsimp [k];omega
  have paid : R.basicPCap p.val+R.base*(81-(p.val+q+2))≤
      R.basicPCap (q+16)+R.base*(81-(q+16+q+2)) := by
    rw [spare,Nat.mul_add]
    omega
  omega

theorem leaf {q required present possible : Nat} (R : Rule q) (roof : q≤9) (b : 1≤R.base)
    (checked : R.valid (chord required)=true) (sub : required &&& present=required)
    (numeric : R.numeric (q+16) (R.basicPCap (q+16)) (chord possible)=true) :
    Target.{u} q present possible :=
  basic_cached R checked sub (numbers_at_min R roof b numeric)

#print axioms numbers_at_min
#print axioms leaf
end Erdos556External.C28LongNumeric
