module
import all Odd27Strong13SixLeafChecks0
import all Odd27Strong13SixLeafChecks1
import all Odd27Strong13SixLeafChecks2
import all Odd27Strong13SixLeafChecks3
import all Odd27Strong13SixLeafChecks4
import all Odd27Strong13SixLeafChecks5
import all Odd27Strong13SixLeafChecks6
import all Odd27Strong13SixLeafChecks7
import all Odd27Strong13SixLeafChecks8

namespace Erdos556External.Odd27Strong13SixLeafData
open Odd29SixRecruitLeaf9 (leafPlans)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem audit : (leafPlans.all fun D=>decide (Valid D))=true := by
  have slices : leafPlans = ((leafPlans.drop 0).take 3) ++ ((leafPlans.drop 3).take 3) ++ ((leafPlans.drop 6).take 3) ++ ((leafPlans.drop 9).take 3) ++ ((leafPlans.drop 12).take 3) ++ ((leafPlans.drop 15).take 3) ++ ((leafPlans.drop 18).take 3) ++ ((leafPlans.drop 21).take 3) ++ ((leafPlans.drop 24).take 3) ++ ((leafPlans.drop 27).take 3) ++ ((leafPlans.drop 30).take 3) ++ ((leafPlans.drop 33).take 3) ++ ((leafPlans.drop 36).take 3) ++ ((leafPlans.drop 39).take 3) ++ ((leafPlans.drop 42).take 3) ++ ((leafPlans.drop 45).take 3) ++ ((leafPlans.drop 48).take 3) ++ ((leafPlans.drop 51).take 3) ++ ((leafPlans.drop 54).take 3) ++ ((leafPlans.drop 57).take 3) ++ ((leafPlans.drop 60).take 3) ++ ((leafPlans.drop 63).take 3) ++ ((leafPlans.drop 66).take 3) ++ ((leafPlans.drop 69).take 3) ++ ((leafPlans.drop 72).take 3) ++ ((leafPlans.drop 75).take 3) := rfl
  rw [slices]
  have freeze (offset : Nat) :
      ((leafPlans.drop offset).take 3).all (fun D=>decide (Valid D))=check offset := rfl
  simp only [List.all_append,freeze,at0,at3,at6,at9,at12,at15,at18,at21,at24,at27,at30,at33,at36,at39,at42,at45,at48,at51,at54,at57,at60,at63,at66,at69,at72,at75,Bool.true_and]

end Erdos556External.Odd27Strong13SixLeafData
