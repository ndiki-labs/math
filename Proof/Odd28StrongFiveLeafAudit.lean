module
import all Odd28StrongFiveLeafChecks0
import all Odd28StrongFiveLeafChecks1
import all Odd28StrongFiveLeafChecks2
import all Odd28StrongFiveLeafChecks3

namespace Erdos556External.Odd28StrongFiveLeafChecks
open Even21FiveRecruitLeaf (leafPlans)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem audit : (leafPlans.all fun D=>decide ((c57FiveLeafValid%) D))=true := by
  have slices : leafPlans = ((leafPlans.drop 0).take 4) ++ ((leafPlans.drop 4).take 4) ++ ((leafPlans.drop 8).take 4) ++ ((leafPlans.drop 12).take 4) ++ ((leafPlans.drop 16).take 4) ++ ((leafPlans.drop 20).take 4) ++ ((leafPlans.drop 24).take 4) ++ ((leafPlans.drop 28).take 4) ++ ((leafPlans.drop 32).take 4) ++ ((leafPlans.drop 36).take 4) := rfl
  rw [slices]
  have freeze (offset : Nat) :
      ((leafPlans.drop offset).take 4).all (fun D=>decide ((c57FiveLeafValid%) D))=check offset := rfl
  simp only [List.all_append,freeze,at0,at4,at8,at12,at16,at20,at24,at28,at32,at36,Bool.true_and]

end Erdos556External.Odd28StrongFiveLeafChecks
