module
public meta import Lean.PrivateName
import all Even21FiveRecruitLeaf

namespace Erdos556External.Odd27Strong13FiveLeafChecks
open Even21FiveRecruitLeaf (leafPlans)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

macro "c57FiveLeafValid%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even21FiveRecruitLeaf
    `Erdos556External.Even21FiveRecruitLeaf.Valid))

def check (offset : Nat) : Bool := ((leafPlans.drop offset).take 4).all fun D=>decide ((c57FiveLeafValid%) D)

end Erdos556External.Odd27Strong13FiveLeafChecks
