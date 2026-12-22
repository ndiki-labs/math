module
import all Odd62HeadClosure
import all OddHFSInduction
import all NearQuarterRelation

namespace Erdos556External.Odd62EvenBoundaryOnly

open Erdos556
set_option autoImplicit false

theorem ramsey125 (base : OddHFSInduction.Boundary 60) : RamseyProperty 125 497 :=
  Odd62HeadClosure.ramsey125 (fun _ size G dense odd long =>
    NearQuarterRelation.at_first_order size (by decide) (OddHFSInduction.target125 base) G dense odd long)

theorem ramsey127 (base : OddHFSInduction.Boundary 61) : RamseyProperty 127 505 :=
  Odd62HeadClosure.ramsey127 (fun _ size G dense odd long =>
    NearQuarterRelation.at_first_order size (by decide) (OddHFSInduction.target127 base) G dense odd long)

#print axioms ramsey125
#print axioms ramsey127
end Erdos556External.Odd62EvenBoundaryOnly
