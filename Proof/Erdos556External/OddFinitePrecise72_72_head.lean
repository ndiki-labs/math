module
import all Erdos556External.OddFiniteAdjusted72_72_head
import all Erdos556External.OddPreciseRamp72HeadTwoNumbers
import all Erdos556External.OddPreciseRamp72HeadTriple
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. A necessary premise of the actual
colouring proof for the shorter odd ramp. -/
namespace Erdos556External.OddFinitePrecise72_72_head

open FiniteBooleanRows 
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem pairs : OddPreciseRamp72HeadTwoNumbers.verify 72=true :=
  OddFiniteAdjusted72_72_head.pairs

theorem triples : OddPreciseRamp72HeadTriple.verify 72=true :=
  OddFiniteAdjusted72_72_head.triples

#print axioms pairs
#print axioms triples

end Erdos556External.OddFinitePrecise72_72_head
