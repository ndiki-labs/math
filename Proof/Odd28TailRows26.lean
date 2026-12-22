module
import all Odd28TailRows
namespace Erdos556External.Odd28TailRows
open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem row26 : slice 110 4 tailCell 26=true := by decide +kernel
end Erdos556External.Odd28TailRows
