module
import all C45OrdinaryPathNumbers

namespace Erdos556External.C45OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells177 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row177 : Ready 177 := sound (table:=cells177) (by decide +kernel)

theorem ready177 (s : Nat) (lo : 177≤s) (hi : s<178) : Ready s := by
  have orders : s=177 := by omega
  rcases orders with rfl
  · exact row177

end Erdos556External.C45OrdinaryPathNumbers
