module
import all C41OrdinaryPathNumbers

namespace Erdos556External.C41OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells161 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10)]
private theorem row161 : Ready 161 := sound (table:=cells161) (by decide +kernel)

theorem ready161 (s : Nat) (lo : 161≤s) (hi : s<162) : Ready s := by
  have orders : s=161 := by omega
  rcases orders with rfl
  · exact row161

end Erdos556External.C41OrdinaryPathNumbers
