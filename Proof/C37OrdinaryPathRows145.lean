module
import all C37OrdinaryPathNumbers

namespace Erdos556External.C37OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells145 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8)]
private theorem row145 : Ready 145 := sound (table:=cells145) (by decide +kernel)

theorem ready145 (s : Nat) (lo : 145≤s) (hi : s<146) : Ready s := by
  have orders : s=145 := by omega
  rcases orders with rfl
  · exact row145

end Erdos556External.C37OrdinaryPathNumbers
