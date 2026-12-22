module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells109 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row109 : Ready 109 := sound (table:=cells109) (by decide +kernel)

private def cells110 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (21,13)]
private theorem row110 : Ready 110 := sound (table:=cells110) (by decide +kernel)

private def cells111 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (21,13)]
private theorem row111 : Ready 111 := sound (table:=cells111) (by decide +kernel)

private def cells112 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row112 : Ready 112 := sound (table:=cells112) (by decide +kernel)

private def cells113 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row113 : Ready 113 := sound (table:=cells113) (by decide +kernel)

private def cells114 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row114 : Ready 114 := sound (table:=cells114) (by decide +kernel)

private def cells115 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (19,9), (20,9), (19,10), (20,10), (19,11), (20,11), (19,12), (20,12), (19,13), (20,13), (19,14)]
private theorem row115 : Ready 115 := sound (table:=cells115) (by decide +kernel)

private def cells116 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row116 : Ready 116 := sound (table:=cells116) (by decide +kernel)

theorem ready109 (s : Nat) (lo : 109≤s) (hi : s<117) : Ready s := by
  have orders : s=109 ∨ s=110 ∨ s=111 ∨ s=112 ∨ s=113 ∨ s=114 ∨ s=115 ∨ s=116 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116

end Erdos556External.C47OrdinaryPathNumbers
