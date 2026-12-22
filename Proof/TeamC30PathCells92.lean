module
import all TeamC30CyclicNumbers

namespace Erdos556External.TeamC30PathCells

open TeamC30CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells92 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row92 : OrderPlan 92 25 18 :=
  cells_sound (cells := cells92) (by decide +kernel)

def cells93 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row93 : OrderPlan 93 25 18 :=
  cells_sound (cells := cells93) (by decide +kernel)

def cells94 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row94 : OrderPlan 94 25 18 :=
  cells_sound (cells := cells94) (by decide +kernel)

def cells95 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row95 : OrderPlan 95 25 18 :=
  cells_sound (cells := cells95) (by decide +kernel)

def cells96 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row96 : OrderPlan 96 26 18 :=
  cells_sound (cells := cells96) (by decide +kernel)

def cells97 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row97 : OrderPlan 97 26 18 :=
  cells_sound (cells := cells97) (by decide +kernel)

def cells98 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row98 : OrderPlan 98 26 18 :=
  cells_sound (cells := cells98) (by decide +kernel)

def cells99 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row99 : OrderPlan 99 26 18 :=
  cells_sound (cells := cells99) (by decide +kernel)

end Erdos556External.TeamC30PathCells
