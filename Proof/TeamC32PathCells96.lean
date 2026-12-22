module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells96 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row96 : OrderPlan 96 26 18 :=
  cells_sound (cells := cells96) (by decide +kernel)

def cells97 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row97 : OrderPlan 97 26 18 :=
  cells_sound (cells := cells97) (by decide +kernel)

def cells98 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row98 : OrderPlan 98 26 18 :=
  cells_sound (cells := cells98) (by decide +kernel)

def cells99 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row99 : OrderPlan 99 26 18 :=
  cells_sound (cells := cells99) (by decide +kernel)

def cells100 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row100 : OrderPlan 100 26 19 :=
  cells_sound (cells := cells100) (by decide +kernel)

def cells101 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row101 : OrderPlan 101 27 18 :=
  cells_sound (cells := cells101) (by decide +kernel)

def cells102 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row102 : OrderPlan 102 27 18 :=
  cells_sound (cells := cells102) (by decide +kernel)

def cells103 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row103 : OrderPlan 103 27 18 :=
  cells_sound (cells := cells103) (by decide +kernel)

end Erdos556External.TeamC32PathCells
