module
import all TeamC30CyclicNumbers

namespace Erdos556External.TeamC30PathCells

open TeamC30CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells100 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row100 : OrderPlan 100 27 18 :=
  cells_sound (cells := cells100) (by decide +kernel)

def cells101 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row101 : OrderPlan 101 27 18 :=
  cells_sound (cells := cells101) (by decide +kernel)

def cells102 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row102 : OrderPlan 102 27 18 :=
  cells_sound (cells := cells102) (by decide +kernel)

def cells103 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row103 : OrderPlan 103 27 18 :=
  cells_sound (cells := cells103) (by decide +kernel)

def cells104 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row104 : OrderPlan 104 28 18 :=
  cells_sound (cells := cells104) (by decide +kernel)

def cells105 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row105 : OrderPlan 105 28 18 :=
  cells_sound (cells := cells105) (by decide +kernel)

def cells106 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row106 : OrderPlan 106 28 18 :=
  cells_sound (cells := cells106) (by decide +kernel)

def cells107 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row107 : OrderPlan 107 28 18 :=
  cells_sound (cells := cells107) (by decide +kernel)

end Erdos556External.TeamC30PathCells
