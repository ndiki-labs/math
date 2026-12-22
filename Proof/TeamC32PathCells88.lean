module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells88 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (13,9), (14,9), (15,9), (16,9), (17,9), (17,10), (18,10), (18,10), (18,10), (18,10), (18,11)]
def row88 : OrderPlan 88 26 18 :=
  cells_sound (cells := cells88) (by decide +kernel)

def cells89 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (14,9), (15,9), (16,9), (17,9), (18,9), (18,9), (18,10), (18,10), (18,10), (18,10)]
def row89 : OrderPlan 89 26 18 :=
  cells_sound (cells := cells89) (by decide +kernel)

def cells90 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (17,9), (18,9), (18,9), (18,9), (18,9), (18,10), (18,10)]
def row90 : OrderPlan 90 26 18 :=
  cells_sound (cells := cells90) (by decide +kernel)

def cells91 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,9), (18,9), (18,9), (18,9), (18,9), (18,10)]
def row91 : OrderPlan 91 26 18 :=
  cells_sound (cells := cells91) (by decide +kernel)

def cells92 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,9), (18,9)]
def row92 : OrderPlan 92 26 18 :=
  cells_sound (cells := cells92) (by decide +kernel)

def cells93 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9)]
def row93 : OrderPlan 93 26 18 :=
  cells_sound (cells := cells93) (by decide +kernel)

def cells94 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
def row94 : OrderPlan 94 26 18 :=
  cells_sound (cells := cells94) (by decide +kernel)

def cells95 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row95 : OrderPlan 95 26 18 :=
  cells_sound (cells := cells95) (by decide +kernel)

end Erdos556External.TeamC32PathCells
