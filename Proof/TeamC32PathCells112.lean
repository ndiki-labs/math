module
import all TeamC32CyclicNumbers

namespace Erdos556External.TeamC32PathCells

open TeamC32CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells112 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row112 : OrderPlan 112 29 19 :=
  cells_sound (cells := cells112) (by decide +kernel)

def cells113 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row113 : OrderPlan 113 30 18 :=
  cells_sound (cells := cells113) (by decide +kernel)

def cells114 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row114 : OrderPlan 114 30 18 :=
  cells_sound (cells := cells114) (by decide +kernel)

def cells115 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row115 : OrderPlan 115 30 18 :=
  cells_sound (cells := cells115) (by decide +kernel)

def cells116 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row116 : OrderPlan 116 30 19 :=
  cells_sound (cells := cells116) (by decide +kernel)

def cells117 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row117 : OrderPlan 117 31 18 :=
  cells_sound (cells := cells117) (by decide +kernel)

def cells118 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row118 : OrderPlan 118 31 18 :=
  cells_sound (cells := cells118) (by decide +kernel)

def cells119 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row119 : OrderPlan 119 31 18 :=
  cells_sound (cells := cells119) (by decide +kernel)

end Erdos556External.TeamC32PathCells
