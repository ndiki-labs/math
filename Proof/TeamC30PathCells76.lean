module
import all TeamC30CyclicNumbers

namespace Erdos556External.TeamC30PathCells

open TeamC30CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells76 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (11,8), (10,10), (11,10), (12,10), (13,10), (14,10), (14,11), (15,11), (16,11), (17,11), (18,11), (18,11)]
def row76 : OrderPlan 76 24 18 :=
  cells_sound (cells := cells76) (by decide +kernel)

def cells77 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (11,8), (11,9), (12,9), (12,10), (13,10), (14,10), (15,10), (16,10), (16,11), (17,11), (18,11), (18,11)]
def row77 : OrderPlan 77 24 18 :=
  cells_sound (cells := cells77) (by decide +kernel)

def cells78 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (11,9), (12,9), (13,9), (13,10), (14,10), (15,10), (16,10), (17,10), (18,10), (18,11), (18,11)]
def row78 : OrderPlan 78 24 18 :=
  cells_sound (cells := cells78) (by decide +kernel)

def cells79 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (11,9), (12,9), (13,9), (14,9), (15,9), (15,10), (16,10), (17,10), (18,10), (18,10), (18,10)]
def row79 : OrderPlan 79 24 18 :=
  cells_sound (cells := cells79) (by decide +kernel)

def cells80 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (13,9), (14,9), (15,9), (16,9), (17,9), (17,10), (18,10), (18,10), (18,10)]
def row80 : OrderPlan 80 24 18 :=
  cells_sound (cells := cells80) (by decide +kernel)

def cells81 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (14,9), (15,9), (16,9), (18,8), (18,9), (18,9), (18,10), (18,10)]
def row81 : OrderPlan 81 24 18 :=
  cells_sound (cells := cells81) (by decide +kernel)

def cells82 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (18,8), (18,8), (18,8), (18,9), (18,9)]
def row82 : OrderPlan 82 24 18 :=
  cells_sound (cells := cells82) (by decide +kernel)

def cells83 : Array (Nat × Nat) := #[(10,8), (10,8), (10,8), (10,8), (10,8), (10,8), (11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8)]
def row83 : OrderPlan 83 24 18 :=
  cells_sound (cells := cells83) (by decide +kernel)

end Erdos556External.TeamC30PathCells
