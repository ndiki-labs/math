module
import all TeamC30CyclicNumbers

namespace Erdos556External.TeamC30PathCells

open TeamC30CyclicNumbers
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def cells60 : Array (Nat × Nat) := #[(10,14), (10,14), (10,14), (11,14), (12,14), (12,15), (13,15), (14,15), (15,15)]
def row60 : OrderPlan 60 22 15 :=
  cells_sound (cells := cells60) (by decide +kernel)

def cells61 : Array (Nat × Nat) := #[(10,13), (10,13), (10,14), (11,14), (12,14), (13,14), (13,15), (14,15), (15,15)]
def row61 : OrderPlan 61 22 15 :=
  cells_sound (cells := cells61) (by decide +kernel)

def cells62 : Array (Nat × Nat) := #[(10,13), (10,13), (11,13), (11,14), (12,14), (13,14), (14,14), (15,14), (15,15)]
def row62 : OrderPlan 62 22 15 :=
  cells_sound (cells := cells62) (by decide +kernel)

def cells63 : Array (Nat × Nat) := #[(10,11), (10,13), (10,13), (11,13), (12,13), (13,13), (13,14), (14,14), (15,14), (16,14)]
def row63 : OrderPlan 63 22 16 :=
  cells_sound (cells := cells63) (by decide +kernel)

def cells64 : Array (Nat × Nat) := #[(10,11), (10,11), (11,11), (11,12), (11,13), (12,13), (13,13), (14,13), (14,14), (15,14), (16,14)]
def row64 : OrderPlan 64 22 16 :=
  cells_sound (cells := cells64) (by decide +kernel)

def cells65 : Array (Nat × Nat) := #[(10,9), (10,11), (10,11), (11,11), (12,11), (13,11), (12,13), (13,13), (14,13), (15,13), (16,13), (16,14)]
def row65 : OrderPlan 65 22 16 :=
  cells_sound (cells := cells65) (by decide +kernel)

def cells66 : Array (Nat × Nat) := #[(10,13), (10,13), (11,13), (11,14), (12,14), (13,14), (14,14), (15,14), (15,15)]
def row66 : OrderPlan 66 23 15 :=
  cells_sound (cells := cells66) (by decide +kernel)

def cells67 : Array (Nat × Nat) := #[(10,11), (10,13), (10,13), (11,13), (12,13), (13,13), (13,14), (14,14), (15,14), (16,14)]
def row67 : OrderPlan 67 23 16 :=
  cells_sound (cells := cells67) (by decide +kernel)

end Erdos556External.TeamC30PathCells
