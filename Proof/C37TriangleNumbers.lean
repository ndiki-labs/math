module
import all C37TriangleModes
import all Odd18LateRows

namespace Erdos556External.C37TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [96, 103, 104, 107, 109, 111, 113, 115, 119, 123, 128, 132, 136, 140, 144].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd18Ramp.minimumDegree 18 s
  let lost := loss s t
  ⟨Odd18LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd18Ramp.minimumDegree 18 s
  ⟨Odd18LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 35-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 32≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 146) (lo : 73≤s.val) :
    26≤Odd18Ramp.minimumDegree 18 s.val ∧ s.val+8≤4*(Odd18Ramp.minimumDegree 18 s.val) := by
  have all : ∀ s : Fin 146,73≤s.val →
      26≤Odd18Ramp.minimumDegree 18 s.val ∧ s.val+8≤4*(Odd18Ramp.minimumDegree 18 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.C37TriangleNumbers
