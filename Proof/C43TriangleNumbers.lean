module
import all C43TriangleModes
import all Odd21LateRows

namespace Erdos556External.C43TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [108, 118, 126, 130, 135, 139, 143, 144, 147, 148, 151, 152, 155, 156, 159, 160, 163, 164, 167, 168].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd21Ramp.minimumDegree 21 s
  let lost := loss s t
  ⟨Odd21LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd21Ramp.minimumDegree 21 s
  ⟨Odd21LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 41-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 36≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 170) (lo : 85≤s.val) :
    29≤Odd21Ramp.minimumDegree 21 s.val ∧ s.val+8≤4*(Odd21Ramp.minimumDegree 21 s.val) := by
  have all : ∀ s : Fin 170,85≤s.val →
      29≤Odd21Ramp.minimumDegree 21 s.val ∧ s.val+8≤4*(Odd21Ramp.minimumDegree 21 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.C43TriangleNumbers
