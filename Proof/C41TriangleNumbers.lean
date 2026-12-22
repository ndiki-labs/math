module
import all C41TriangleModes
import all Odd20LateRows

namespace Erdos556External.C41TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [89, 95, 100, 105, 110, 113, 115, 118, 119, 122, 123, 127, 131, 136, 140, 144, 148, 152, 156, 160].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd20Ramp.minimumDegree 20 s
  let lost := loss s t
  ⟨Odd20LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd20Ramp.minimumDegree 20 s
  ⟨Odd20LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 39-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 34≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 162) (lo : 81≤s.val) :
    27≤Odd20Ramp.minimumDegree 20 s.val ∧ s.val+8≤4*(Odd20Ramp.minimumDegree 20 s.val) := by
  have all : ∀ s : Fin 162,81≤s.val →
      27≤Odd20Ramp.minimumDegree 20 s.val ∧ s.val+8≤4*(Odd20Ramp.minimumDegree 20 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.C41TriangleNumbers
