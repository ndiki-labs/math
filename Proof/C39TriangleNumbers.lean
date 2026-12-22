module
import all C39TriangleModes
import all Odd19LateRows

namespace Erdos556External.C39TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [87, 96, 102, 107, 111, 113, 115, 118, 119, 123, 127, 131, 136, 140, 144, 148, 152].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd19Ramp.minimumDegree 19 s
  let lost := loss s t
  ⟨Odd19LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd19Ramp.minimumDegree 19 s
  ⟨Odd19LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 37-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 34≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 154) (lo : 77≤s.val) :
    26≤Odd19Ramp.minimumDegree 19 s.val ∧ s.val+8≤4*(Odd19Ramp.minimumDegree 19 s.val) := by
  have all : ∀ s : Fin 154,77≤s.val →
      26≤Odd19Ramp.minimumDegree 19 s.val ∧ s.val+8≤4*(Odd19Ramp.minimumDegree 19 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.C39TriangleNumbers
