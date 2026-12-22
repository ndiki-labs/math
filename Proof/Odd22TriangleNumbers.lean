module
import all Odd22TriangleModes
import all Odd22LateRows

namespace Erdos556External.Odd22TriangleNumbers
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def extra (s : Nat) : Nat :=
  if [100,103,106,116,123,126,138,142,147,148,151,152,155,156,159,160,163,164,167,168,171,172,175,176].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd22Ramp.minimumDegree 22 s
  let lost := loss s t
  ⟨Odd22LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd22Ramp.minimumDegree 22 s
  ⟨Odd22LateRows.links s,d,4*d-s⟩

def roof (t : Nat) : Nat := 43-t

def Low (mode : Mode) : Prop :=
  21≤mode.routes ∧ 37≤mode.stock ∧ 4≤mode.margin

instance (mode : Mode) : Decidable (Low mode) := by unfold Low;infer_instance

theorem stock (s : Fin 178) (lo : 89≤s.val) :
    30≤Odd22Ramp.minimumDegree 22 s.val ∧ s.val+8≤4*(Odd22Ramp.minimumDegree 22 s.val) := by
  have all : ∀ s : Fin 178,89≤s.val →
      30≤Odd22Ramp.minimumDegree 22 s.val ∧ s.val+8≤4*(Odd22Ramp.minimumDegree 22 s.val) := by
    decide +kernel
  exact all s lo

#print axioms stock
end Erdos556External.Odd22TriangleNumbers
