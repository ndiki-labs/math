module
import all Odd23TriangleAdvance
import all Odd23DegreeBook

namespace Erdos556External.Odd23TriangleNumbers
open Odd23TriangleAdvance
set_option autoImplicit false

def extra (s : Nat) : Nat :=
  if [146,151,155,159,163,167,171,175,179,183].contains s then 1 else 0

theorem extra_small (s : Nat) : extra s≤1 := by
  unfold extra
  split_ifs <;> omega

def loss (s t : Nat) : Nat := 2*t-1+(if t=2 then extra s else 0)

def triangle (s t : Nat) : Mode :=
  let d := Odd23Ramp.minimumDegree 23 s
  let lost := loss s t
  ⟨Odd23LateRows.links s-lost,d-2,4*d-s+lost-8⟩

def bipartite (s : Nat) : Mode :=
  let d := Odd23Ramp.minimumDegree 23 s
  ⟨Odd23LateRows.links s,d,4*d-s⟩

def pathChecks (mode : Mode) : Bool :=
  (List.range 41).all fun p=>check mode (p+3)

def row (s : Nat) : Bool :=
  pathChecks (triangle s 2) && pathChecks (triangle s 3) && pathChecks (bipartite s)

theorem at_path (mode : Mode) (checks : pathChecks mode=true) {p : Nat} (lo : 3≤p) (hi : p≤43) :
    check mode p=true := by
  have result := List.all_eq_true.mp checks (p-3) (List.mem_range.mpr (by omega))
  simpa only [show p-3+3=p by omega] using result

end Erdos556External.Odd23TriangleNumbers
