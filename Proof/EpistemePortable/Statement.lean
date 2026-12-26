module
public import Std
namespace EpistemePortable

public abbrev EdgeColouring (N : Nat) := Fin N → Fin N → Fin 3

@[expose] public def next (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- An exact simple cycle; the last index requires the closing edge.
No condition forbids chords. -/
@[expose] public def MonochromaticCycle (n : Nat) (colour : EdgeColouring N) : Prop :=
  ∃ vertices : Fin n → Fin N, Function.Injective vertices ∧
    ∃ c : Fin 3, ∀ i, colour (vertices i) (vertices (next i)) = c

@[expose] public def RamseyProperty (n N : Nat) : Prop :=
  ∀ colour : EdgeColouring N,
    (∀ u v, colour u v = colour v u) → MonochromaticCycle n colour

end EpistemePortable
