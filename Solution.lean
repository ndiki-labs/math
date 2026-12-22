module
public import Std
import all OddExact556
/-!
# Three-colour Ramsey bounds for cycles (Erdős problem 556)

A cycle is simple and need not be induced. The edge from the last vertex
back to the first is included through the successor modulo the length.
-/

namespace ThreeColourCycles

/-- Every three-colouring of the unordered edges of a complete graph on `N`
vertices contains a monochromatic cycle of length `n`. We use a symmetric
colour function. Diagonal values play no role because for `n ≥ 4` consecutive
indices differ and the vertices are distinct. -/
@[expose] public def forcesCycle (n N : Nat) : Prop :=
  ∀ colour : Fin N → Fin N → Fin 3,
    (∀ u v, colour u v = colour v u) →
    ∃ v : Fin n → Fin N, Function.Injective v ∧
      ∃ c : Fin 3, ∀ i : Fin n,
        colour (v i) (v ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = c

/-- The three-colour Ramsey number of the n-cycle is at most 4n − 3 for n ≥ 4. -/
public theorem upper : ∀ n : Nat, 4 ≤ n → forcesCycle n (4*n - 3) :=
  Erdos556External.MasterScopeR180.master

/-- For odd n ≥ 5 the bound holds and fails at every smaller order. -/
public theorem odd_exact : ∀ n : Nat, 5 ≤ n → n % 2 = 1 →
    forcesCycle n (4*n - 3) ∧ ∀ r < 4*n - 3, ¬ forcesCycle n r :=
  Erdos556External.OddEquality.odd_exact

end ThreeColourCycles
