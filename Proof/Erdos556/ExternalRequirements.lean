module
import all Erdos556.OddWindows
import all Erdos556.CoupledSides

namespace Erdos556

/-- Required FLPS upper-bound version. P_u has u VERTICES.
This is a proposition naming an OPEN obligation, not an axiom/theorem.
The original equality is R(P_u,C_(2m+1)) = max(2u-1,2m+floor(u/2))
for 2 ≤ u ≤ 2m+1. Only this implication is used by the return.
Bool is a complete two-colouring of distinct unordered pairs via symmetry;
its diagonal values are ignored by simple paths/cycles of these lengths. -/
def FLPSOddUpperRequirement : Prop :=
  ∀ m u s : Nat, 1 ≤ m → 2 ≤ u → u ≤ 2*m+1 →
    max (2*u-1) (2*m+u/2) ≤ s →
    ∀ colour : Fin s → Fin s → Bool,
      (∀ x y, colour x y = colour y x) →
      ¬ Review.HasCycle (fun x y => colour x y = false) (2*m+1) →
      Nonempty (OddWindows.Path (fun x y => colour x y = true) u)

end Erdos556
