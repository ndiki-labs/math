module
import all TeamC48SplitPaid

namespace Erdos556External.TeamC38SplitPaid
open RamseyC9 Even47Numerics
set_option autoImplicit false

theorem engine {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (separate : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d h capB : Nat} {plans : List Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (checked : C48SplitCutNumbers.Valid A.length (38-A.length) S.length (d-S.length) h plans)
    (right : G.edgeCountIn (S++B)≤capB) (absent : ¬ExteriorBlockReduction.ContainsExact G 38) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(h+1) := by
  apply TeamC48SplitPaid.bound G A S B once separate degree checked right
  simpa only [Nat.add_sub_of_le (by have := checked.2.1;omega : A.length≤38)] using absent

#print axioms engine
end Erdos556External.TeamC38SplitPaid
