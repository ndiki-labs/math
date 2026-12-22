module
import all C7CorePeel
namespace Erdos556External.C7NoGift
open RamseyC9
open scoped Classical
set_option autoImplicit false
def NoGift (G : Graph 25) : Prop :=
  ∀ A B : Finset (Fin 25),10≤A.card→B.card=3→Disjoint A B→
    (∀ x∈A,∀ y∈A,¬G.Adj x y)→
    (∀ y∈B,(A.filter (G.Adj y)).card≤1)→
    (∀ x∈A,(∀ y∈B,G.Adj x y)→∃ u∈B,∃ v∈B,u≠v ∧ ¬G.Adj u v)→False
end Erdos556External.C7NoGift
