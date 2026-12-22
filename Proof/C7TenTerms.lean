module
import all C7NoGift
namespace Erdos556External.C7TenFinish
open RamseyC9 ExteriorBlockReduction C7NoGift
open scoped Classical
set_option autoImplicit false
abbrev Outer (L R : Finset (Fin 25)) := (L∪R)ᶜ
def Heavy (G : Graph 25) (R : Finset (Fin 25)) (x : Fin 25) : Prop :=
  2≤(R.filter (G.Adj x)).card

def Conditions (G : Graph 25) (L R : Finset (Fin 25)) : Prop :=
  (∀ x∈Outer L R,∀ a∈L,∀ b∈R,G.Adj x a→¬G.Adj x b) ∧
  ((L.card≤8 ∨ R.card≤10) →
    ∀ x∈Outer L R,∀ y∈Outer L R,Heavy G R x→(∃ b∈R,G.Adj y b)→¬G.Adj x y) ∧
  (L.card=9 → 11≤R.card →
    ∀ S : Finset (Fin 25), S.card=4 → S⊆Outer L R → (∀ x∈S,Heavy G R x) →
      (∀ x∈S,∀ y∈S,x≠y→G.Adj x y) → False)

def Goal (G : Graph 25) (L R : Finset (Fin 25)) : Prop :=
  L.card≤9 → 10≤R.card → R.card≤12 → Disjoint L R →
  (∀ x∈L,∀ y∈L,¬G.Adj x y) → (∀ x∈R,∀ y∈R,¬G.Adj x y) →
  ¬ContainsExact G 7 → NoGift G → Conditions G L R → False
end Erdos556External.C7TenFinish
