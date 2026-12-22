module
import Std

namespace Erdos556.Review

/-- The two blue sides and the exterior, with their actual orders. -/
abbrev CutVertex (a b p : Nat) := (Fin a ⊕ Fin b) ⊕ Fin p

/-- Restrict the two sides while keeping every exterior vertex fixed. -/
def restrictSides {a b i j p : Nat} (left : i ≤ a) (right : j ≤ b) :
    CutVertex i j p → CutVertex a b p
  | .inl (.inl v) => .inl (.inl (Fin.castLE left v))
  | .inl (.inr v) => .inl (.inr (Fin.castLE right v))
  | .inr v => .inr v

theorem restrictSides_injective {a b i j p : Nat} (left : i ≤ a) (right : j ≤ b) :
    Function.Injective (restrictSides (p := p) left right) := by
  have castInjective {n m : Nat} (bound : n ≤ m) :
      Function.Injective (Fin.castLE bound) := by
    intro u v same
    have sameValue := congrArg (fun x : Fin m => x.val) same
    exact Fin.eq_of_val_eq sameValue
  intro x y h
  rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
    simp [restrictSides] at h ⊢ <;>
      first | exact h | exact castInjective left h | exact castInjective right h

/-- A simple cycle given by an injective cyclic list of vertices. -/
def HasCycle {V : Type} (edge : V → V → Prop) (n : Nat) : Prop :=
  ∃ cycle : Fin n → V, Function.Injective cycle ∧
    ∀ k : Fin n, edge (cycle k)
      (cycle ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)

theorem liftCycle {U V : Type} {edge : V → V → Prop} {n : Nat}
    (embed : U → V) (injective : Function.Injective embed)
    (cycle : HasCycle (fun u v => edge (embed u) (embed v)) n) :
    HasCycle edge n := by
  obtain ⟨vertices, distinct, edges⟩ := cycle
  exact ⟨embed ∘ vertices, injective.comp distinct, edges⟩

/-- The projected orders can be realised in the actual sides. This only
    transports a cycle on the induced relation. Recruitment and codegree
    estimates on the actual sides remain separate premises. -/
theorem coupledCutView {V : Type} {a b p total lower : Nat}
    (ordered : a ≤ b) (sum : total ≤ a + b)
    (lowerActual : lower ≤ a) (lowerProfile : lower ≤ total / 2)
    (label : CutVertex a b p → V) (distinct : Function.Injective label) :
    let i := min a (total / 2)
    lower ≤ i ∧ i ≤ total / 2 ∧
      ∃ embed : CutVertex i (total - i) p → V,
        Function.Injective embed ∧
        (∀ z : Fin p, embed (.inr z) = label (.inr z)) ∧
        (∀ (edge : V → V → Prop) (n : Nat),
          HasCycle (fun u v => edge (embed u) (embed v)) n → HasCycle edge n) := by
  dsimp
  have leftBound : min a (total / 2) ≤ a := Nat.min_le_left _ _
  have rightBound : total - min a (total / 2) ≤ b := by
    by_cases h : a ≤ total / 2
    · rw [Nat.min_eq_left h]
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  let embed := label ∘ restrictSides (p := p) leftBound rightBound
  have injective := distinct.comp (restrictSides_injective (p := p) leftBound rightBound)
  exact ⟨Nat.le_min.mpr ⟨lowerActual, lowerProfile⟩, Nat.min_le_right _ _,
    embed, injective, fun _ => rfl, fun _ _ cycle => liftCycle embed injective cycle⟩

end Erdos556.Review
