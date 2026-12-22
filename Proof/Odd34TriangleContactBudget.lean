module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd34TriangleContactBudget

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
set_option autoImplicit false
universe u

theorem adjacent_rows {V : Type u} {p : Nat} (G : SimpleGraph V)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (a b : V) (adjacent : G.Adj a b) :
    contacts P a+contacts P b≤p+1 := by
  classical
  let A := {i : Fin (p+1) // G.Adj a (P.vertex i)}
  let B := {i : Fin (p+1) // G.Adj b (P.vertex i)}
  let toIndex : A⊕B→Fin (p+1) := Sum.elim Subtype.val Subtype.val
  have injective : Function.Injective toIndex := by
    intro u v equal
    rcases u with i|i <;> rcases v with j|j
    · exact congrArg Sum.inl (Subtype.ext equal)
    · have same : i.val=j.val := equal
      exact (free (P.vertex j.val) a b (same ▸ i.property.symm) j.property.symm adjacent).elim
    · have same : i.val=j.val := equal
      exact (free (P.vertex j.val) a b j.property.symm (same ▸ i.property.symm) adjacent).elim
    exact congrArg Sum.inr (Subtype.ext equal)
  simpa [A,B,contacts] using Fintype.card_le_of_injective toIndex injective

#print axioms adjacent_rows
end Erdos556External.Odd34TriangleContactBudget
