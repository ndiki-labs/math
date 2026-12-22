module
import all C13OppositeThresholdRoutes
import all C13OddRimDoubleContacts

/-! Christian Hissibini, private. An even arc of a shortest odd rim
of length at most nine closes a 13-cycle with an opposite-shore return. -/
namespace Erdos556External.C13OddRimOppositeContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev Opposite {m : Nat} (H : RamseyC9.Graph m) (U V : Finset (Fin m)) : Prop :=
  ∀ x∈U,∀ y∈V,∀ l,3≤l → l≤11 → l%2=1 → Nonempty (H.SimplePath l x y)

private theorem arc : ∀ k : Fin 10,5≤k.val → k.val%2=1 →
    ∀ a b : Fin k.val,∃ g : Fin k.val,g.val%2=0 ∧
      (cycleStep a g.val=b ∨ cycleStep b g.val=a) := by decide +kernel

theorem closes {n k : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (small : k≤9) {u v : Fin (n-k)}
    (left : 0<E.contact u) (right : 0<E.contact v)
    (paths : ∀ l,3≤l → l≤11 → l%2=1 → Nonempty ((relation E.graph).SimplePath l u v)) :
    G.ContainsCycle 13 := by
  obtain ⟨a,leftAt⟩ := Finset.card_pos.mp left
  obtain ⟨b,rightAt⟩ := Finset.card_pos.mp right
  obtain ⟨g,parity,possible⟩ := arc (⟨k,by omega⟩ : Fin 10) large odd a b
  have gt : g.val<k := g.isLt
  obtain ⟨P⟩ := paths (11-g.val) (by omega) (by omega) (by omega)
  have length : g.val+1+(11-g.val)+1=13 := by omega
  rcases possible with forward|backward
  · have closed := C13ExteriorRimSplice.along_exterior G r E g.isLt a P.reverse
      (forward.symm ▸ rightAt) leftAt
    rwa [length] at closed
  have closed := C13ExteriorRimSplice.along_exterior G r E g.isLt b P
    (backward.symm ▸ leftAt) rightAt
  rwa [length] at closed

theorem exclusive {n k m : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (f : Fin m ↪ Fin (n-k)) (odd : k%2=1) (large : 5≤k) (small : k≤9)
    (avoid : ¬G.ContainsCycle 13) (U V : Finset (Fin m))
    (paths : Opposite (relation (E.graph.induced f f.injective)) U V) :
    (∀ x∈U,E.contact (f x)=0) ∨ (∀ y∈V,E.contact (f y)=0) := by
  by_cases left : ∀ x∈U,E.contact (f x)=0
  · exact .inl left
  push Not at left
  obtain ⟨x,hx,positive⟩ := left
  right
  intro y hy
  by_contra! nonzero
  have route (l : Nat) (lo : 3≤l) (hi : l≤11) (parity : l%2=1) :
      Nonempty ((relation E.graph).SimplePath l (f x) (f y)) := by
    obtain ⟨P⟩ := paths x hx y hy l lo hi parity
    exact ⟨RamseyC9.Graph.SimplePath.liftInduced f f.injective P⟩
  exact avoid (closes G r E odd large small (by omega) (by omega) route)

#print axioms exclusive
end Erdos556External.C13OddRimOppositeContacts
