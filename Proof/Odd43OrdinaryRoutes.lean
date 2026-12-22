module
import all Odd67Routes
import all OddNineSpacing
import all OddSelectExteriorRoutes

namespace Erdos556External.Odd43OrdinaryRoutes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def width (p : Nat) : Nat := if 48≤p ∧ p≤49 then 9 else Odd67Routes.width p

theorem components_or_route {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (start : 13≤p) (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : p+6≤4*(δ-25))
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) :
    (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) ∨
    ∃ i j : Fin (p+1), (i.val + 8 ≤ j.val) ∧ (j.val ≤ i.val + width p) ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  by_cases exceptional : 48≤p ∧ p≤49
  · rw [width,ite_eq_left exceptional]
    rcases EvenExteriorBlock.recruit (threshold:=26) G minimum
      (by omega) P margin absent with ⟨⟨block⟩⟩ | small
    · exact Or.inr (OddSelectExteriorRoutes.route_from_block G connected P block
        (by decide) (by omega) (OddNineSpacing.select exceptional.2))
    exact Or.inl small
  rw [width,ite_eq_right exceptional]
  exact Odd67Routes.components_or_route G start minimum margin connected P absent

#print axioms components_or_route
end Erdos556External.Odd43OrdinaryRoutes
