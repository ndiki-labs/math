module
import all C28SecondEar
import all C30ExteriorRecruit

namespace Erdos556External.C28AugmentedDeparture

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
set_option autoImplicit false
universe u

theorem route_or_small_components {V : Type u} [Fintype V]
    {p arrivals threshold width δ stock : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ ≤ degree G.Adj v) (absent : ¬Extends P)
    (margin : p+5≤4*(δ-(threshold-1))) (large : 7 ≤ threshold)
    (arrive : arrivals ≤ threshold+2) (positive : 0 < arrivals) (room : arrivals ≤ p+1)
    (wide : 8 ≤ width) (enough : EvenCyclicDepartureCapacity.Enough p width arrivals)
    (stockFit : stock+(p+2)/2≤δ) (stockPositive : 1≤stock)
    (budget : Fintype.card V < p+1+threshold+1+(threshold-3)*stock)
    (lo : 16≤p) (hi : p≤25)
    (connected : ∀ S : Set V,S.ncard < arrivals → (G.induce Sᶜ).Connected) :
    (∃ i j : Fin (p+1),i.val+8 ≤ j.val ∧ j.val ≤ i.val+width ∧
      ∃ q : Nat,3 ≤ q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  rcases C30ExteriorRecruit.recruit G minimum (show 3 ≤ threshold by omega) P margin absent with
    ⟨D,high⟩|small
  · obtain ⟨S,covered,apart,safe⟩ :=
      C28SecondEar.support G P D large arrive high minimum absent stockFit stockPositive budget margin lo hi
    exact Or.inl (C30SafeSupportRoutes.route_from_safe_support G connected
      P S apart safe positive covered room wide enough)
  exact Or.inr small

#print axioms route_or_small_components
end Erdos556External.C28AugmentedDeparture
