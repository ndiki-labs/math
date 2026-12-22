module
import all Odd67Routes

/-! A wider admissible span permits a smaller retained route count
in the triangle-free branch of the shorter odd departures. -/
namespace Erdos556External.Odd35OrdinaryRoutes23
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def routes (_m : Nat) : Nat := 23
def links (m : Nat) : Nat := routes m+1

theorem link_floor (m : Nat) : 24≤links m := by unfold links routes;omega
theorem route_floor (m : Nat) : 17≤routes m := by unfold routes;omega
theorem route_roof (m : Nat) : routes m≤23 := by unfold routes;omega

def threshold (m p : Nat) : Nat := min (routes m+1) (p+2)
def width (m p : Nat) : Nat :=
  let stock := threshold m p-1
  if shortCapacity p<stock then 8 else max 14 ((p-(stock-1))/((stock-1)/8)+1)

private def Geometry (m : Nat) : Prop :=
  ∀ p : Fin (2*m-1), 17≤p.val →
    8≤width m p.val ∧ Enough p.val (width m p.val) (threshold m p.val-1)

private theorem geometry (m : Nat) (lo : 35≤m) (hi : m≤35) : Geometry m := by
  unfold Geometry
  rcases (show m=35 by omega) with rfl
  decide +kernel

theorem enough {m p : Nat} (lo : 35≤m) (hi : m≤35) (start : 17≤p) (last : p≤2*m-2) :
    8≤width m p ∧ Enough p (width m p) (threshold m p-1) :=
  geometry m lo hi ⟨p,by omega⟩ start

theorem components_or_route {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lo : 35≤m) (hi : m≤35) (start : 17≤p) (last : p≤2*m-2)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : p+6≤4*(δ-routes m))
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) :
    (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) ∨
    ∃ i j : Fin (p+1), (i.val + 8 ≤ j.val) ∧ (j.val ≤ i.val + width m p) ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  have count : threshold m p-1≤routes m := by unfold threshold;omega
  have enoughThreshold : 7≤threshold m p := by
    have floor := route_floor m
    unfold threshold
    omega
  have estimate : p+6≤4*(δ-(threshold m p-1)) :=
    margin.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left count _))
  rcases EvenExteriorBlock.recruit (threshold := threshold m p) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ⟨wide,spaced⟩ := enough lo hi start last
    exact Or.inr (EvenAdaptiveExteriorRoutes.route_from_block G
      (fun D few=>connected D (few.trans_le count)) P block enoughThreshold
      (Nat.min_le_right _ _) wide spaced)
  exact Or.inl small


#print axioms components_or_route
end Erdos556External.Odd35OrdinaryRoutes23
