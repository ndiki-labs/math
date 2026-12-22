module
import all Odd33TriangleEnds
import all Odd33Threshold
import all Odd33UniformLongNumbers
import all Odd33Window56
import all Odd33Window57
import all Odd35ExteriorArrivals

namespace Erdos556External.Odd33WideRoutes
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase PathExtension TwoPathExtension
open Odd33UniformLongNumbers
open scoped Classical
set_option autoImplicit false

theorem components_or_route {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (T : OddBase G 1) (B : Bicycle T p)
    (stock : 41≤δ) (minimum : ∀ v, δ≤degree (G.induce T.deletedᶜ).Adj v)
    (original : ∀ v,42≤degree G.Adj v)
    (noCycle : ¬(labelled G).HasCycleLength 67)
    (connected : ∀ D : Set ↥(T.deletedᶜ),D.ncard<25 → ((G.induce T.deletedᶜ).induce Dᶜ).Connected)
    (long : 17≤p) (roof : p≤64) (absent : ¬Extends B.standardDeleted) :
    (∀ v : Outside B.standardDeleted, Nat.card {w : Outside B.standardDeleted //
      (GraphPathComponents.outsideGraph (G.induce T.deletedᶜ) B.standardDeleted).Reachable v w}≤2) ∨
    ∃ i j : Fin (p+1), (i.val+8≤j.val) ∧ (j.val≤ i.val+width p) ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path (G.induce T.deletedᶜ).Adj (q+1),
        (∀ a b,B.standardDeleted.vertex a≠Q.vertex b) ∧
        (G.induce T.deletedᶜ).Adj (B.standardDeleted.vertex i) (Q.vertex 0) ∧
        (G.induce T.deletedᶜ).Adj (Q.vertex (Fin.last q)) (B.standardDeleted.vertex j) := by
  let H := G.induce T.deletedᶜ
  let P := B.standardDeleted
  by_cases mid : p=54
  · subst p
    change _ ∨ ∃ i j : Fin 55, (i.val+8≤j.val) ∧ (j.val≤ i.val+11) ∧ _
    rcases EvenExteriorBlock.recruit (threshold:=26) H minimum (by decide) P (by omega) absent with
      ⟨⟨block⟩⟩ | small
    · exact Or.inr (OddSelectExteriorRoutes.route_from_block H connected P block
        (by decide) (by decide) (OddWideSpacing.select11 (by decide)))
    exact Or.inl small
  by_cases early : p≤58
  · simp only [width,ite_eq_right mid,ite_eq_left early]
    exact Odd42OrdinaryRoutes.components_or_route H (by omega) minimum (by omega) connected P absent
  simp only [width,ite_eq_right mid,ite_eq_right early]
  have search : Nonempty (EvenExteriorBlock.Block H P 25) ∨
      (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph H P).Reachable v w}≤2) := by
    by_cases middle : p≤62
    · exact EvenExteriorBlock.recruit (threshold:=25) H minimum (by decide) P (by omega) absent
    have positions : p=63 ∨ p=64 := by omega
    exact Odd33Threshold.recruit (threshold:=25) H (by decide) P
      (Odd33TriangleEnds.unique_low G T B positions original noCycle absent)
  rcases search with ⟨⟨block⟩⟩ | small
  · have enough : EvenDepartureSpan.Enough p 14 25 := by
      unfold EvenDepartureSpan.Enough
      split <;> omega
    exact Or.inr (Odd35ExteriorArrivals.route_from_block H connected P block
      (by decide) (by decide) (by omega) block.large (by decide) enough)
  exact Or.inl small

theorem extend_detour {V : Type} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 41≤δ) (density : Fintype.card V+11≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (long : 17≤p) (roof : p≤64) (lo : 7≤q) (hi : q+2≤width p) :
    Extends P ∨ OutsideExtension P Q := by
  by_cases qTen : q=10
  · subst q
    by_cases p56 : p=56
    · subst p
      exact Odd33Window56.extend G minimum stock density P Q apart
    by_cases p57 : p=57
    · subst p
      exact Odd33Window57.extend G minimum stock density P Q apart
    obtain ⟨a,alo,ahi,first,second⟩ := sectors long roof lo hi stock (Or.inl ⟨p56,p57⟩)
    apply OddLongDetoursCharged.extend G minimum P Q apart lo
    refine ⟨a,alo,ahi,by omega,?_⟩
    rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨a,alo,ahi,first,second⟩ := sectors long roof lo hi stock (Or.inr qTen)
  apply OddLongDetoursCharged.extend G minimum P Q apart lo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms components_or_route
#print axioms extend_detour
end Erdos556External.Odd33WideRoutes
