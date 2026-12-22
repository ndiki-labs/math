module
import all C39DeparturePlan
import all C30AugmentedBlockRoutes
import all C39SecondEar36

namespace Erdos556External.C39Departure

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem route_or_small_components {V : Type u} [Fintype V] {s d links p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (plan : C39DeparturePlan.PathPlan s d links p)
    (size : Fintype.card V=s-1) (minimum : ∀ v,d-1 ≤ degree G.Adj v)
    (absent : ¬Extends P)
    (connected : ∀ D : Set V,D.ncard < links-1 → (G.induce Dᶜ).Connected) :
    (∃ i j : Fin (p+1),i.val+8 ≤ j.val ∧ j.val ≤ i.val+plan.width ∧
      ∃ q : Nat,3 ≤ q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  have available (D : Set V) (h : D.ncard < plan.threshold-1) : (G.induce Dᶜ).Connected :=
    connected D (h.trans_le (Nat.sub_le_sub_right plan.connected 1))
  have positive : 0 < plan.threshold-1 := by have := plan.large;omega
  have room : plan.threshold-1 ≤ p+1 := by have := plan.fits;omega
  rcases plan.ear with ⟨stock,regular⟩|⟨hp,hd,hs,ht,hb⟩
  case inr =>
    subst p
    subst d
    have strong : 18≤links := ht ▸ plan.connected
    rcases C30ExteriorRecruit.recruit G minimum (by decide : 3≤15) P (by decide) absent with
        ⟨D,high⟩|small
    · obtain ⟨S,covers,apart,safe⟩ := C39SecondEar36.support G P D high minimum (by omega)
        (fun A few=>connected A (by omega)) absent
      exact Or.inl (C30SafeSupportRoutes.route_from_safe_support G available P S apart safe positive
        (by rw [ht];exact covers) room plan.wide plan.departs)
    exact Or.inr small
  rcases regular with old|new
  · rcases C30ExteriorRecruit.recruit G minimum (show 3 ≤ plan.block by have := plan.blockLarge;omega)
      P plan.margin absent with ⟨B,_⟩|small
    · exact Or.inl (C50ExteriorCyclicRoutes.route_from_block G available P B
        plan.blockLarge positive old room plan.wide plan.departs)
    exact Or.inr small
  exact C30AugmentedBlockRoutes.route_or_small_components G P minimum absent plan.margin
    plan.blockLarge stock positive room plan.wide plan.departs (stock:= (d-1)-(p+2)/2) (by have := plan.stockFit;omega) (size.symm ▸ new) available

#print axioms route_or_small_components
end Erdos556External.C39Departure
