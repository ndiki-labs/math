module
import all C30AugmentedBlockRoutes

/-! Christian Hissibini, private. Nine arrivals on fourteen positions
force an exact separation of eight. The block of size eight uses the
single additional arrival supported by the exterior stock bound. -/
namespace Erdos556External.C16DepartureEight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem route {V : Type u} [Fintype V] {p δ k : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<k → (G.induce Dᶜ).Connected)
    (links : 9≤k) (dense : Fintype.card V+1≤4*δ) (stock : 12≤δ)
    (exactP : p=13) :
    (∃ i j : Fin (p+1),i.val+8=j.val ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  subst p
  have reach : EvenCyclicDepartureCapacity.Enough 13 8 9 := by decide +kernel
  rcases C30AugmentedBlockRoutes.route_or_small_components
      (arrivals:=9) (threshold:=8) (width:=8) (stock:=δ-7) G P minimum absent
      (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      reach (by omega) (by omega) (fun D h=>network D (h.trans_le links)) with
    ⟨i,j,gap,near,q,lo,Q,apart,enter,leave⟩|small
  · exact Or.inl ⟨i,j,by omega,q,lo,Q,apart,enter,leave⟩
  exact Or.inr small

#print axioms route
end Erdos556External.C16DepartureEight
