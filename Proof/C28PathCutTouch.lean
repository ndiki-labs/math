module
import all C32ShortBoundaryBridge

namespace Erdos556External.C28PathCutTouch

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

/-- A path vertex touches every exterior component if deleting the other path vertices leaves a connected graph. -/
theorem touches {V : Type u} [Fintype V] {p links : Nat} (G : SimpleGraph V)
    (network : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (small : p+1≤links) (i : Fin (p+1)) (a : Outside P) :
    ∃ b : Outside P,(GraphPathComponents.outsideGraph G P).Reachable a b ∧
      G.Adj (P.vertex i) b.val := by
  classical
  let W : Set V := Set.range P.vertex
  let D : Set V := W \ {P.vertex i}
  have point : P.vertex i∈W := ⟨i,rfl⟩
  have pathCard : W.ncard=p+1 := by
    rw [show W=Set.range P.vertex from rfl,Set.ncard_range_of_injective P.injective,Nat.card_fin]
  have cutCard : D.ncard=p := by
    have h := Set.ncard_sdiff_singleton_of_mem point
    change D.ncard=W.ncard-1 at h
    omega
  let G' := G.induce Dᶜ
  have conn : G'.Connected := network D (by omega)
  have outside (x : Outside P) : x.val∈Dᶜ := by
    intro hit
    obtain ⟨j,same⟩ := hit.1
    exact x.property j same
  let start : ↥(Dᶜ) := ⟨a.val,outside a⟩
  let finish : ↥(Dᶜ) := ⟨P.vertex i,by simp [D]⟩
  let H := GraphPathComponents.outsideGraph G P
  let contains (v : ↥(Dᶜ)) : Prop := ∃ fresh : ∀ j,P.vertex j≠v.val,H.Reachable a ⟨v.val,fresh⟩
  by_contra! noContact
  have stable (u v : ↥(Dᶜ)) (lo : contains u) (hit : G'.Adj u v) : contains v := by
    obtain ⟨fresh,reachable⟩ := lo
    have edge : G.Adj u.val v.val := hit
    by_cases inside : v.val∈W
    · have same : v.val=P.vertex i := by
        by_contra different
        exact v.property ⟨inside,by simpa only [Set.mem_singleton_iff] using different⟩
      exact (noContact ⟨u.val,fresh⟩ reachable (same ▸ edge.symm)).elim
    have vFresh (j : Fin (p+1)) : P.vertex j≠v.val := fun eq=>inside ⟨j,eq⟩
    have step : H.Adj ⟨u.val,fresh⟩ ⟨v.val,vFresh⟩ := edge
    exact ⟨vFresh,reachable.trans step.reachable⟩
  have along {x y : ↥(Dᶜ)} (walk : G'.Walk x y) (begins : contains x) : contains y := by
    induction walk with
    | nil => exact begins
    | cons edge _ ih => exact ih (stable _ _ begins edge)
  obtain ⟨walk⟩ := conn.preconnected start finish
  obtain ⟨fresh,_⟩ := along walk ⟨a.property,SimpleGraph.Reachable.refl a⟩
  exact fresh i rfl

#print axioms touches
end Erdos556External.C28PathCutTouch
