module
import all RamseyC12.Colouring

namespace RamseyC12

/-- The graph class used by the frozen hereditary argument. -/
def Admissible (G : Graph n) : Prop :=
  ¬ ContainsC12 G ∧ ¬ G.HasIndependentSet 17

theorem admissible_induced (G : Graph n) (h : Admissible G)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    Admissible (G.induced f hf) :=
  ⟨c12_free_induced G h.1 f hf, no_independent17_induced G h.2 f hf⟩

def MinimalAbove (F : Nat → Nat) (G : Graph n) : Prop :=
  F n < G.edgeCount ∧
    ∀ (m : Nat) (f : Fin m → Fin n) (hf : Function.Injective f),
      m < n → (G.induced f hf).edgeCount ≤ F m

/-- Well-founded descent retains an explicit embedding into the input graph. -/
theorem exists_minimal_induced (F : Nat → Nat) (n : Nat) (G : Graph n)
    (ha : Admissible G) (hd : F n < G.edgeCount) :
    ∃ (m : Nat) (f : Fin m → Fin n) (hf : Function.Injective f),
      m ≤ n ∧ Admissible (G.induced f hf) ∧ MinimalAbove F (G.induced f hf) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ (m : Nat) (f : Fin m → Fin n) (hf : Function.Injective f),
        m < n ∧ F m < (G.induced f hf).edgeCount
    · obtain ⟨m, f, hf, hm, hd'⟩ := smaller
      obtain ⟨k, g, hg, hk, hkA, hkM⟩ :=
        ih m hm (G.induced f hf) (admissible_induced G ha f hf) hd'
      exact ⟨k, f ∘ g, hf.comp hg, by omega, hkA, hkM⟩
    · refine ⟨n, id, fun _ _ h => h, Nat.le_refl _, ha, hd, ?_⟩
      intro m f hf hm
      apply Nat.le_of_not_lt
      intro hbad
      exact smaller ⟨m, f, hf, hm, hbad⟩

/-- Small-order graph bounds remain an explicit mathematical premise. -/
def SmallOrderBound (F : Nat → Nat) : Prop :=
  ∀ (n : Nat) (G : Graph n), n ≤ 22 → Admissible G → G.edgeCount ≤ F n

theorem minimal_order_ge23 (F : Nat → Nat) (small : SmallOrderBound F)
    (G : Graph n) (ha : Admissible G) (hm : MinimalAbove F G) : 23 ≤ n := by
  by_cases hn : n ≤ 22
  · have := small n G hn ha
    have := hm.1
    omega
  · omega

/-- Vertex deletion gives the degree floor from its exact edge-count identity.
The combinatorial proof of this identity is a separate obligation. -/
theorem degree_floor_of_deletion (F : Nat → Nat) (G : Graph n)
    (hm : MinimalAbove F G) (hn : 0 < n)
    (hmono : F (n - 1) ≤ F n)
    (f : Fin (n - 1) → Fin n) (hf : Function.Injective f) (degree : Nat)
    (partition : G.edgeCount = (G.induced f hf).edgeCount + degree) :
    F n - F (n - 1) + 1 ≤ degree := by
  have hsmall := hm.2 (n - 1) f hf (by omega)
  have hbig := hm.1
  omega

end RamseyC12
