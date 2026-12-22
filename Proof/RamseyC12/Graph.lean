module
import Std
import Lean.Elab.Tactic.Omega

namespace RamseyC12

/-- Finite simple graph; edges are counted once, with the smaller endpoint first. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => u < v).map fun v => (u, v)

def Graph.edgeCount (G : Graph n) : Nat :=
  ((pairs n).filter fun e => G.adj e.1 e.2).length

def Graph.induced (G : Graph n) (f : Fin m → Fin n)
    (_hf : Function.Injective f) : Graph m where
  adj u v := G.adj (f u) (f v)
  symm u v := G.symm (f u) (f v)
  loopless u := G.loopless (f u)

def Graph.ContainsCycle (G : Graph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧
    ∀ i j : Fin k, j.val = (i.val + 1) % k → G.adj (f i) (f j) = true

abbrev ContainsC12 (G : Graph n) := G.ContainsCycle 12

theorem cycle_of_induced (G : Graph n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (hc : (G.induced f hf).ContainsCycle k) :
    G.ContainsCycle k := by
  obtain ⟨c, hi, he⟩ := hc
  exact ⟨f ∘ c, hf.comp hi, he⟩

theorem c12_free_induced (G : Graph n) (h : ¬ ContainsC12 G)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    ¬ ContainsC12 (G.induced f hf) :=
  fun hc => h (cycle_of_induced G f hf hc)

def Graph.HasIndependentSet (G : Graph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧
    ∀ i j, G.adj (f i) (f j) = false

theorem independent_of_induced (G : Graph n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (h : (G.induced f hf).HasIndependentSet k) :
    G.HasIndependentSet k := by
  obtain ⟨c, hi, he⟩ := h
  exact ⟨f ∘ c, hf.comp hi, he⟩

theorem no_independent17_induced (G : Graph n) (h : ¬ G.HasIndependentSet 17)
    (f : Fin m → Fin n) (hf : Function.Injective f) :
    ¬ (G.induced f hf).HasIndependentSet 17 :=
  fun hc => h (independent_of_induced G f hf hc)

end RamseyC12
