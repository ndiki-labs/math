module
public meta import Lean.PrivateName
import all OddFlexibleAdvance
import all Erdos556External.OddAdaptiveBipartitePaths

/-! Adapted from Odd60BipartitePaths. The seeding lemma requires a surplus of 20, and extension only 17. Prescribe both ends of a path in the
actual late bipartition. Each extension preserves those endpoints
and the bipartite parity forces the increment to be two. -/
namespace Erdos556External.OddFlexibleBipartiteLatePaths

open SimpleGraph Erdos556.OddWindows BipartiteLayerTransport TwoPathExtension
set_option autoImplicit false

macro "oddFlexibleSeedPath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptiveBipartitePaths name.getId))

theorem exact_path {V : Type} [Fintype V] {m δ target : Nat} (G : SimpleGraph V)
    (lower : 38≤m) (upper : m≤64) (order : 4*m+1≤Fintype.card V)
    (stock : m+7≤δ)
    (surplus : Fintype.card V+20≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected)
    (part : V→Bool) (proper : ∀ x y,G.Adj x y → part x≠part y)
    (lo : 6≤target) (hi : target≤2*m-1)
    (x y : V) (different : x≠y) (wanted : parity (part x) (part y) target) :
    ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
  classical
  have triangleFree (a b c : V) (ab : G.Adj a b) (ac : G.Adj a c) : ¬G.Adj b c := by
    intro bc
    have one := proper _ _ ab
    have two := proper _ _ ac
    have three := proper _ _ bc
    cases ea : part a <;> cases eb : part b <;> cases ec : part c <;>
      simp [ea,eb,ec] at one two three
  obtain ⟨p,pLow,pHigh,P,first,last⟩ :=
    (oddFlexibleSeedPath% Erdos556External.OddAdaptiveBipartitePaths.short_seed)
      G minimum (by omega) connected part proper x y different
  have go : ∀ d k : Nat,target-k=d → 3≤k → k≤target →
      ∀ Q : Path G.Adj (k+1), Q.vertex ⟨0,by omega⟩=x → Q.vertex ⟨k,by omega⟩=y →
        ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k distance long fits Q starts ends
      by_cases atTarget : k=target
      · subst k
        exact ⟨Q,starts,ends⟩
      obtain ⟨step,positive,two,R,head,tail⟩ := OddFlexibleAdvance.extend G lower upper (by omega) (by omega) (by omega) (by omega)
        minimum connected (Or.inr triangleFree) Q long
      have beforeParity := BipartiteShortPaths.path_parity G part proper Q
      have afterParity := BipartiteShortPaths.path_parity G part proper R
      rw [starts,ends] at beforeParity
      rw [head,tail,starts,ends] at afterParity
      unfold parity at beforeParity afterParity wanted
      have increment : step=2 := by omega
      subst step
      have below : k+2≤target := by omega
      exact ih (target-(k+2)) (by omega) (k+2) rfl (by omega) below R
        (head.trans starts) (tail.trans ends)
  exact go (target-p) p rfl pLow (by omega) P first last

#print axioms exact_path

end Erdos556External.OddFlexibleBipartiteLatePaths
