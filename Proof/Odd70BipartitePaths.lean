module
public meta import Lean.PrivateName
import all Odd70Advance
import all Erdos556External.OddAdaptiveBipartitePaths

/-! Christian Hissibini, private. Prescribe both ends of a path in the
actual late bipartition. Each extension preserves those endpoints
and the bipartite parity forces the increment to be two. -/
namespace Erdos556External.Odd70BipartitePaths

open SimpleGraph Erdos556.OddWindows BipartiteLayerTransport TwoPathExtension
set_option autoImplicit false

macro "odd70BipartiteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptiveBipartitePaths name.getId))

theorem exact_path {V : Type} [Fintype V] {m δ sectors target : Nat} (G : SimpleGraph V)
    (lower : 70≤m) (upper : m≤71) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5) (order : 4*m+1≤Fintype.card V)
    (stock : Odd70RampLateAdvance.degreeFloor m sectors≤δ)
    (surplus : Fintype.card V+Odd70RampLateAdvance.surplus sectors+15≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<8*sectors+1 → (G.induce Sᶜ).Connected)
    (part : V→Bool) (proper : ∀ x y,G.Adj x y → part x≠part y)
    (lo : 6≤target) (hi : target≤2*m-1)
    (x y : V) (different : x≠y) (wanted : parity (part x) (part y) target) :
    ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
  classical
  have available : 17≤Odd70RampLateAdvance.surplus sectors := by
    rcases choice with rfl | rfl | rfl <;> decide
  have triangleFree (a b c : V) (ab : G.Adj a b) (ac : G.Adj a c) : ¬G.Adj b c := by
    intro bc
    have one := proper _ _ ab
    have two := proper _ _ ac
    have three := proper _ _ bc
    cases ea : part a <;> cases eb : part b <;> cases ec : part c <;>
      simp [ea,eb,ec] at one two three
  have connectedSeed (S : Set V) (few : S.ncard<25) : (G.induce Sᶜ).Connected := by
    apply connected S
    rcases choice with rfl | rfl | rfl <;> omega
  obtain ⟨p,pLow,pHigh,P,first,last⟩ :=
    (odd70BipartiteFact% Erdos556External.OddAdaptiveBipartitePaths.short_seed)
      G minimum (by omega) connectedSeed part proper x y different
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
      obtain ⟨step,positive,two,R,head,tail⟩ := Odd70Advance.extend G lower upper choice (by omega) stock (by omega) (by omega)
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

end Erdos556External.Odd70BipartitePaths
