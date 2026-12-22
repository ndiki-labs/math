module
public meta import Lean.PrivateName
import all OddHFSOneOutside
import all OddHFSBipartiteRemainder
import all NearQuarterCycleDescent

/-! Private extension of Christian Hissibini's C13 Hamiltonian argument.
For the odd target 2*k+5, only the order 2*k+6 boundary remains as an input. -/
namespace Erdos556External.OddHFSInduction

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "oddHFSDescentFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m target : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle target) : G.ContainsCycle target := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

def Boundary (k : Nat) : Prop :=
  ∀ G : Graph (2*k+6), ¬(relation G).Bipartite →
    (2*k+5)*(2*k+5)+4<4*G.edgeCount → G.ContainsCycle (2*k+6) →
    G.ContainsCycle (2*k+5)

theorem exact {k : Nat} (atLeast : 5≤k) (base : Boundary k) :
    NearQuarterCycleDescent.HamiltonianInput (2*k+5) := by
  classical
  intro n G large odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases atTarget : n=2*k+5
    · rwa [←atTarget]
    by_cases smallEven : n=2*k+6
    · subst n
      rw [show 2*k+6-1=2*k+5 by omega] at dense
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := OddHFSOneOutside.cap G R (by omega : n=(n-1)+1)
        (by omega) (by omega) a outside avoid
      have payment := (oddHFSDescentFact% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        (oddHFSDescentFact% Erdos556External.C13BrandtDescent.step_density)
          (n-1) G.edgeCount (G.degreeIn (List.finRange n) a) J.edgeCount (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · obtain ⟨K⟩ := C13HamiltonianBipartiteRemainder.cut J (by omega) hJ bip remDense
        exact avoid (OddHFSBipartiteRemainder.one (k:=k) G R.vertices a range odd K (by omega) (by omega))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) bip remDense hJ))
    obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian found dense
    by_cases n15 : n=2*k+7
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle (2*k+5) from (show n-2=2*k+5 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · obtain ⟨K⟩ := C13HamiltonianBipartiteRemainder.cut J (by omega) hJ bip remDense
      exact avoid (OddHFSBipartiteRemainder.two (k:=k) G (by omega) P odd K (by omega) (by omega))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) bip remDense hJ))

theorem target125 (base : Boundary 60) : NearQuarterCycleDescent.HamiltonianInput 125 :=
  exact (by decide) base

theorem target127 (base : Boundary 61) : NearQuarterCycleDescent.HamiltonianInput 127 :=
  exact (by decide) base

#print axioms exact
#print axioms target125
#print axioms target127
end Erdos556External.OddHFSInduction
