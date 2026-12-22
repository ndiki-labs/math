module
public meta import Lean.PrivateName
import all C13Hamiltonian14
import all C13HamiltonianPairRemainder

/-! Christian Hissibini, private. The fixed-length Hamiltonian
lemma needed by Brandt's descent, with length thirteen throughout.
The near-spanning cycles, omitted vertices and resulting cuts are
all obtained in the same physical graph. -/
namespace Erdos556External.C13HamiltonianTarget

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 13) : G.ContainsCycle 13 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

theorem exact : C13BrandtDescent.HamiltonianInput := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases atTarget : n=13
    · rwa [←atTarget]
    by_cases smallEven : n=14
    · subst n
      exact C13Hamiltonian14.exact G odd (by omega) hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := C13HamiltonianOneOutside.cap G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFact% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        (brandtDescentFact% Erdos556External.C13BrandtDescent.step_density)
          (n-1) G.edgeCount (G.degreeIn (List.finRange n) a) J.edgeCount (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · obtain ⟨K⟩ := C13HamiltonianBipartiteRemainder.cut J (by omega) hJ bip remDense
        exact avoid (C13HamiltonianBipartiteRemainder.one G R.vertices a range odd K)
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian found dense
    by_cases n15 : n=15
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 13 from (show n-2=13 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · obtain ⟨K⟩ := C13HamiltonianBipartiteRemainder.cut J (by omega) hJ bip remDense
      exact avoid (C13HamiltonianPairRemainder.bipartite_cycle G (by omega) P odd K)
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

#print axioms exact
end Erdos556External.C13HamiltonianTarget
