module
public meta import Lean.PrivateName
import all TeamC62OneOutside
import all TeamC62Bipartite
import all C13HamiltonianPairRemainder

/-! Private Erdős #556 collaboration under Christian Hissibini.
Reuse both HFS predecessor constructions and the dense bipartite
closure. Only the odd Hamiltonian boundary at order 63 is assumed. -/
namespace Erdos556External.TeamC62Hamiltonian

open RamseyC12 C12RostaFrame C12ShortCircumference
set_option autoImplicit false

macro "brandtDescentFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtDescent name.getId))
macro "teamBipartiteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamC62Bipartite name.getId))

def Base63 : Prop :=
  ∀ G : Graph 63, ¬ (relation G).Bipartite →
    62*62+4 < 4*G.edgeCount → G.ContainsCycle 63 → G.ContainsCycle 62

private theorem identity_rim {n m : Nat} (G : Graph n) (R : Rim G m) :
    (G.induced R.vertices R.vertices.injective).ContainsCycle m :=
  ⟨id,Function.injective_id,fun i j next=>R.follows i j next⟩

private theorem transport {n m : Nat} (G : Graph n) (E : Fin m↪Fin n)
    (cycle : (G.induced E E.injective).ContainsCycle 62) : G.ContainsCycle 62 := by
  obtain ⟨f,once,links⟩ := cycle
  exact ⟨E∘f,E.injective.comp once,links⟩

private theorem dense_spanning_bipartite {n : Nat} (G : Graph n)
    (large : 63≤n) (limit : n≤123) (bip : (relation G).Bipartite)
    (dense : (n-1)*(n-1)+4<4*G.edgeCount) (full : G.ContainsCycle n) :
    G.ContainsCycle 62 := by
  have density : TeamC62Descent.NearQuarter (relation G) := by
    unfold TeamC62Descent.NearQuarter
    rwa [edge_count G]
  obtain ⟨cycle,distinct,rim⟩ := (C12RimSplice.exact_iff G).mpr full
  have internal : (relation G).HasCycleAtLeast 63 := ⟨n,large,cycle,distinct,rim⟩
  exact (C12RimSplice.exact_iff G).mp
    (TeamC62Bipartite.bipartite (relation G) large limit density bip internal)

theorem on_boolean (base : Base63) :
    ∀ {n : Nat} (G : Graph n), 63≤n → n≤123 →
    ¬ (relation G).Bipartite → (n-1)*(n-1)+4<4*G.edgeCount →
    G.ContainsCycle n → G.ContainsCycle 62 := by
  classical
  intro n G large limit odd dense hamiltonian
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=63
    · subst n
      exact base G odd dense hamiltonian
    by_contra avoid
    by_cases found : G.ContainsCycle (n-1)
    · obtain ⟨f,once,links⟩ := found
      let R : Rim G (n-1) := ⟨⟨f,once⟩,links⟩
      let J := G.induced R.vertices R.vertices.injective
      obtain ⟨a,range⟩ := C13HamiltonianPredecessors.one G (by omega) R
      have outside : a∉Set.range R.vertices := fun h=>(range a).mp h rfl
      have degree := TeamC62OneOutside.cap G R (by omega : n=(n-1)+1)
        (by omega) a outside avoid
      have payment := (brandtDescentFact% Erdos556External.C13BrandtDescent.remove_edge_count)
        G a R.vertices range
      have remDense : (n-1-1)*(n-1-1)+4<4*J.edgeCount :=
        Order144Arithmetic.preserve_after_low_degree_deletion
          (n:=n-1) (by omega) dense degree payment
      have hJ := identity_rim G R
      by_cases bip : (relation J).Bipartite
      · exact avoid (transport G R.vertices
          (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
      exact avoid (transport G R.vertices
        (ih (n-1) (by omega) J (by omega) (by omega) bip remDense hJ))
    obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian found dense
    by_cases n74 : n=64
    · have cycle := C12RimSplice.exactRim G P.retained
      exact avoid (show G.ContainsCycle 62 from (show n-2=62 by omega) ▸ cycle)
    let J := G.induced P.retained.vertices P.retained.vertices.injective
    have remDense := C13HamiltonianPairRemainder.density G (by omega) P found odd dense
    have hJ := identity_rim G P.retained
    by_cases bip : (relation J).Bipartite
    · exact avoid (transport G P.retained.vertices
        (dense_spanning_bipartite J (by omega) (by omega) bip remDense hJ))
    exact avoid (transport G P.retained.vertices
      (ih (n-2) (by omega) J (by omega) (by omega) bip remDense hJ))

theorem hamiltonian (base : Base63) : TeamC62Descent.HamiltonianInput := by
  classical
  intro n G large limit density nonbip full
  let H := (teamBipartiteFact% Erdos556External.TeamC62Bipartite.boolean) G
  have same : relation H=G := by
    dsimp only [H,C12ShortCircumference.relation]
    cases G
    congr 1
    funext x y
    apply propext
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have fullH : H.ContainsCycle n := (C12RimSplice.exact_iff H).mp (same.symm ▸ full)
  have odd : ¬(relation H).Bipartite := by
    rw [same]
    exact nonbip
  have denseH : (n-1)*(n-1)+4<4*H.edgeCount := by
    rw [←edge_count H,same]
    exact density
  exact same ▸ (C12RimSplice.exact_iff H).mpr
    (on_boolean base H large limit odd denseH fullH)

theorem exceptional_cap (base : Base63) (G : RamseyC9.Graph 123)
    (absent : ¬ ExteriorBlockReduction.ContainsExact G 62) : G.edgeCount≤3722 :=
  TeamC62Bipartite.exceptional_cap (hamiltonian base) G absent

#print axioms on_boolean
#print axioms exceptional_cap

end Erdos556External.TeamC62Hamiltonian
