module
public meta import Lean.PrivateName
import all C13CommonStop

/-! Christian Hissibini, private. Below order sixteen, the same terminal
argument supplies the kernel whenever no eligible edge can contract. -/
namespace Erdos556External.C13ShortStop

open SimpleGraph RamseyC9 C13StabilityRecruitment C13RimGeometry C13F0Transport
open C13ContractibleEdge (contracted)
open C13StabilitySeparator
open ActualOddBase (labelled)
open scoped Classical
set_option autoImplicit false

private theorem short_rim {n : Nat} (G : Graph n) (lower : 13≤n)
    (connected : G.IsTwoConnected) (ceiling : ¬G.HasCycleAtLeast 13)
    (dense : 5*n-12<G.edgeCount) :
    ∃ rim : Fin 12 → Fin n, Function.Injective rim ∧ ∀ i,G.Adj (rim i) (rim (cycleStep i 1)) := by
  classical
  have lowerCycle : G.HasCycleAtLeast 12 := by
    by_contra missing
    have limit := KopylovEven.kopylov_even (m:=6) G (by decide) (by omega) connected missing
    norm_num [Nat.choose] at limit
    omega
  obtain ⟨length,lo,rim,injective,edges⟩ := lowerCycle
  have exactLength : length=12 := by
    by_contra other
    exact ceiling ⟨length,by omega,rim,injective,edges⟩
  subst length
  exact ⟨rim,injective,edges⟩


macro "c13LabelledFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13LabelledRim name.getId))

private theorem actual_short_rim {V : Type} [Fintype V] (G : SimpleGraph V)
    (large : 13≤Fintype.card V) (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (dense : 5*Fintype.card V-12<G.edgeSet.ncard) : Nonempty (Rim G) := by
  classical
  have edges := SelectedDegreeBudget.labelled_edges G
  rw [←G.coe_edgeFinset,Set.ncard_coe_finset] at dense
  obtain ⟨p,once,steps⟩ := short_rim (labelled G) large
    ((c13LabelledFact% Erdos556External.C13LabelledRim.two_connected) G (by omega) deletion) ((c13LabelledFact% Erdos556External.C13LabelledRim.no_long_cycle) G ceiling) (edges.symm ▸ dense)
  let e := Fintype.equivFin V
  have next (i : Fin 12) : RamseyC9.cycleStep i 1=i+1 := by
    apply Fin.ext
    rfl
  refine ⟨⟨⟨e.symm ∘ p,e.symm.injective.comp once⟩,?_⟩⟩
  intro i
  have step := steps i
  rw [next] at step
  exact step


private theorem no_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (high : Fintype.card V≤19) (dense : 5*Fintype.card V-12<G.edgeSet.ncard)
    (minDegree : ∀ v,6≤(G.neighborSet v).ncard) : NoThreeComponents G := by
  intro x y ne a b c ab ac bc
  classical
  let D := ({x,y} : Set V)ᶜ
  let J := AfterCut G x y
  let f (v : D) : Fin 4 :=
    if J.connectedComponentMk v=J.connectedComponentMk a then 1 else
    if J.connectedComponentMk v=J.connectedComponentMk b then 2 else 3
  let part (v : V) : Fin 4 := if h : v∈D then f ⟨v,h⟩ else 0
  have fpos (w : D) : f w≠0 := by unfold f; split <;> (first | decide | (split <;> decide))
  have boundary : ({v : V | part v=0} : Set V)=({x,y} : Set V) := by
    ext v
    by_cases h : v∈D
    · exact iff_of_false (by simpa [part,h] using fpos ⟨v,h⟩) h
    have other : v∈({x,y} : Set V) := Set.notMem_compl_iff.mp h
    exact iff_of_true (by simp [part,h]) other
  have equation (w : D) : part w.val=f w := by
    unfold part
    rw [dite_eq_left w.property]
  have ba : J.connectedComponentMk b≠J.connectedComponentMk a := ab.symm
  have ca : J.connectedComponentMk c≠J.connectedComponentMk a := ac.symm
  have cb : J.connectedComponentMk c≠J.connectedComponentMk b := bc.symm
  have nonempty (i : Fin 4) (notZero : i≠0) : ∃ v,part v=i := by
    have opts : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases opts with rfl|rfl|rfl
    · exact ⟨a.val,by rw [equation (a : D)]; unfold f; exact ite_eq_left rfl⟩
    · refine ⟨b.val,?_⟩
      rw [equation (b : D)]
      unfold f
      rw [ite_eq_right ba,ite_eq_left rfl]
    refine ⟨c.val,?_⟩
    rw [equation (c : D)]
    unfold f
    rw [ite_eq_right ca,ite_eq_right cb]
  have localRule (u v : V) (edge : G.Adj u v) :
      part u=0 ∨ part v=0 ∨ part u=part v := by
    by_cases hu : u∈D
    · by_cases hv : v∈D
      · have e : J.Adj ⟨u,hu⟩ ⟨v,hv⟩ := edge
        have eq := ConnectedComponent.connectedComponentMk_eq_of_adj e
        exact Or.inr (Or.inr (by simp only [part,dite_eq_left hu,dite_eq_left hv,f,eq]))
      exact Or.inr (Or.inl (by simp [part,hv]))
    exact Or.inl (by simp [part,hu])
  exact no_partition G high dense minDegree part (boundary ▸ Set.ncard_pair ne) nonempty localRule


theorem minimum_at_stop {V : Type} [Fintype V] (G : SimpleGraph V) (room : 4≤Fintype.card V)
    (deletion : DeletionConnected G) (stopped : ¬Admissible G) :
    ∀ v,6≤(G.neighborSet v).ncard := by
  classical
  intro x
  by_contra! low
  obtain ⟨y,edge,connected⟩ := C13ContractibleEdge.exists_preserving_contraction G room deletion x
  let common := ({v : V | G.Adj x v ∧ G.Adj y.val v} : Set V)
  have included : insert y.val common⊆G.neighborSet x := by
    rintro z (eq|paired)
    · exact eq.symm ▸ edge
    exact paired.1
  have fresh : y.val∉common := fun both=>G.irrefl both.2
  have count := Set.ncard_le_ncard included
  rw [Set.ncard_insert_of_notMem fresh] at count
  exact stopped ⟨x,y,edge,by change common.ncard≤4;omega,connected⟩

theorem short_stop {V : Type} [Fintype V] (G : SimpleGraph V)
    (lower : 13≤Fintype.card V) (upper : Fintype.card V≤19)
    (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (dense : 5*Fintype.card V-12<G.edgeSet.ncard) (stopped : ¬Admissible G) :
    Nonempty (Kernel G) := by
  have minimum := minimum_at_stop G (by omega) deletion stopped
  obtain ⟨R⟩ := actual_short_rim G lower deletion ceiling dense
  exact C13CommonStop.from_rim G (by omega) deletion ceiling stopped
    (no_three G upper dense minimum) R minimum

#print axioms short_stop
end Erdos556External.C13ShortStop
