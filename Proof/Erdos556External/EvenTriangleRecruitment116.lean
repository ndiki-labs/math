module
import all Erdos556External.EvenTriangleCutBudget
import all Erdos556External.EvenRelaxedReduction116
import all Erdos556External.BipartiteJacksonConsumer
import all Erdos556External.ActualFamilyEdgeCount

/-! Christian Hissibini. Bind the four-cycle argument to the exact
hereditary core of the real colouring at the relaxed even threshold. -/
namespace Erdos556External.EvenTriangleRecruitment116

open Erdos556 RamseyC9 SimpleGraph EvenRelaxedCore116
open EvenTriangleCutBudget (EvenPathBudget)
open scoped BigOperators Classical
set_option autoImplicit false

private theorem actual_edges {N k : Nat} {colour : Erdos556.EdgeColouring N}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3} (H : Core k colour symmetric blue) :
    ((coreGraph H).edgeFinset.card : Nat) = (colourGraph colour symmetric blue).edgeCountIn H.vertices :=
  ActualFamilyEdgeCount.eq_edgeCountIn (colourGraph colour symmetric blue) H.vertices H.distinct

/-- Given the exact needed bipartite path theorem, only the actual small-cut
obstruction survives in the qualified even reduction. -/
theorem recruit_small_cut {k : Nat} (large : 116≤k)
    (colour : Erdos556.EdgeColouring (8*k-3)) (symmetric : ∀ x y,colour x y=colour y x)
    (absence : ¬ MonochromaticCycle (2*k) colour) (budget : EvenPathBudget.{0} (k-2)) :
    ∃ blue : Fin 3,∃ H : Core k colour symmetric blue,EvenRelaxedReduction116.SmallCut H := by
  classical
  obtain ⟨blue,H,outcome⟩ := EvenRelaxedReduction116.recruit_obstruction large colour symmetric absence
  refine ⟨blue,H,?_⟩
  rcases outcome with small | noTriangle
  · exact small
  exfalso
  let V := ↥({v : Fin (8*k-3) | v∈H.vertices})
  let G : SimpleGraph V := coreGraph H
  have size : Fintype.card V=H.vertices.length := by
    have labelled : Fintype.card V=Fintype.card {v : Fin (8*k-3) // v∈H.vertices} :=
      Fintype.card_congr (Equiv.refl V)
    exact labelled.trans (ActualCoreComponents.family_order H.vertices H.distinct)
  have limit : Fintype.card V≤8*k-3 := by rw [size]; exact H.upper
  have base : EvenRelaxedCore116.base k≤H.vertices.length := by unfold EvenRelaxedCore116.base; have h := H.lower; omega
  have dense : EvenTriangleRamp116.ramp k (Fintype.card V) < (G.edgeFinset.card : ℚ) := by
    have same : G.edgeSet.ncard=(coreGraph H).edgeSet.ncard := rfl
    have edges : G.edgeFinset.card=(colourGraph colour symmetric blue).edgeCountIn H.vertices := by
      simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using same.trans
        (show (coreGraph H).edgeSet.ncard=(colourGraph colour symmetric blue).edgeCountIn H.vertices by
          simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using actual_edges H)
    rw [size,edges]
    have source : (ceiling k H.vertices.length : ℚ) <
        ((colourGraph colour symmetric blue).edgeCountIn H.vertices : ℚ) := by exact_mod_cast H.above
    exact (EvenTriangleRamp116.below_actual_ceiling large base).trans_lt source
  have noCycle : ¬ (ActualOddBase.labelled G).HasCycleLength (2*k) := by
    rintro ⟨vertices,injective,rim⟩
    let actual : Fin (2*k) → Fin (8*k-3) := fun i => ((Fintype.equivFin V).symm (vertices i)).val
    apply absence
    refine ⟨actual,?_,blue,?_⟩
    · intro i j same
      apply injective
      apply (Fintype.equivFin V).symm.injective
      exact Subtype.ext same
    · intro i
      exact (rim i).2
  exact EvenTriangleCutBudget.contradiction G large limit dense budget noTriangle noCycle

/-- This composes the exact two still-open connected GRS cases with the
actual colouring. Finishing both cases leaves only the small separators. -/
theorem small_cut_from_degree_steps {k : Nat} (large : 116≤k)
    (colour : Erdos556.EdgeColouring (8*k-3)) (symmetric : ∀ x y,colour x y=colour y x)
    (absence : ¬ MonochromaticCycle (2*k) colour)
    (jackson : BipartiteJacksonConsumer.CoveringCycles.{0})
    (balanced : BipartiteGRSReduction.BalancedStep.{0} (k-2)) :
    ∃ blue : Fin 3,∃ H : Core k colour symmetric blue,EvenRelaxedReduction116.SmallCut H := by
  have positive : 0<k-2 := by omega
  apply recruit_small_cut large colour symmetric absence
  intro W _ _ graph _ part proper forbidden
  exact BipartiteGRSReduction.from_degree_steps positive
    (BipartiteJacksonConsumer.unbalanced_step positive jackson) balanced graph part proper forbidden

#check recruit_small_cut
#check small_cut_from_degree_steps
#print axioms recruit_small_cut
#print axioms small_cut_from_degree_steps

end Erdos556External.EvenTriangleRecruitment116
