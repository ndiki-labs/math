module
import all TeamC20Base

/-! Exceptional starting bounds for the C20 exterior-block induction. -/
namespace Erdos556External.TeamC20Seeds

open RamseyC9 ExteriorBlockReduction TeamC20SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤39)
    (dense : NearQuarter 0 G) (edgeMinimum : 19*(n-1)<2*G.edgeCount) :
    ContainsExact G 20 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 21 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=20
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC20Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC20Hamiltonian.hamiltonian TeamC20Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order38 (G : Graph 38) (absent : ¬ContainsExact G 20) : G.edgeCount≤351 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order39 (G : Graph 39) (absent : ¬ContainsExact G 20) : G.edgeCount≤362 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order38
#check order39
#print axioms order38
#print axioms order39

end Erdos556External.TeamC20Seeds
