module
import all TeamC36Base

/-! Exceptional starting bounds for the C36 exterior-block induction. -/
namespace Erdos556External.TeamC36Seeds

open RamseyC9 ExteriorBlockReduction TeamC36SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤71)
    (dense : NearQuarter 0 G) (edgeMinimum : 35*(n-1)<2*G.edgeCount) :
    ContainsExact G 36 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 37 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=36
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC36Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC36Hamiltonian.hamiltonian TeamC36Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order70 (G : Graph 70) (absent : ¬ContainsExact G 36) : G.edgeCount≤1207 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order71 (G : Graph 71) (absent : ¬ContainsExact G 36) : G.edgeCount≤1226 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#print axioms order70
#print axioms order71

end Erdos556External.TeamC36Seeds
