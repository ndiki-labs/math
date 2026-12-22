module
import all TeamC30Base

/-! Exceptional starting bounds for the C32 exterior-block induction. -/
namespace Erdos556External.TeamC30Seeds

open RamseyC9 ExteriorBlockReduction TeamC30SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤59)
    (dense : NearQuarter 0 G) (edgeMinimum : 29*(n-1)<2*G.edgeCount) :
    ContainsExact G 30 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 31 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=30
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC30Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC30Hamiltonian.hamiltonian TeamC30Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order58 (G : Graph 58) (absent : ¬ContainsExact G 30) : G.edgeCount≤826 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order59 (G : Graph 59) (absent : ¬ContainsExact G 30) : G.edgeCount≤842 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order58
#check order59
#print axioms order58
#print axioms order59

end Erdos556External.TeamC30Seeds
