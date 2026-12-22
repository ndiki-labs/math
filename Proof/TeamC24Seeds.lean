module
import all TeamC24Base

/-! Exceptional starting bounds for the C24 exterior-block induction. -/
namespace Erdos556External.TeamC24Seeds

open RamseyC9 ExteriorBlockReduction TeamC24SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤47)
    (dense : NearQuarter 0 G) (edgeMinimum : 23*(n-1)<2*G.edgeCount) :
    ContainsExact G 24 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 25 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=24
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC24Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC24Hamiltonian.hamiltonian TeamC24Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order46 (G : Graph 46) (absent : ¬ContainsExact G 24) : G.edgeCount≤517 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order47 (G : Graph 47) (absent : ¬ContainsExact G 24) : G.edgeCount≤530 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order46
#check order47
#print axioms order46
#print axioms order47

end Erdos556External.TeamC24Seeds
