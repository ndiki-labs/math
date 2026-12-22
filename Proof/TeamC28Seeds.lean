module
import all TeamC28Base

/-! Exceptional starting bounds for the C32 exterior-block induction. -/
namespace Erdos556External.TeamC28Seeds

open RamseyC9 ExteriorBlockReduction TeamC28SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤55)
    (dense : NearQuarter 0 G) (edgeMinimum : 27*(n-1)<2*G.edgeCount) :
    ContainsExact G 28 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 29 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=28
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC28Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC28Hamiltonian.hamiltonian TeamC28Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order54 (G : Graph 54) (absent : ¬ContainsExact G 28) : G.edgeCount≤715 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order55 (G : Graph 55) (absent : ¬ContainsExact G 28) : G.edgeCount≤730 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order54
#check order55
#print axioms order54
#print axioms order55

end Erdos556External.TeamC28Seeds
