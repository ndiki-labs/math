module
import all TeamC22Base

/-! Exceptional starting bounds for the C22 exterior-block induction. -/
namespace Erdos556External.TeamC22Seeds

open RamseyC9 ExteriorBlockReduction TeamC22SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤43)
    (dense : NearQuarter 0 G) (edgeMinimum : 21*(n-1)<2*G.edgeCount) :
    ContainsExact G 22 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 23 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=22
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC22Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC22Hamiltonian.hamiltonian TeamC22Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order42 (G : Graph 42) (absent : ¬ContainsExact G 22) : G.edgeCount≤430 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order43 (G : Graph 43) (absent : ¬ContainsExact G 22) : G.edgeCount≤442 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order42
#check order43
#print axioms order42
#print axioms order43

end Erdos556External.TeamC22Seeds
