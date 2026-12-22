module
import all TeamC26Base

/-! Exceptional starting bounds for the C32 exterior-block induction. -/
namespace Erdos556External.TeamC26Seeds

open RamseyC9 ExteriorBlockReduction TeamC26SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤51)
    (dense : NearQuarter 0 G) (edgeMinimum : 25*(n-1)<2*G.edgeCount) :
    ContainsExact G 26 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 27 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=26
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC26Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC26Hamiltonian.hamiltonian TeamC26Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order50 (G : Graph 50) (absent : ¬ContainsExact G 26) : G.edgeCount≤612 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order51 (G : Graph 51) (absent : ¬ContainsExact G 26) : G.edgeCount≤626 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order50
#check order51
#print axioms order50
#print axioms order51

end Erdos556External.TeamC26Seeds
