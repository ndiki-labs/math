module
import all TeamC34Base

/-! Exceptional starting bounds for the C36 exterior-block induction. -/
namespace Erdos556External.TeamC34Seeds

open RamseyC9 ExteriorBlockReduction TeamC34SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤67)
    (dense : NearQuarter 0 G) (edgeMinimum : 33*(n-1)<2*G.edgeCount) :
    ContainsExact G 34 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 35 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=34
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC34Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC34Hamiltonian.hamiltonian TeamC34Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order66 (G : Graph 66) (absent : ¬ContainsExact G 34) : G.edgeCount≤1072 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order67 (G : Graph 67) (absent : ¬ContainsExact G 34) : G.edgeCount≤1090 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order66
#check order67
#print axioms order66
#print axioms order67

end Erdos556External.TeamC34Seeds
