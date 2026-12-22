module
import all TeamC32Base

/-! Exceptional starting bounds for the C32 exterior-block induction. -/
namespace Erdos556External.TeamC32Seeds

open RamseyC9 ExteriorBlockReduction TeamC32SeedPrelude
set_option autoImplicit false

theorem contains {n : Nat} (G : Graph n) (limit : n≤63)
    (dense : NearQuarter 0 G) (edgeMinimum : 31*(n-1)<2*G.edgeCount) :
    ContainsExact G 32 := by
  by_contra absent
  have long := long_cycle G edgeMinimum
  have over : G.HasCycleAtLeast 33 := by
    obtain ⟨c,bound,cycle,distinct,rim⟩ := long
    by_cases exactLength : c=32
    · subst c
      exact (absent ⟨cycle,distinct,rim⟩).elim
    exact ⟨c,by omega,cycle,distinct,rim⟩
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,remaining,terminal⟩ :=
    exists_terminal_induced G (by decide) dense over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases split : BoolBipartite (G.induced labels)
  · apply TeamC32Bipartite.bipartite (G.induced labels) sizeLow remaining split
    rcases terminal with spanning | ⟨_,cycle⟩
    · obtain ⟨vertices,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,vertices,distinct,rim⟩
    · exact cycle
  · exact TeamC32Hamiltonian.hamiltonian TeamC32Base.base (G.induced labels)
      sizeLow (sizeHigh.trans limit) remaining split
      (terminal.resolve_right (fun alternative => split alternative.1))

theorem order62 (G : Graph 62) (absent : ¬ContainsExact G 32) : G.edgeCount≤945 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

theorem order63 (G : Graph 63) (absent : ¬ContainsExact G 32) : G.edgeCount≤962 := by
  by_contra! excess
  exact absent (contains G (by decide) (by unfold NearQuarter; omega) (by omega))

#check order62
#check order63
#print axioms order62
#print axioms order63

end Erdos556External.TeamC32Seeds
