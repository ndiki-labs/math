module
import all TeamC56Base

namespace Erdos556External.TeamC56Cap110

open RamseyC9 ExteriorBlockReduction TeamC56Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 110) (absent : ¬ ContainsExact G 56) : G.edgeCount≤2997 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 56 := by
    by_contra no
    have bound := TeamC56BlockSum.circumference_bound G no
      (fun _ block => TeamC56LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 57 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=56
    · subst c
      exact (absent ⟨cycle,injective,rim⟩).elim
    exact ⟨c,by omega,cycle,injective,rim⟩
  have initial : NearQuarter G := by
    unfold NearQuarter
    omega
  obtain ⟨s,labels,inj,sizeLow,sizeHigh,dense,terminal⟩ :=
    exists_terminal_induced G initial over
  apply absent
  apply exact_cycle_of_induced G labels inj
  by_cases sides : BoolBipartite (G.induced labels)
  · apply TeamC56Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC56Hamiltonian.hamiltonian TeamC56Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC56Cap110
