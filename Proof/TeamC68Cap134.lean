module
import all TeamC68Base

namespace Erdos556External.TeamC68Cap134

open RamseyC9 ExteriorBlockReduction TeamC68Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 134) (absent : ¬ ContainsExact G 68) : G.edgeCount≤4455 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 68 := by
    by_contra no
    have bound := TeamC68BlockSum.circumference_bound G no
      (fun _ block => TeamC68LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 69 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=68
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
  · apply TeamC68Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC68Hamiltonian.hamiltonian TeamC68Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC68Cap134
