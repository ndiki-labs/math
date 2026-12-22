module
import all TeamC44Base

namespace Erdos556External.TeamC44Cap86

open RamseyC9 ExteriorBlockReduction TeamC44Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 86) (absent : ¬ ContainsExact G 44) : G.edgeCount≤1827 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 44 := by
    by_contra no
    have bound := TeamC44BlockSum.circumference_bound G no
      (fun _ block => TeamC44LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 45 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=44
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
  · apply TeamC44Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC44Hamiltonian.hamiltonian TeamC44Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC44Cap86
