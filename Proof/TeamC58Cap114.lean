module
import all TeamC58Base

namespace Erdos556External.TeamC58Cap114

open RamseyC9 ExteriorBlockReduction TeamC58Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 114) (absent : ¬ ContainsExact G 58) : G.edgeCount≤3220 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 58 := by
    by_contra no
    have bound := TeamC58BlockSum.circumference_bound G no
      (fun _ block => TeamC58LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 59 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=58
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
  · apply TeamC58Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC58Hamiltonian.hamiltonian TeamC58Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC58Cap114
