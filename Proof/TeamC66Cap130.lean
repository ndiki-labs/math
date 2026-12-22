module
import all TeamC66Base

namespace Erdos556External.TeamC66Cap130

open RamseyC9 ExteriorBlockReduction TeamC66Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 130) (absent : ¬ ContainsExact G 66) : G.edgeCount≤4192 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 66 := by
    by_contra no
    have bound := TeamC66BlockSum.circumference_bound G no
      (fun _ block => TeamC66LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 67 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=66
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
  · apply TeamC66Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC66Hamiltonian.hamiltonian TeamC66Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC66Cap130
