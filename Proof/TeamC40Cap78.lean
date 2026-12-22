module
import all TeamC40Base

namespace Erdos556External.TeamC40Cap78

open RamseyC9 ExteriorBlockReduction TeamC40Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 78) (absent : ¬ ContainsExact G 40) : G.edgeCount≤1501 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 40 := by
    by_contra no
    have bound := TeamC40BlockSum.circumference_bound G no
      (fun _ block => TeamC40LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 41 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=40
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
  · apply TeamC40Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC40Hamiltonian.hamiltonian TeamC40Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC40Cap78
