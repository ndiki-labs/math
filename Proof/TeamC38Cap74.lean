module
import all TeamC38Base

namespace Erdos556External.TeamC38Cap74

open RamseyC9 ExteriorBlockReduction TeamC38Descent
set_option autoImplicit false

theorem exceptional_cap
    (G : Graph 74) (absent : ¬ ContainsExact G 38) : G.edgeCount≤1350 := by
  by_contra! edges
  have long : G.HasCycleAtLeast 38 := by
    by_contra no
    have bound := TeamC38BlockSum.circumference_bound G no
      (fun _ block => TeamC38LongCycle.connected_block_bound block)
    omega
  have over : G.HasCycleAtLeast 39 := by
    obtain ⟨c,lower,cycle,injective,rim⟩ := long
    by_cases just : c=38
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
  · apply TeamC38Bipartite.bipartite (G.induced labels) sizeLow (by omega) dense sides
    rcases terminal with spanning | ⟨_,witness⟩
    · obtain ⟨cycle,distinct,rim⟩ := spanning
      exact ⟨s,sizeLow,cycle,distinct,rim⟩
    · exact witness
  · exact TeamC38Hamiltonian.hamiltonian TeamC38Base.base (G.induced labels) sizeLow (by omega) dense sides
      (terminal.resolve_right (fun h => sides h.1))

#check @exceptional_cap
#print axioms exceptional_cap

end Erdos556External.TeamC38Cap74
