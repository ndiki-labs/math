module
import all C13Order46Numbers

/-! Christian Hissibini, private. Retain the first pentagon and the
entire chain of actual induced removals at block order 47. -/
namespace Erdos556External.C13Order47Chain

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior C13OddRimBudget
open C12ShortCircumference (relation)
open C13TerminalChain C13TerminalCutNumbers
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def frames : List Frame := (reachable 9 (origin 47 5)).eraseDups

private theorem depth_audit : frames.all (fun f => decide (f.removed.length ≤ 9)) = true := by
  decide +kernel

theorem depth (f : Frame) (seen : f ∈ reachable 9 (origin 47 5)) :
    f.removed.length ≤ 9 :=
  of_decide_eq_true (List.all_eq_true.mp depth_audit f (List.mem_eraseDups.mpr seen))

private theorem grow (fuel : Nat) :
    ∀ (d : Nat) (f : Frame),d+fuel=9 → f.removed.length=d+1 →
    f∈reachable d (origin 47 5) →
    ∀ G : Graph f.left, f.edges≤G.edgeCount →
      (∀ j∈f.removed,MissingShorterOdd G j) →
      MissingShorterOdd G 5 → ¬G.ContainsCycle 13 →
      (d=0 → ¬(relation G).Bipartite) →
      ∃ e : Frame,∃ label : Fin e.left ↪ Fin f.left,∃ trail : List Nat,
        Chain G e.left label trail ∧ e.removed=f.removed++trail ∧
        e∈reachable 9 (origin 47 5) ∧ 2≤e.removed.length ∧ e.edges≤(G.induced label label.injective).edgeCount ∧
        (relation (G.induced label label.injective)).Bipartite := by
  induction fuel with
  | zero =>
    intro d f counts length inside
    have eq : d=9 := by omega
    have visible : f∈reachable 9 (origin 47 5) := by
      rw [eq] at inside
      exact inside
    have max := depth f visible
    omega
  | succ fuel ih =>
    intro d f counts length inside G dense previous without avoid afterFirst
    by_cases terminal : (relation G).Bipartite
    · let label : Fin f.left ↪ Fin f.left := Function.Embedding.refl _
      refine ⟨f,label,[],Chain.stop G,by simp,?_,?_,?_,terminal⟩
      · have reach := fill f (origin 47 5) d (fuel+1) inside
        simpa only [counts] using reach
      · have more : 1≤d := by by_contra! zero; exact afterFirst (by omega) terminal
        omega
      exact dense
    obtain ⟨k,r,E,fits,large,odd,shorter,allowed,nextDense,edges,nextPrevious⟩ :=
      C13TerminalRemoval.recruit f G dense previous without avoid terminal
    have newCounts : d+1+fuel=9 := by omega
    have newLength : (step f k).removed.length=(d+1)+1 := by simp [C13TerminalCutNumbers.step,length]
    have newSeen := extend f (origin 47 5) d k inside allowed fits
    obtain ⟨e,label,trail,chain,indexes,endSeen,count,endDense,parts⟩ :=
      ih (d+1) (step f k) newCounts newLength newSeen E.graph nextDense nextPrevious
        (fun j parity less=>E.missing shorter j parity (less.trans_le large))
        (C13TerminalRemoval.lift_avoid E avoid) (fun bad=>(by omega : False).elim)
    refine ⟨e,label.trans E.label,k::trail,Chain.cut E odd large shorter edges chain,?_,endSeen,count,?_,parts⟩
    · simpa [C13TerminalCutNumbers.step,List.append_assoc] using indexes
    exact endDense

theorem recruit (G : Graph 47) (r : Rim G 5)
    (shorter : MissingShorterOdd G 5) (dense : floorAt 47≤G.edgeCount)
    (stable : StableCap (relation G) 20)
    (avoid : ¬G.ContainsCycle 13) :
    ∃ E : Exterior G r,∃ e : Frame,∃ label : Fin e.left ↪ Fin (47-5),∃ trail : List Nat,
      G.edgeCount≤5+(∑ i,E.contact i)+E.graph.edgeCount ∧
      Chain E.graph e.left label trail ∧ e.removed=5::trail ∧
      e∈reachable 9 (origin 47 5) ∧ 2≤e.removed.length ∧ e.edges≤(E.graph.induced label label.injective).edgeCount ∧
      (relation (E.graph.induced label label.injective)).Bipartite := by
  obtain ⟨E,ledger⟩ := exists_exterior G r (by decide) shorter
  have crossing := C13TerminalRemoval.cap E (by decide) (by decide) shorter
  let f := C13TerminalCutNumbers.step ⟨47,floorAt 47,[]⟩ 5
  have enough : f.edges≤E.graph.edgeCount := by
    change floorAt 47-5-2*(47-5)≤E.graph.edgeCount
    omega
  have previous : ∀ j∈f.removed,MissingShorterOdd E.graph j := by
    intro j hj
    have h : j=5 := List.mem_singleton.mp hj
    subst j
    exact E.missing shorter
  obtain ⟨e,label,trail,chain,seq,seen,count,endDense,endBipartite⟩ :=
    grow 9 0 f (by decide) (by simp [f,C13TerminalCutNumbers.step])
      (List.mem_singleton_self _) E.graph enough previous (E.missing shorter)
      (C13TerminalRemoval.lift_avoid E avoid)
      (fun _=>C13SecondOddRim.exterior_nonbipartite G r E (by decide) shorter dense stable avoid ledger)
  have indexes : e.removed=5::trail := by simpa [f,C13TerminalCutNumbers.step] using seq
  exact ⟨E,e,label,trail,ledger,chain,indexes,seen,count,endDense,endBipartite⟩

#print axioms recruit

end Erdos556External.C13Order47Chain
