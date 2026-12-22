module
import all C13TerminalRemoval

/-! Christian Hissibini, private. Actual successive induced deletions
of shortest odd cycles, ending on the terminal bipartition. -/
namespace Erdos556External.C13TerminalChain

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior C13OddRimBudget
open C12ShortCircumference (relation)
open C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false

inductive Chain : {n : Nat} → (G : Graph n) → (m : Nat) → (Fin m ↪ Fin n) → List Nat → Prop
  | stop {n : Nat} (G : Graph n) : Chain G n (Function.Embedding.refl _) []
  | cut {n k m : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
      {label : Fin m ↪ Fin (n-k)} {lengths : List Nat}
      (odd : k%2=1) (large : 5≤k) (shorter : MissingShorterOdd G k)
      (edges : G.edgeCount≤k+(∑ i,E.contact i)+E.graph.edgeCount)
      (rest : Chain E.graph m label lengths) : Chain G m (label.trans E.label) (k::lengths)

def origin (n g : Nat) : List Frame := [step ⟨n,floorAt n,[]⟩ g]

private theorem grow (n g : Nat)
    (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49))
    (fuel : Nat) :
    ∀ (d : Nat) (f : Frame),d+fuel=3 → f.removed.length=d+1 →
    f∈reachable d (origin n g) →
    ∀ G : Graph f.left, f.edges≤G.edgeCount →
      (∀ j∈f.removed,MissingShorterOdd G j) →
      MissingShorterOdd G 5 → ¬G.ContainsCycle 13 →
      ∃ e : Frame,∃ label : Fin e.left ↪ Fin f.left,∃ trail : List Nat,
        Chain G e.left label trail ∧ e.removed=f.removed++trail ∧
        e∈reachable 3 (origin n g) ∧ e.edges≤(G.induced label label.injective).edgeCount ∧
        (relation (G.induced label label.injective)).Bipartite := by
  induction fuel with
  | zero =>
    intro d f counts length inside
    have eq : d=3 := by omega
    have visible : f∈reachable 4 (origin n g) := by
      rw [eq] at inside
      exact retain f (origin n g) 3 inside
    have max := depth n g domain f visible
    omega
  | succ fuel ih =>
    intro d f counts length inside G dense previous without avoid
    by_cases terminal : (relation G).Bipartite
    · let label : Fin f.left ↪ Fin f.left := Function.Embedding.refl _
      refine ⟨f,label,[],Chain.stop G,by simp,?_,?_,terminal⟩
      · have reach := fill f (origin n g) d (fuel+1) inside
        simpa only [counts] using reach
      exact dense
    obtain ⟨k,r,E,fits,large,odd,shorter,allowed,nextDense,edges,nextPrevious⟩ :=
      C13TerminalRemoval.recruit f G dense previous without avoid terminal
    have newCounts : d+1+fuel=3 := by omega
    have newLength : (step f k).removed.length=(d+1)+1 := by simp [C13TerminalCutNumbers.step,length]
    have newSeen := extend f (origin n g) d k inside allowed fits
    obtain ⟨e,label,trail,chain,indexes,endSeen,endDense,parts⟩ :=
      ih (d+1) (step f k) newCounts newLength newSeen E.graph nextDense nextPrevious
        (fun j parity less=>E.missing shorter j parity (less.trans_le large))
        (C13TerminalRemoval.lift_avoid E avoid)
    refine ⟨e,label.trans E.label,k::trail,Chain.cut E odd large shorter edges chain,?_,endSeen,?_,parts⟩
    · simpa [C13TerminalCutNumbers.step,List.append_assoc] using indexes
    exact endDense

theorem recruit {n g : Nat} (G : Graph n) (r : Rim G g)
    (domain : (g=5 ∧ 37≤n ∧ n≤40) ∨ (g=7 ∧ 41≤n ∧ n≤49))
    (shorter : MissingShorterOdd G g) (dense : floorAt n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) :
    ∃ e : Frame,∃ label : Fin e.left ↪ Fin n,
      Chain G e.left label e.removed ∧ e.removed.head?=some g ∧ e∈reachable 3 (origin n g) ∧
      e.edges≤(G.induced label label.injective).edgeCount ∧
      (relation (G.induced label label.injective)).Bipartite := by
  classical
  have large : 5≤g := by rcases domain with h|h <;> omega
  have odd : g%2=1 := by rcases domain with h|h <;> omega
  obtain ⟨E,ledger⟩ := exists_exterior G r odd shorter
  have crossing := C13TerminalRemoval.cap E odd large shorter
  let f := step ⟨n,floorAt n,[]⟩ g
  have enough : f.edges≤E.graph.edgeCount := by
    change floorAt n-g-2*(n-g)≤E.graph.edgeCount
    omega
  have previous : ∀ j∈f.removed,MissingShorterOdd E.graph j := by
    intro j hj
    have h : j=g := List.mem_singleton.mp hj
    subst j
    exact E.missing shorter
  have first : MissingShorterOdd E.graph 5 :=
    fun j parity less=>E.missing shorter j parity (by omega)
  obtain ⟨e,label,trail,chain,seq,seen,endDense,endBipartite⟩ :=
    grow n g domain 3 0 f (by decide) (by simp [f,C13TerminalCutNumbers.step]) (List.mem_singleton_self _) E.graph
      enough previous first (C13TerminalRemoval.lift_avoid E avoid)
  have indexes : e.removed=g::trail := by simpa [f,C13TerminalCutNumbers.step] using seq
  exact ⟨e,label.trans E.label,indexes.symm ▸ Chain.cut E odd large shorter ledger chain,
    (by simp [indexes]),seen,endDense,endBipartite⟩

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C13TerminalChain
