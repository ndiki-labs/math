module
import all C13ActualGirth
import all C13RimExterior
import all C13TerminalCutNumbers

/-! Christian Hissibini, private. A numerical step is recruited from a
shortest odd cycle of the actual surviving induced graph. -/
namespace Erdos556External.C13TerminalRemoval

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim C13RimExterior C13OddRimBudget
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13TerminalCutNumbers
open scoped BigOperators
set_option autoImplicit false

theorem cap {n k : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (odd : k%2=1) (large : 5≤k) (shorter : MissingShorterOdd G k) :
    (∑ i,E.contact i)≤2*(n-k) := by
  have edgeCap := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>E.cap odd large shorter i)
  simpa [Nat.mul_comm] using edgeCap

theorem lift_avoid {n k j : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (avoid : ¬G.ContainsCycle j) : ¬E.graph.ContainsCycle j := by
  rintro ⟨f,once,links⟩
  exact avoid ⟨E.label ∘ f,E.label.injective.comp once,links⟩

theorem recruit (f : Frame) (G : Graph f.left) (use : f.edges≤G.edgeCount)
    (previous : ∀ j∈f.removed,MissingShorterOdd G j)
    (triangleFree : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (odd : ¬(relation G).Bipartite) :
    ∃ g,∃ r : Rim G g,∃ E : Exterior G r,
      g≤f.left ∧ 5≤g ∧ g%2=1 ∧ MissingShorterOdd G g ∧ nextAllowed f g=true ∧
      (step f g).edges≤E.graph.edgeCount ∧
      G.edgeCount≤g+(∑ i,E.contact i)+E.graph.edgeCount ∧
      (∀ j∈(step f g).removed,MissingShorterOdd E.graph j) := by
  obtain ⟨g,lo,parity,⟨r⟩,shorter⟩ := C13ActualGirth.actual_shortest_odd G odd
  have fits : g≤f.left := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
  have large : 5≤g := by
    by_contra! small
    exact triangleFree g parity small (exactRim G r)
  have not13 : g≠13 := fun h=>avoid (h ▸ exactRim G r)
  have order : ∀ j∈f.removed,j≤g := by
    intro j hj
    by_contra! no
    exact previous j hj g parity no (exactRim G r)
  have mantle := physical G r parity large shorter ((f.left-g)*(f.left-g)/4) (fun H free=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (free 3 (by decide) (by omega))))
  have allowed : nextAllowed f g=true := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true ⟨large,fits,parity,not13,use.trans mantle⟩,
      List.all_eq_true.mpr (fun j hj=>decide_eq_true (order j hj))⟩
  obtain ⟨E,ledger⟩ := exists_exterior G r parity shorter
  have crossing := cap E parity large shorter
  refine ⟨g,r,E,fits,large,parity,shorter,allowed,?_,ledger,?_⟩
  · change f.edges-g-2*(f.left-g)≤E.graph.edgeCount
    omega
  intro j hj
  rcases List.mem_append.mp hj with old | added
  · exact fun k parity less=>E.missing shorter k parity (less.trans_le (order j old))
  have same := List.mem_singleton.mp added
  subst j
  exact E.missing shorter

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C13TerminalRemoval
