module
import all C13PentagonAttachments
import all C13PentagonTerminalContacts
import all C13PentagonOpposite19

/-! Christian Hissibini, private. The terminal cut can be viewed inside
the actual exterior of any one removed pentagon. -/
namespace Erdos556External.C13PentagonTerminalView

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13TerminalSafe (Routes)
open scoped BigOperators
set_option autoImplicit false

theorem realize {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (apart : Disjoint (Set.range r.vertices) (Set.range label)) :
    ∃ E : Exterior G r,∃ f : Fin m ↪ Fin (n-5),f.trans E.label=label := by
  obtain ⟨E,_⟩ := exists_exterior G r (by decide) shorter
  have inExterior (i : Fin m) : outside r (label i) := fun j same=>
    Set.disjoint_left.mp apart ⟨j,same⟩ ⟨i,rfl⟩
  choose preimage agrees using (fun i=>E.exhaustive (label i) (inExterior i))
  have once : Function.Injective preimage := by
    intro i j same
    exact label.injective ((agrees i).symm.trans ((congrArg E.label same).trans (agrees j)))
  let f : Fin m ↪ Fin (n-5) := ⟨preimage,once⟩
  refine ⟨E,f,Function.Embedding.ext ?_⟩
  exact agrees

theorem contacts {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : Disjoint (Set.range r.vertices) (Set.range label))
    (W : Finset (Fin m)) (paths : Routes (relation (G.induced label label.injective)) W [5]) :
    (∑ i∈W,(touches r (label i)).card)≤W.card+(if W.card=1 then 1 else 0) := by
  obtain ⟨E,f,same⟩ := realize G r label shorter apart
  have borrowed : Routes (relation (E.graph.induced f f.injective)) W [5] := by
    change Routes (relation (G.induced (f.trans E.label) (f.trans E.label).injective)) W [5]
    rwa [same]
  obtain ⟨_,_,_,bound⟩ := C13TerminalRimContacts.good_shore G r E f (by decide) (by decide) (by decide)
    shorter avoid W (borrowed 5 List.mem_cons_self)
  change (∑ i∈W,(touches r ((f.trans E.label) i)).card)≤W.card+(if W.card=1 then 1 else 0) at bound
  rwa [same] at bound

theorem closes {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range r.vertices) (Set.range label))
    {x y : Fin m} (first : 0<(touches r (label x)).card) (last : 0<(touches r (label y)).card)
    (paths : ∀ l,7≤l → l≤11 → l%2=1 →
      Nonempty ((relation (G.induced label label.injective)).SimplePath l x y)) :
    G.ContainsCycle 13 := by
  obtain ⟨E,f,same⟩ := realize G r label shorter apart
  have i : 0<E.contact (f x) := by
    change 0<(touches r ((f.trans E.label) x)).card
    rwa [same]
  have j : 0<E.contact (f y) := by
    change 0<(touches r ((f.trans E.label) y)).card
    rwa [same]
  apply C13PentagonAttachments.close G r E i j
  intro l lo hi parity
  have p := paths l lo hi parity
  rw [←same] at p
  obtain ⟨path⟩ : Nonempty ((relation (E.graph.induced f f.injective)).SimplePath l x y) := p
  exact ⟨RamseyC9.Graph.SimplePath.liftInduced f f.injective path⟩

set_option pp.fullNames true in
#check @closes
#print axioms contacts
#print axioms closes

end Erdos556External.C13PentagonTerminalView
