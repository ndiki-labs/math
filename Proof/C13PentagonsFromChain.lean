module
import all C13PhysicalRims
import all C13PentagonCutMatching

/-! Christian Hissibini, private. Select exactly the pentagons in the
physical cut chain, and apply the full-cut matching bound to them. -/
namespace Erdos556External.C13PentagonsFromChain

open RamseyC12 C12RostaFrame C13TerminalChain C13PhysicalRims
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem range_cast {n a b : Nat} {G : Graph n} (r : Rim G a) (eq : a=b) :
    Set.range ((eq ▸ r : Rim G b).vertices)=Set.range r.vertices := by
  subst b
  rfl

theorem select {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) :
    ∃ family : Fin (lengths.count 5)→Rim G 5,
      (∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) ∧
      (∀ i,Disjoint (Set.range (family i).vertices) (Set.range label)) := by
  obtain ⟨layers,orders,apart,clean⟩ := C13PhysicalRims.layers chain
  let pentagons := layers.filter (fun A=>A.order==5)
  have count : pentagons.length=lengths.count 5 := by
    change (layers.filter (fun A=>A.order==5)).length=lengths.count 5
    rw [←List.countP_eq_length_filter]
    have transfer : (layers.map Layer.order).countP (fun k=>k==5)=
      layers.countP (fun A=>A.order==5) := List.countP_map
    rw [orders] at transfer
    exact transfer.symm
  let row (i : Fin (lengths.count 5)) : Layer G :=
    pentagons[i.val]'(by rw [count];exact i.isLt)
  have inPentagons (i : Fin (lengths.count 5)) : row i∈pentagons := List.getElem_mem _
  have inLayers (i : Fin (lengths.count 5)) : row i∈layers := (List.mem_filter.mp (inPentagons i)).1
  have five (i : Fin (lengths.count 5)) : (row i).order=5 :=
    beq_iff_eq.mp (List.mem_filter.mp (inPentagons i)).2
  let rim (i : Fin (lengths.count 5)) : Rim G 5 := five i ▸ (row i).rim
  have sameRange (i : Fin (lengths.count 5)) :
      Set.range (rim i).vertices=Set.range (row i).rim.vertices := range_cast (row i).rim (five i)
  have rowApart : pentagons.Pairwise separated := apart.filter _
  have ordered (i j : Fin (lengths.count 5)) (lt : i.val<j.val) :
      separated (row i) (row j) := by
    have fitsI : i.val<pentagons.length := by rw [count];exact i.isLt
    have fitsJ : j.val<pentagons.length := by rw [count];exact j.isLt
    exact (List.pairwise_iff_getElem.mp rowApart) i.val j.val fitsI fitsJ lt
  refine ⟨rim,?_,?_⟩
  · intro i j diff
    rw [sameRange,sameRange]
    have distinct : i.val≠j.val := fun eq=>diff (Fin.ext eq)
    rcases lt_or_gt_of_ne distinct with h|h
    · exact ordered i j h
    exact (ordered j i h).symm
  intro i
  rw [sameRange]
  exact clean _ (inLayers i)

theorem full_cuts {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (shorter : C13ShortestOddRim.MissingShorterOdd G 5)
    (avoid : ¬G.ContainsCycle 13) :
    ∃ family : Fin (lengths.count 5)→Rim G 5,
      (∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) ∧
      (∀ i,Disjoint (Set.range (family i).vertices) (Set.range label)) ∧
      (C13PentagonCutMatching.fullGraph family).edgeCount≤lengths.count 5/2 := by
  obtain ⟨family,apart,clean⟩ := select chain
  exact ⟨family,apart,clean,C13PentagonCutMatching.full_cut_bound G family shorter avoid apart⟩

set_option pp.fullNames true in
#check @full_cuts
#print axioms full_cuts

end Erdos556External.C13PentagonsFromChain
