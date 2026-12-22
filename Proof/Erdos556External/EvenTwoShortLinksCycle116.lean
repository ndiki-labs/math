module
import all Erdos556External.EvenTwoShortLinks116
import all Erdos556External.BicycleCyclePair
import all Erdos556External.LayerRoutes

/-! Christian Hissibini. Close the two real length-two links with
two prescribed simple component paths and transport the cycle. -/
namespace Erdos556External.EvenTwoShortLinksCycle116

open SimpleGraph Erdos556 RamseyC9 EvenRelaxedCore116 EvenSeparatorStructure116
open EvenTwoShortLinks116 LayerRoutes Erdos556.OddWindows Erdos556External.ActualOddBase
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false
universe u

theorem closes_cycle {k : Nat} {colour : Erdos556.EdgeColouring (8*k-3)}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) (links : TwoShortLinks cut)
    {a b : Nat} (p : ComponentPath cut.A.toSimpleGraph a links.a₁ links.a₂)
    (q : ComponentPath cut.B.toSimpleGraph b links.b₂ links.b₁)
    (exactLength : a+b+4=2*k) : MonochromaticCycle (2*k) colour := by
  classical
  let W := {v : Fin (8*k-3) // v∈K.vertices}
  letI : Fintype W := Fintype.ofFinite W
  let G : SimpleGraph W := coreGraph K
  let H := labelled G
  let e := Fintype.equivFin W
  let s : W := links.s.val
  let t : W := links.t.val
  have different : s≠t := fun h => links.cutDistinct (Subtype.ext h)
  let P := SeparatorGeometry.componentRoute p
  let Q := SeparatorGeometry.componentRoute q
  have sFreshP : s∉List.ofFn (fun i => (p.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness p h; miss links.s.property
  have tFreshP : t∉List.ofFn (fun i => (p.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness p h; miss links.t.property
  have sFreshQ : s∉List.ofFn (fun i => (q.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness q h; miss links.s.property
  have tFreshQ : t∉List.ofFn (fun i => (q.path.vertex i).val.val) :=
    fun h => let ⟨miss,_⟩ := SeparatorGeometry.side_witness q h; miss links.t.property
  obtain ⟨forward⟩ := attach_two_ends P s t sFreshP tFreshP different
    links.firstA (SimpleGraph.Adj.symm links.secondA)
  obtain ⟨backward⟩ := attach_two_ends Q t s tFreshQ sFreshQ (Ne.symm different)
    links.secondB (SimpleGraph.Adj.symm links.firstB)
  let first : H.SimplePath (a+2) (e s) (e t) :=
    (BicycleCyclePair.labelledPath G forward.path).reframe
      (congrArg e forward.starts) (congrArg e forward.ends)
  let second : H.SimplePath (b+2) (e t) (e s) :=
    (BicycleCyclePair.labelledPath G backward.path).reframe
      (congrArg e backward.starts) (congrArg e backward.ends)
  have cycle : H.HasCycleLength ((a+2)+(b+2)) := by
    apply H.cycle_of_two_paths first second (by omega) (by omega)
    intro i j beforeI beforeJ collide
    have equal : forward.path.vertex i=backward.path.vertex j := e.injective collide
    have atLeft := forward.inside i
    have atRight := backward.inside j
    rw [←equal] at atRight
    by_cases isS : forward.path.vertex i=s
    · have endB : second.vertex j=e s := congrArg e (equal.symm.trans isS)
      have index := second.injective (endB.trans second.last.symm)
      have val := congrArg Fin.val index
      change j.val=b+2 at val
      omega
    by_cases isT : forward.path.vertex i=t
    · have endA : first.vertex i=e t := congrArg e isT
      have index := first.injective (endA.trans first.last.symm)
      have val := congrArg Fin.val index
      change i.val=a+2 at val
      omega
    have leftList : forward.path.vertex i∈List.ofFn (fun z => (p.path.vertex z).val.val) := by
      simpa only [List.mem_cons,isS,isT,false_or] using atLeft
    have rightList : forward.path.vertex i∈List.ofFn (fun z => (q.path.vertex z).val.val) := by
      simpa only [List.mem_cons,isS,isT,false_or] using atRight
    obtain ⟨_,belongsA⟩ := SeparatorGeometry.side_witness p leftList
    obtain ⟨_,belongsB⟩ := SeparatorGeometry.side_witness q rightList
    exact cut.distinct (belongsA.symm.trans belongsB)
  rw [show (a+2)+(b+2)=2*k by omega] at cycle
  obtain ⟨v,once,rim⟩ := cycle
  refine ⟨fun i => (e.symm (v i)).val,?_,blue,?_⟩
  · intro i j same
    exact once (e.symm.injective (Subtype.ext same))
  · intro i
    exact (rim i).2

#check closes_cycle
#print axioms closes_cycle

end Erdos556External.EvenTwoShortLinksCycle116
