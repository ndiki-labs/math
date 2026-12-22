module
public meta import Lean.PrivateName
import all C13Hamiltonian14Data
import all C12RimSplice

/-! Christian Hissibini, private. Close the small even base of
Hamiltonian descent at C13 using the fixed fourteen-cycle. -/
namespace Erdos556External.C13Hamiltonian14

open RamseyC9 ExteriorBlockReduction C13ChordCover
open C13Hamiltonian14Certificate C13Hamiltonian14Data
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "brandNineFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

macro "blocksFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition name.getId))

private theorem noTwo (G : Graph 14) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 13) (a : Fin 14) : ¬G.Adj a (cycleStep a 2) := by
  let position (i : Fin 13) : Fin 14 := (#[0,2,3,4,5,6,7,8,9,10,11,12,13] : Array (Fin 14))[i.val]!
  have once : Function.Injective position := by decide +kernel
  have step : ∀ i, i=0 ∨ cycleStep (position i) 1=position (cycleStep i 1) := by decide +kernel
  intro extra
  apply avoid
  refine ⟨(fun i=>cycleStep a (position i).val),(cycleRotation_injective a).comp once,?_⟩
  intro i
  rcases step i with rfl|regular
  · change G.Adj (cycleStep a 0) (cycleStep a 2)
    have zero : cycleStep a 0=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rwa [zero]
  have eq : cycleStep (cycleStep a (position i).val) 1=cycleStep a (position (cycleStep i 1)).val := by
    rw [cycleStep_add]
    apply Fin.ext
    change (a.val+((position i).val+1))%14=(a.val+(position (cycleStep i 1)).val)%14
    rw [←show ((position i).val+1)%14=(position (cycleStep i 1)).val from congrArg Fin.val regular,Nat.add_mod_mod]
  change G.Adj (cycleStep a (position i).val) (cycleStep a (position (cycleStep i 1)).val)
  rw [←eq]
  exact rim _

private noncomputable def rimPairs : Finset Edge :=
  (Finset.univ : Finset Edge).filter (fun e=>e.1<e.2∧onRim e)

private theorem rimPairsCount : rimPairs.card=14 := by decide +kernel

private theorem count (G : Graph 14) (anchor : Edge) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (adjAnchor : G.Adj anchor.1 anchor.2) (avoid : ¬ContainsExact G 13)
    (rows : List Witness) (crit : Certificate Chord)
    (validRows : rows.all (routeValid anchor chord))
    (validCover : checked (conflict rows) ((List.finRange 63).filter
      (fun i=>chord i≠anchor ∧ ¬banned rows i)) 28 crit) : G.edgeCount≤43 := by
  classical
  let present : Finset Edge := (edgePairs 14).toFinset.filter (fun e=>G.Adj e.1 e.2)
  have countPresent : G.edgeCount=present.card := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter]
    have once := (blocksFact% RamseyC9.edgePairs_nodup) 14
    rw [←List.toFinset_card_of_nodup (once.filter _),List.toFinset_filter]
    simp only [present,decide_eq_true_eq]
  let used : Finset Chord := Finset.univ.filter (fun i=>chord i≠anchor ∧ G.Adj (chord i).1 (chord i).2)
  obtain ⟨noSingles,noPairs⟩ := rules_out G anchor chord rim adjAnchor avoid rows validRows
  have usedUpper : used.card≤28 := by
    apply sound (conflict rows) crit _ 28 used validCover
    · intro i chosen
      obtain ⟨different,edge⟩ := (Finset.mem_filter.mp chosen).2
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,?_⟩
      exact decide_eq_true ⟨different,fun bad=>noSingles i bad edge⟩
    intro i hi j hj
    exact noPairs i j (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hj).2.2
  let rimAnchor := insert anchor rimPairs
  let f : Chord↪Edge := ⟨chord,chordInjective⟩
  have packed : present⊆rimAnchor∪used.map f := by
    intro e mem
    obtain ⟨presentPair,edge⟩ := Finset.mem_filter.mp mem
    have strict : e.1<e.2 := edgePairs_lt_of_mem (List.mem_toFinset.mp presentPair)
    by_cases isAnchor : e=anchor
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl isAnchor))
    by_cases perimeter : onRim e
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,strict,perimeter⟩)))
    have notTwo : ¬jumpTwo e := by
      intro claim
      obtain same|reverse := of_decide_eq_true claim
      · exact noTwo G rim avoid e.1 (same.symm ▸ edge)
      exact noTwo G rim avoid e.2 (reverse.symm ▸ G.symmetric edge)
    obtain ⟨i,found⟩ := chordComplete e strict perimeter notTwo
    exact Finset.mem_union_right _ (Finset.mem_map.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq=>isAnchor (found.symm.trans eq),found.symm ▸ edge⟩,found⟩)
  have cardPacked := Finset.card_le_card packed
  have union := Finset.card_union_le rimAnchor (used.map f)
  rw [Finset.card_map] at union
  have outer : rimAnchor.card≤15 :=
    (Finset.card_insert_le anchor rimPairs).trans (by rw [rimPairsCount])
  omega

theorem exact (G : RamseyC12.Graph 14) (nonbip : ¬(C12ShortCircumference.relation G).Bipartite)
    (dense : 44≤G.edgeCount) (hamiltonian : G.ContainsCycle 14) : G.ContainsCycle 13 := by
  classical
  let H := C12ShortCircumference.relation G
  obtain ⟨f,once,edges⟩ := (C12RimSplice.exact_iff G).mpr hamiltonian
  obtain ⟨labels,distinct,rim,j,low,high,even,link⟩ :=
    (brandNineFact% RamseyC9.Graph.normalized_hamiltonian_cycle)
      (by decide : 10≤14) (by decide : 14%2=0) nonbip f once edges
  let K := H.induced labels
  have full (i : Fin 14) : K.Adj i (cycleStep i 1) := rim i
  have denseK : 44≤K.edgeCount := by
    rw [(brandNineFact% RamseyC9.Graph.edgeCount_of_spanning_labels) H labels distinct,
      C12ShortCircumference.edge_count G]
    exact dense
  by_contra absent
  have avoid : ¬ContainsExact K 13 := by
    rintro ⟨w,wOnce,links⟩
    exact absent ((C12RimSplice.exact_iff G).mp ⟨labels∘w,distinct.comp wOnce,links⟩)
  have jVal : j.val=2 ∨ j.val=4 ∨ j.val=6 := by omega
  have anchor : K.Adj 0 j := link
  rcases jVal with h|h|h
  · have same : j=2 := Fin.ext h
    apply noTwo K full avoid 0
    change K.Adj 0 2
    exact same ▸ anchor
  · have same : j=4 := Fin.ext h
    have cap := count K (0,4) full (same ▸ anchor) avoid rows4 cover4 rows4Valid cover4Valid
    omega
  have same : j=6 := Fin.ext h
  have cap := count K (0,6) full (same ▸ anchor) avoid rows6 cover6 rows6Valid cover6Valid
  omega

#print axioms exact
end Erdos556External.C13Hamiltonian14
