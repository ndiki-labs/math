module
public meta import Lean.PrivateName
import all C7DenseExteriorThreePaths
import all C7EightRimBipartite
import all C13StabilityOnColourBlocks

/-! The order-thirteen cap for a non-bipartite graph without a
seven-cycle. Every return and edge budget refers to its actual labels. -/
namespace Erdos556External.C7OrderThirteenExtremal

open RamseyC9 ExteriorBlockReduction C7EightRimContacts C7HamiltonianSmallTables
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "eightRimDensity%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityOnColourBlocks
    `Erdos556External.C13StabilityOnColourBlocks.density))

private theorem split (G : Graph 13) : G.edgeCount=(core G).edgeCount+
    (exterior G).edgeFinset.card+(∑ u : Fin 5,(contacts G u).card) := by
  classical
  let exteriorList := (List.finRange 5).map outside
  let rimList := (List.finRange 8).map inside
  have layout : (exteriorList++rimList).Perm (List.finRange 13) := by
    dsimp only [exteriorList,rimList]
    decide +kernel
  have complete := (G.edgeCountIn_perm layout)
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at complete
  have edgesOut := G.edgeCountIn_induced outside (List.finRange 5)
  have edgesIn := G.edgeCountIn_induced inside (List.finRange 8)
  rw [Graph.edgeCountIn_finRange] at edgesOut edgesIn
  have converted : (exterior G).edgeFinset.card=(G.induced outside).edgeCount := by
    have math := (eightRimDensity%) (G.induced outside)
    have ident : exterior G=C13StabilityOnColourBlocks.actual (G.induced outside) := rfl
    simpa only [←ident,←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset] using math
  have contact (u : Fin 5) : G.degreeIn rimList (outside u)=(contacts G u).card := by
    unfold Graph.degreeIn rimList
    rw [List.countP_map,List.countP_eq_length_filter,
      ←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
    congr
    ext a
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,
      Function.comp_apply,decide_eq_true_eq,attach]
    exact ⟨G.symmetric,G.symmetric⟩
  have ledger : (exteriorList.map (G.degreeIn rimList)).sum=∑ u : Fin 5,(contacts G u).card := by
    unfold exteriorList
    rw [List.map_map]
    simp only [Function.comp_def,contact]
    simpa using (List.sum_toFinset (fun u : Fin 5=>(contacts G u).card) (List.nodup_finRange 5)).symm
  rw [←edgesOut,←edgesIn,←converted,ledger] at complete
  exact (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,core] using complete.symm)

private theorem core_bound (G : Graph 13) (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) : (core G).edgeCount≤16 ∧
      (14≤(core G).edgeCount → (core G).Bipartite) := by
  have nonbip_cap (mixed : ¬(core G).Bipartite) : (core G).edgeCount≤13 := by
    have noCore : ¬ContainsExact (core G) 7 := fun cycle=>
      absent (exact_cycle_of_induced G inside (Fin.castLEEmb (by decide : 8≤13)).injective cycle)
    exact (smallRimFact% Erdos556External.C7HamiltonianSmall.even_cap)
      (core G) [2,4] (by decide +kernel) (by decide +kernel) ham mixed noCore 13 (by
        intro J Jham Jnone d hd edge
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
        rcases hd with rfl|rfl
        · exact (Jnone (order8_chord2_cycle J Jham edge)).elim
        exact order8_chord4_cap J Jham Jnone edge)
  by_cases bip : (core G).Bipartite
  · exact ⟨Graph.edgeCount_le_quarter_of_bipartite bip,fun _=>bip⟩
  have small := nonbip_cap bip
  exact ⟨small.trans (by decide),fun dense=>by omega⟩

private theorem labelled (G : Graph 13) (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (odd : ¬G.Bipartite) (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9)
    (dense : 34≤G.edgeCount) : False := by
  have pay := split G
  have ⟨cap,parity⟩ := core_bound G ham absent
  by_cases some : ∃ u v,(exterior G).Adj u v
  · have outsideCharge := C7EightRimComponents.ledger G ham absent long some
      (fun C=>C7DenseExteriorThreePaths.for_component C)
    omega
  push Not at some
  have extEmpty : (exterior G).edgeFinset.card=0 := by
    have bot : exterior G=⊥ := by
      ext u v
      exact ⟨fun h=>(some u v h).elim,False.elim⟩
    have empty : (exterior G).edgeFinset=∅ := SimpleGraph.edgeFinset_eq_empty.mpr bot
    rw [empty,Finset.card_empty]
  have spokes : (∑ u : Fin 5,(contacts G u).card)≤20 := by
    have many := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5)))
      fun u _=>C7EightRimContacts.cap G ham absent long u
    simpa using many
  have floor : 14≤(core G).edgeCount := by omega
  exact odd (C7EightRimBipartite.extends_independent G (parity floor) ham floor absent some)

private theorem with_eight (G : Graph 13) (eight : ContainsExact G 8)
    (odd : ¬G.Bipartite) (avoid : ¬ContainsExact G 7)
    (long : ¬G.HasCycleAtLeast 9) (dense : 34≤G.edgeCount) : False := by
  classical
  obtain ⟨f,one,edges⟩ := eight
  let A := Finset.univ.map (⟨f,one⟩ : Fin 8 ↪ Fin 13)
  let B := Finset.univ \ A
  have bCount : B.card=5 := by
    change (Finset.univ \ A).card=5
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [A]
  let p := (Finset.equivFinOfCardEq bCount).symm
  let label (i : Fin 13) := if h : i.val<8 then f ⟨i.val,h⟩ else
    (p ⟨i.val-8,by have := i.isLt;omega⟩).val
  have on_rim (i : Fin 8) : label (inside i)=f i := by
    change (if h : i.val<8 then f ⟨i.val,h⟩ else _)=f i
    rw [dite_eq_left i.isLt]
  have inj : Function.Injective label := by
    intro i j eq
    unfold label at eq
    split at eq <;> split at eq
    · exact Fin.ext (show i.val=j.val from congrArg (fun z : Fin 8=>z.val) (one eq))
    · rename_i hi hj
      let z : Fin 5 := ⟨j.val-8,by have := j.isLt;omega⟩
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp (p z).property).2
      exact (notA (Finset.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,eq⟩)).elim
    · rename_i hi hj
      let z : Fin 5 := ⟨i.val-8,by have := i.isLt;omega⟩
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp (p z).property).2
      exact (notA (Finset.mem_map.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,eq.symm⟩)).elim
    rename_i hi hj
    have same := congrArg Fin.val (p.injective (Subtype.ext eq))
    apply Fin.ext
    change i.val-8=j.val-8 at same
    omega
  let H := G.induced label
  let equiv := Equiv.ofBijective label ⟨inj,Finite.surjective_of_injective inj⟩
  have agrees (i j : Fin 13) : H.Adj (equiv.symm i) (equiv.symm j) ↔ G.Adj i j := by
    change G.Adj (equiv (equiv.symm i)) (equiv (equiv.symm j)) ↔ _
    simp
  have real (i : Fin 8) : (core H).Adj i (cycleStep i 1) := by
    change G.Adj (label (inside i)) (label (inside (cycleStep i 1)))
    have edge := edges i
    rw [show Erdos556.next i=cycleStep i 1 from Fin.ext rfl] at edge
    simpa only [on_rim] using edge
  have hOdd : ¬H.Bipartite := by
    rintro ⟨q,hq⟩
    exact odd ⟨q∘equiv.symm,fun i j e=>hq _ _ ((agrees i j).mpr e)⟩
  have hLong : ¬H.HasCycleAtLeast 9 := by
    rintro ⟨k,atLeast,vertices,distinct,links⟩
    exact long ⟨k,atLeast,label∘vertices,inj.comp distinct,links⟩
  have hDense : 34≤H.edgeCount :=
    ((smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G label inj).symm ▸ dense
  exact labelled H real hOdd
    (fun h=>avoid (exact_cycle_of_induced G label inj h)) hLong hDense

theorem nonbipartite_cap (G : Graph 13) (odd : ¬G.Bipartite)
    (absent : ¬ContainsExact G 7) : G.edgeCount≤33 := by
  by_contra! dense
  obtain ⟨_,long,eight⟩ := C7ThirteenAfterTen.only_eight odd absent (by omega)
  exact with_eight G eight odd absent long (by omega)

#print axioms nonbipartite_cap
end Erdos556External.C7OrderThirteenExtremal
