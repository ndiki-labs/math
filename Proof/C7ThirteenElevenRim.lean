module
import all C7ThirteenLongRim

/-! An eleven-rim at order thirteen. If there is no twelve-cycle, an
outside vertex cannot contact consecutive rim positions. Together with
the seven-cycle exclusion, this leaves at most three contacts per vertex. -/
namespace Erdos556External.C7ThirteenElevenRim

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7HamiltonianSmallTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev inside (i : Fin 11) : Fin 13 := Fin.castLEEmb (by decide) i

private def outside (i : Fin 2) : Fin 13 := ⟨11+i.val,by have := i.isLt;omega⟩

private def liftPair (e : Edge 11) : Edge 13 := (inside e.1,inside e.2)
private def cross (u : Fin 2) (i : Fin 11) : Edge 13 := (inside i,outside u)
private def rim11 := (rim : List (Edge 11)).map liftPair

private def clip (G : Graph 13) := G.induced inside

private noncomputable def contacts (G : Graph 13) (u : Fin 2) : Finset (Fin 11) := by
  classical
  exact Finset.univ.filter fun i=>EdgePresent G (cross u i)

private theorem ePartition : (edgePairs 13).Perm
    (((edgePairs 11).map liftPair) ++ ((List.finRange 11).map (cross 0)) ++
      ((List.finRange 11).map (cross 1)) ++ [(outside 0,outside 1)]) := by decide +kernel

private theorem count (G : Graph 13) :
    G.edgeCount≤(clip G).edgeCount+(contacts G 0).card+(contacts G 1).card+1 := by
  classical
  have total := ePartition.countP_eq (p:=fun e=>decide (EdgePresent G e))
  rw [List.countP_append,List.countP_append,List.countP_append,
    List.countP_map,List.countP_map,List.countP_map,List.countP_cons,List.countP_nil] at total
  have slice (u : Fin 2) : (List.finRange 11).countP (fun e=>decide (EdgePresent G (cross u e)))=(contacts G u).card := by
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
    congr
    ext i
    simp [contacts]
  have last : (if decide (EdgePresent G (outside 0,outside 1))=true then 1 else 0)≤1 := by
    split <;> decide
  simp only [Nat.zero_add] at total
  change G.edgeCount=(clip G).edgeCount+
    ((List.finRange 11).countP (fun e=>decide (EdgePresent G (cross 0 e))))+
    ((List.finRange 11).countP (fun e=>decide (EdgePresent G (cross 1 e))))+
    (if decide (EdgePresent G (outside 0,outside 1))=true then 1 else 0) at total
  rw [slice,slice] at total
  omega

private theorem rim_edges (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) :
    ∀ e∈rim11,EdgePresent G e := by
  intro e h
  obtain ⟨p,loc,rfl⟩ := List.mem_map.mp h
  exact rim_present (clip G) ham p loc

private def short_loop (a : Fin 11) (u : Fin 2) : Word 13 :=
  ((List.range 6).map (fun d=>inside (cycleStep a d)))++[outside u]

private theorem short_loop_checked : ∀ a u,
    Seven (short_loop a u) (cross u a :: cross u (cycleStep a 5) :: rim11) := by decide +kernel

private def grown (a : Fin 11) (u : Fin 2) : Fin 12→Fin 13 :=
  Fin.lastCases (outside u) (fun i : Fin 11=>inside (cycleStep a (i.val+1)))

private def linked (a : Fin 11) (u : Fin 2) : Prop :=
  Function.Injective (grown a u) ∧
    ∀ i,canon (grown a u i) (grown a u (cycleStep i 1))∈cross u a :: cross u (cycleStep a 1) :: rim11

private instance (a : Fin 11) (u : Fin 2) : Decidable (linked a u) := by
  unfold linked Function.Injective
  infer_instance

private theorem grown_checked : ∀ a u,linked a u := by decide +kernel

private theorem canon_correct (G : Graph 13) {x y : Fin 13} (h : EdgePresent G (canon x y)) : G.Adj x y := by
  unfold canon EdgePresent at h
  split at h
  · exact h
  exact G.symmetric h

private def separated (a b : Fin 11) : Prop :=
  b=cycleStep a 1 ∨ b=cycleStep a 5 ∨ a=cycleStep b 1 ∨ a=cycleStep b 5

private instance (a b : Fin 11) : Decidable (separated a b) := by unfold separated;infer_instance

private def quick (L : List (Fin 11)) : Bool := L.any (fun a=>L.any (fun b=>decide (separated a b)))

private theorem four_forces : ((List.finRange 11).sublistsLen 4).all quick=true := by decide +kernel

private theorem cap_contacts (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (short : ¬ContainsExact G 7) (long : ¬ContainsExact G 12) (u : Fin 2) : (contacts G u).card≤3 := by
  classical
  by_contra! large
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (show 4≤(contacts G u).card by omega)
  let L := (List.finRange 11).filter fun i=>decide (i∈S)
  have eq : L.toFinset=S := by ext i;simp [L]
  have length : L.length=4 := by
    rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)),eq,size]
  have ready := List.all_eq_true.mp four_forces L (List.mem_sublistsLen.mpr ⟨List.filter_sublist,length⟩)
  obtain ⟨a,ha,rest⟩ := List.any_eq_true.mp ready
  obtain ⟨b,hb,step⟩ := List.any_eq_true.mp rest
  have follow (i : Fin 11) (mem : i∈L) : EdgePresent G (cross u i) := by
    have h : i∈S := eq ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp (sub h)).2
  have one (i : Fin 11) (h1 : EdgePresent G (cross u i))
      (h2 : EdgePresent G (cross u (cycleStep i 1))) : False := by
    apply long ⟨grown i u,(grown_checked i u).1,?_⟩
    intro j
    apply canon_correct G
    have link := (grown_checked i u).2 j
    simp only [List.mem_cons] at link
    rcases link with first|second|r
    · exact first.symm ▸ h1
    · exact second.symm ▸ h2
    exact rim_edges G ham _ r
  have five (i : Fin 11) (h1 : EdgePresent G (cross u i))
      (h2 : EdgePresent G (cross u (cycleStep i 5))) : False := by
    apply short (realise G (short_loop_checked i u) ?_)
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|hr
    · exact h1
    · exact h2
    exact rim_edges G ham e hr
  have hv : separated a b := of_decide_eq_true step
  have ha' := follow a ha
  have hb' := follow b hb
  rcases hv with rfl|rfl|rfl|rfl
  · exact one a ha' hb'
  · exact five a ha' hb'
  · exact one b hb' ha'
  exact five b hb' ha'

private theorem labelled_cap (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (small : ¬ContainsExact G 7) (long : ¬ContainsExact G 12) : G.edgeCount≤33 := by
  have avoid : ¬ContainsExact (clip G) 7 :=
    fun h=>small (exact_cycle_of_induced G inside (Fin.castLEEmb (by decide : 11≤13)).injective h)
  have inner := order11_cap (clip G) ham avoid
  have a := cap_contacts G ham small long 0
  have b := cap_contacts G ham small long 1
  have split := count G
  omega

theorem with_eleven (G : Graph 13) (eleven : ContainsExact G 11)
    (small : ¬ContainsExact G 7) (long : ¬ContainsExact G 12) : G.edgeCount≤33 := by
  classical
  obtain ⟨f,one,edges⟩ := eleven
  let A := Finset.univ.map (⟨f,one⟩ : Fin 11 ↪ Fin 13)
  let B := Finset.univ \ A
  have bCount : B.card=2 := by
    change (Finset.univ \ A).card=2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [A]
  let p := (Finset.equivFinOfCardEq bCount).symm
  let label (i : Fin 13) := if h : i.val<11 then f ⟨i.val,h⟩ else
    (p ⟨i.val-11,by have := i.isLt;omega⟩).val
  have on_rim (i : Fin 11) : label (inside i)=f i := by
    change (if h : i.val<11 then f ⟨i.val,h⟩ else _)=f i
    rw [dite_eq_left i.isLt]
  have inj : Function.Injective label := by
    intro i j eq
    unfold label at eq
    split at eq <;> split at eq
    · exact Fin.ext (show i.val=j.val from congrArg (fun z : Fin 11=>z.val) (one eq))
    · rename_i hi hj
      let z : Fin 2 := ⟨j.val-11,by have := j.isLt;omega⟩
      have there := (p z).property
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp there).2
      exact (notA (Finset.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,eq⟩)).elim
    · rename_i hi hj
      let z : Fin 2 := ⟨i.val-11,by have := i.isLt;omega⟩
      have there := (p z).property
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp there).2
      exact (notA (Finset.mem_map.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,eq.symm⟩)).elim
    rename_i hi hj
    have same := congrArg Fin.val (p.injective (Subtype.ext eq))
    apply Fin.ext
    change i.val-11=j.val-11 at same
    omega
  let H := G.induced label
  have real (i : Fin 11) : (clip H).Adj i (cycleStep i 1) := by
    change G.Adj (label (inside i)) (label (inside (cycleStep i 1)))
    have edge := edges i
    rw [show Erdos556.next i=cycleStep i 1 from Fin.ext rfl] at edge
    simpa only [on_rim] using edge
  have hSmall : ¬ContainsExact H 7 := fun h=>small (exact_cycle_of_induced G label inj h)
  have hLong : ¬ContainsExact H 12 := fun h=>long (exact_cycle_of_induced G label inj h)
  exact ((smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G label inj) ▸
    labelled_cap H real hSmall hLong

#print axioms with_eleven
end Erdos556External.C7ThirteenElevenRim
