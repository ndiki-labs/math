module
import all C7ThirteenLongRim

/-! A longest nine-rim in an order-thirteen graph without a seven-cycle.
Equality in the exterior bound would supply a longer cycle. -/
namespace Erdos556External.C7ThirteenNineRim

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7HamiltonianSmallTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev inside (i : Fin 9) : Fin 13 := Fin.castLEEmb (by decide) i

private def outside (i : Fin 4) : Fin 13 := ⟨9+i.val,by have := i.isLt;omega⟩

private def liftPair (e : Edge 9) : Edge 13 := (inside e.1,inside e.2)
private def cross (u : Fin 4) (i : Fin 9) : Edge 13 := (inside i,outside u)
private def rim9 := (rim : List (Edge 9)).map liftPair

private def clip (G : Graph 13) := G.induced inside

private noncomputable def contacts (G : Graph 13) (u : Fin 4) : Finset (Fin 9) := by
  classical
  exact Finset.univ.filter fun i=>EdgePresent G (cross u i)

private theorem rim_edges (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1)) :
    ∀ e∈rim9,EdgePresent G e := by
  intro e h
  obtain ⟨p,loc,rfl⟩ := List.mem_map.mp h
  exact rim_present (clip G) ham p loc

private def short_loop (a : Fin 9) (u : Fin 4) : Word 13 :=
  ((List.range 6).map (fun d=>inside (cycleStep a d)))++[outside u]

private theorem short_loop_checked : ∀ a u,
    Seven (short_loop a u) (cross u a :: cross u (cycleStep a 5) :: rim9) := by decide +kernel

private def grown (a : Fin 9) (u : Fin 4) : Fin 10→Fin 13 :=
  Fin.lastCases (outside u) (fun i : Fin 9=>inside (cycleStep a (i.val+1)))

private def linked (a : Fin 9) (u : Fin 4) : Prop :=
  Function.Injective (grown a u) ∧
    ∀ i,canon (grown a u i) (grown a u (cycleStep i 1))∈cross u a :: cross u (cycleStep a 1) :: rim9

private instance (a : Fin 9) (u : Fin 4) : Decidable (linked a u) := by
  unfold linked Function.Injective
  infer_instance

private theorem grown_checked : ∀ a u,linked a u := by decide +kernel

private theorem canon_correct (G : Graph 13) {x y : Fin 13} (h : EdgePresent G (canon x y)) : G.Adj x y := by
  unfold canon EdgePresent at h
  split at h
  · exact h
  exact G.symmetric h

private def separated (a b : Fin 9) : Prop :=
  b=cycleStep a 1 ∨ b=cycleStep a 5 ∨ a=cycleStep b 1 ∨ a=cycleStep b 5

private instance (a b : Fin 9) : Decidable (separated a b) := by unfold separated;infer_instance

private def quick (L : List (Fin 9)) : Bool := L.any (fun a=>L.any (fun b=>decide (separated a b)))

private theorem four_forces : ((List.finRange 9).sublistsLen 4).all quick=true := by decide +kernel

private theorem cap_contacts (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (short : ¬ContainsExact G 7) (long : ¬ContainsExact G 10) (u : Fin 4) : (contacts G u).card≤3 := by
  classical
  by_contra! large
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (show 4≤(contacts G u).card by omega)
  let L := (List.finRange 9).filter fun i=>decide (i∈S)
  have eq : L.toFinset=S := by ext i;simp [L]
  have length : L.length=4 := by
    rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)),eq,size]
  have ready := List.all_eq_true.mp four_forces L (List.mem_sublistsLen.mpr ⟨List.filter_sublist,length⟩)
  obtain ⟨a,ha,rest⟩ := List.any_eq_true.mp ready
  obtain ⟨b,hb,step⟩ := List.any_eq_true.mp rest
  have follow (i : Fin 9) (mem : i∈L) : EdgePresent G (cross u i) := by
    have h : i∈S := eq ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp (sub h)).2
  have one (i : Fin 9) (h1 : EdgePresent G (cross u i))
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
  have five (i : Fin 9) (h1 : EdgePresent G (cross u i))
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


private def outsidePairs : List (Edge 13) :=
  (edgePairs 4).map (fun p=>(outside p.1,outside p.2))

private noncomputable def outsideCount (G : Graph 13) : Nat := by
  classical
  exact outsidePairs.countP (fun e=>decide (EdgePresent G e))

private theorem outsideSize : outsidePairs.length=6 := by decide +kernel

private theorem edge_partition : (edgePairs 13).Perm
    (((edgePairs 9).map liftPair) ++ ((List.finRange 9).map (cross 0)) ++
      ((List.finRange 9).map (cross 1)) ++ ((List.finRange 9).map (cross 2)) ++
      ((List.finRange 9).map (cross 3)) ++ outsidePairs) := by decide +kernel

private theorem counted (G : Graph 13) : G.edgeCount=(clip G).edgeCount+
    (contacts G 0).card+(contacts G 1).card+(contacts G 2).card+(contacts G 3).card+
    outsideCount G := by
  classical
  have total := edge_partition.countP_eq (p:=fun e=>decide (EdgePresent G e))
  simp only [List.countP_append,List.countP_map] at total
  have slice (u : Fin 4) : (List.finRange 9).countP (fun e=>decide (EdgePresent G (cross u e)))=
      (contacts G u).card := by
    rw [List.countP_eq_length_filter,
      ←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
    congr
    ext i
    simp [contacts]
  change G.edgeCount=(clip G).edgeCount+
    ((List.finRange 9).countP (fun e=>decide (EdgePresent G (cross 0 e))))+
    ((List.finRange 9).countP (fun e=>decide (EdgePresent G (cross 1 e))))+
    ((List.finRange 9).countP (fun e=>decide (EdgePresent G (cross 2 e))))+
    ((List.finRange 9).countP (fun e=>decide (EdgePresent G (cross 3 e))))+
    outsideCount G at total
  simpa only [slice] using total

private def firstOutside (flip : Bool) : Fin 4 := if flip then 3 else 0
private def lastOutside (flip : Bool) : Fin 4 := if flip then 0 else 3

private def long_word (a d : Fin 9) (flip : Bool) : Word 13 :=
  ((List.range (d.val+1)).map (fun u=>inside (cycleStep a u))) ++
    (if flip then [0,1,2,3] else [3,2,1,0]).map outside

private def long_step (a d : Fin 9) (flip : Bool) (i : Fin (d.val+5)) : Fin 13 :=
  (long_word a d flip).getD i.val 0

private def long_legs (a d : Fin 9) (flip : Bool) : List (Edge 13) :=
  cross (firstOutside flip) a :: cross (lastOutside flip) (cycleStep a d.val) :: (outsidePairs ++ rim9)

private def Long (a d : Fin 9) (flip : Bool) : Prop :=
  Function.Injective (long_step a d flip) ∧
    ∀ i,canon (long_step a d flip i) (long_step a d flip (cycleStep i 1))∈long_legs a d flip

private instance (a d : Fin 9) (flip : Bool) : Decidable (Long a d flip) := by
  unfold Long Function.Injective
  infer_instance

private theorem long_checked : ∀ (a d : Fin 9) (flip : Bool),5≤d.val → Long a d flip := by
  decide +kernel

private theorem twoDirections : ∀ a b : Fin 9,a≠b →
    (∃ d : Fin 9,5≤d.val ∧ cycleStep a d.val=b) ∨
    (∃ d : Fin 9,5≤d.val ∧ cycleStep b d.val=a) := by decide +kernel

private theorem longer_from_full (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (all : ∀ e∈outsidePairs,EdgePresent G e)
    (front : 1≤(contacts G 0).card) (back : 2≤(contacts G 3).card) : G.HasCycleAtLeast 10 := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(contacts G 0).card by omega)
  obtain ⟨b,hb,remote⟩ := Finset.exists_mem_ne (s:=contacts G 3) (a:=a) (by omega)
  have left := (Finset.mem_filter.mp ha).2
  have right := (Finset.mem_filter.mp hb).2
  have from_arc (s d : Fin 9) (flip : Bool) (large : 5≤d.val)
      (spoke1 : EdgePresent G (cross (firstOutside flip) s))
      (spoke2 : EdgePresent G (cross (lastOutside flip) (cycleStep s d.val))) :
      G.HasCycleAtLeast 10 := by
    have good := long_checked s d flip large
    refine ⟨d.val+5,by omega,long_step s d flip,good.1,?_⟩
    intro i
    apply canon_correct
    have mark := good.2 i
    rcases List.mem_cons.mp mark with first|rest
    · exact first.symm ▸ spoke1
    rcases List.mem_cons.mp rest with last|rest
    · exact last.symm ▸ spoke2
    rcases List.mem_append.mp rest with exterior|rimEdge
    · exact all _ exterior
    exact rim_edges G ham _ rimEdge
  rcases twoDirections a b remote.symm with ⟨d,large,atEnd⟩|⟨d,large,atEnd⟩
  · exact from_arc a d false large left (atEnd.symm ▸ right)
  exact from_arc b d true large right (atEnd.symm ▸ left)

private theorem labelled_cap (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (small : ¬ContainsExact G 7) (noLong : ¬G.HasCycleAtLeast 10) : G.edgeCount≤33 := by
  classical
  have avoid : ¬ContainsExact (clip G) 7 :=
    fun h=>small (exact_cycle_of_induced G inside (Fin.castLEEmb (by decide : 9≤13)).injective h)
  have inner := order9_cap (clip G) ham avoid
  have noTen : ¬ContainsExact G 10 := fun cycle=>noLong ⟨10,le_rfl,cycle⟩
  have a := cap_contacts G ham small noTen 0
  have b := cap_contacts G ham small noTen 1
  have c := cap_contacts G ham small noTen 2
  have d := cap_contacts G ham small noTen 3
  have extCap : outsideCount G≤6 := by
    unfold outsideCount
    exact List.countP_le_length.trans outsideSize.le
  have split := counted G
  by_contra! excess
  have full : ∀ e∈outsidePairs,EdgePresent G e := by
    have count : outsideCount G=outsidePairs.length := by rw [outsideSize];omega
    intro e he
    exact of_decide_eq_true (List.countP_eq_length.mp count e he)
  exact noLong (longer_from_full G ham full (by omega) (by omega))

theorem with_nine (G : Graph 13) (nine : ContainsExact G 9)
    (small : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 10) : G.edgeCount≤33 := by
  classical
  obtain ⟨f,one,edges⟩ := nine
  let A := Finset.univ.map (⟨f,one⟩ : Fin 9 ↪ Fin 13)
  let B := Finset.univ \ A
  have bCount : B.card=4 := by
    change (Finset.univ \ A).card=4
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [A]
  let p := (Finset.equivFinOfCardEq bCount).symm
  let label (i : Fin 13) := if h : i.val<9 then f ⟨i.val,h⟩ else
    (p ⟨i.val-9,by have := i.isLt;omega⟩).val
  have on_rim (i : Fin 9) : label (inside i)=f i := by
    change (if h : i.val<9 then f ⟨i.val,h⟩ else _)=f i
    rw [dite_eq_left i.isLt]
  have inj : Function.Injective label := by
    intro i j eq
    unfold label at eq
    split at eq <;> split at eq
    · exact Fin.ext (show i.val=j.val from congrArg (fun z : Fin 9=>z.val) (one eq))
    · rename_i hi hj
      let z : Fin 4 := ⟨j.val-9,by have := j.isLt;omega⟩
      have there := (p z).property
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp there).2
      exact (notA (Finset.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,eq⟩)).elim
    · rename_i hi hj
      let z : Fin 4 := ⟨i.val-9,by have := i.isLt;omega⟩
      have there := (p z).property
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp there).2
      exact (notA (Finset.mem_map.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,eq.symm⟩)).elim
    rename_i hi hj
    have same := congrArg Fin.val (p.injective (Subtype.ext eq))
    apply Fin.ext
    change i.val-9=j.val-9 at same
    omega
  let H := G.induced label
  have real (i : Fin 9) : (clip H).Adj i (cycleStep i 1) := by
    change G.Adj (label (inside i)) (label (inside (cycleStep i 1)))
    have edge := edges i
    rw [show Erdos556.next i=cycleStep i 1 from Fin.ext rfl] at edge
    simpa only [on_rim] using edge
  have hSmall : ¬ContainsExact H 7 := fun h=>small (exact_cycle_of_induced G label inj h)
  have hLong : ¬H.HasCycleAtLeast 10 := by
    rintro ⟨k,atLeast,vertices,distinct,links⟩
    exact long ⟨k,atLeast,label∘vertices,inj.comp distinct,links⟩
  exact ((smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G label inj) ▸
    labelled_cap H real hSmall hLong

#print axioms with_nine
end Erdos556External.C7ThirteenNineRim
