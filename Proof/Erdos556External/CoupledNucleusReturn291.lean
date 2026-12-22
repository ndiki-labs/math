module
import all Erdos556External.UniformOddTail

/-! R67 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower291 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualSaturatedStage291.recruit. -/
/-! Private necessary support for the selected ActualSaturatedStage291.recruit.
Christian Hissibini. Candidate only: no admission or progress unit.
The old1499 statements and frozen r85 sources are preserved.
-/
namespace Erdos556External.CoupledNucleusReturn291
open RamseyC9 ActualNucleusWitnessFrame NucleusWitnessTypes CompleteCutPaths
open NucleusBadAnchorBound NucleusTwoLargeClasses NucleusSmallTypeFrame NucleusSmallReturn NucleusAnchorOrder
open BipartiteLayerTransport
set_option autoImplicit false
variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}
theorem recruit_two_good_anchors (F : Data colour red green blue sides side m) (tail : 291≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeSide : 23*m<10*(sides (!side)).length)
    (stocks : ∀ bit,3≤(F.classList bit).length) :
    ∃ anchors : Fin 2 → Fin N,Function.Injective anchors ∧
      (∀ i,anchors i∈sides (!side)) ∧ ∀ i bit,RedTwo F bit (anchors i) := by
  classical
  have richBound (bit) : (F.richList bit).length≤m-2 :=
    F.rich_order_bound (by omega) symmetric cycleFree bit (by have := stocks (!bit);omega)
  have badBound (bit) : (badList F bit).length≤3 := at_most_three F symmetric bit (stocks bit)
  let blocked := F.richList false++F.richList true++badList F false++badList F true
  have cost : blocked.length≤2*m+2 := by
    have a0 := richBound false;have a1 := richBound true
    have b0 := badBound false;have b1 := badBound true
    simp only [blocked,List.length_append]
    omega
  let free := Erdos556.DistinctRepresentatives.available (sides (!side)) blocked
  have counted : (sides (!side)).length≤free.length+blocked.length :=
    Erdos556.DistinctRepresentatives.available_budget _ _ F.otherDistinct
  have freeStock : 2≤free.length := by omega
  let anchors : Fin 2 → Fin N := fun i => BoolDomainTransport.label free ⟨i.val,by have := i.isLt;omega⟩
  have members (i) : anchors i∈sides (!side) ∧ anchors i∉blocked := by
    have member : anchors i∈free := List.getElem_mem _
    exact (Erdos556.DistinctRepresentatives.mem_available _ _ _).mp member
  have injective : Function.Injective anchors := by
    intro i j same
    have fd : free.Nodup := F.otherDistinct.filter _
    have labels := BoolDomainTransport.label_injective free fd same
    exact Fin.ext (congrArg (fun t : Fin free.length => t.val) labels)
  have richInto (bit) (a) (member : a∈F.richList bit) : a∈blocked := by
    cases bit
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))
  have badInto (bit) (a) (member : a∈badList F bit) : a∈blocked := by
    cases bit
    · exact List.mem_append_left _ (List.mem_append_right _ member)
    · exact List.mem_append_right _ member
  refine ⟨anchors,injective,fun i => (members i).1,?_⟩
  intro i bit
  have notRich : ¬F.Rich bit (anchors i) := by
    intro rich
    have member : anchors i∈F.richList bit := List.mem_filter.mpr ⟨(members i).1,decide_eq_true rich⟩
    exact (members i).2 (richInto bit _ member)
  apply Classical.byContradiction
  intro notRedTwo
  have bad : anchors i∈badList F bit :=
    List.mem_filter.mpr ⟨(members i).1,decide_eq_true ⟨notRich,notRedTwo⟩⟩
  exact (members i).2 (badInto bit _ bad)

theorem impossible_when_both_types_large {N m : Nat} (tail : 291≤m)
    {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {side : Bool}
    (F : Data colour red green blue sides side m) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeSide : 23*m<10*(sides (!side)).length) (stocks : ∀ bit,3≤(F.classList bit).length) : False := by
  obtain ⟨anchors,distinct,inside,good⟩ := recruit_two_good_anchors F tail symmetric cycleFree largeSide stocks
  exact cycleFree (cycle_from_two_good_anchors (by omega) F symmetric (anchors 0) (anchors 1)
    (inside 0) (inside 1) (fun same => (by decide : (0 : Fin 2)≠1) (distinct same)) (good 0) (good 1))

theorem recruit_three_anchors (F : Data colour red green blue sides side m) (tail : 291≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeSide : 23*m<10*(sides (!side)).length) (bit : Bool) :
    ∃ D : Fin 3 → Fin N,Function.Injective D ∧
      (∀ i,D i∈sides (!side)) ∧ ∀ i,¬F.Rich bit (D i) := by
  classical
  have cap := rich_order_at_most_twice F (by omega) symmetric cycleFree bit
  let free := Erdos556.DistinctRepresentatives.available (sides (!side)) (F.richList bit)
  have count : (sides (!side)).length≤free.length+(F.richList bit).length :=
    Erdos556.DistinctRepresentatives.available_budget _ _ F.otherDistinct
  have stock : 3≤free.length := by omega
  let D : Fin 3 → Fin N := fun i => BoolDomainTransport.label free ⟨i.val,by have := i.isLt;omega⟩
  have info (i) : D i∈sides (!side) ∧ D i∉F.richList bit := by
    have member : D i∈free := List.getElem_mem _
    exact (Erdos556.DistinctRepresentatives.mem_available _ _ _).mp member
  have distinct : Function.Injective D := by
    intro i j same
    have fd : free.Nodup := F.otherDistinct.filter _
    have labels := BoolDomainTransport.label_injective free fd same
    exact Fin.ext (congrArg (fun t : Fin free.length => t.val) labels)
  refine ⟨D,distinct,fun i => (info i).1,?_⟩
  intro i rich
  exact (info i).2 (List.mem_filter.mpr ⟨(info i).1,decide_eq_true rich⟩)

theorem prepare_small_frame (F : Data colour red green blue sides side m) (tail : 291≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeSide : 23*m<10*(sides (!side)).length) (bit : Bool)
    (many : m+2≤(F.classList bit).length) : Nonempty (SmallFrame F bit) := by
  classical
  obtain ⟨D,dDistinct,dInside,noRich⟩ := recruit_three_anchors F tail symmetric cycleFree largeSide bit
  let Z := F.classList bit
  have zDistinct : Z.Nodup := F.witnessDistinct.filter _
  have zStock : m+2≤Z.length := many
  have unique (i) : ∀ w∈Z,∀ v∈Z,colour (D i) w=F.cutColour → colour (D i) v=F.cutColour → w=v := by
    intro w hw v hv first last
    apply Classical.byContradiction
    intro different
    exact noRich i ⟨w,hw,v,hv,different,first,last⟩
  let bad := fun i : Fin 3 => Z.filter (fun w => decide (colour (D i) w=F.cutColour))
  have badCount (i) : (bad i).length≤1 := nodup_subsingleton_length (bad i) (zDistinct.filter _) (by
    intro w hw v hv
    exact unique i w (List.mem_filter.mp hw).1 v (List.mem_filter.mp hv).1
      (of_decide_eq_true (List.mem_filter.mp hw).2) (of_decide_eq_true (List.mem_filter.mp hv).2))
  let removed := bad 0++bad 1
  let kept := Erdos556.DistinctRepresentatives.available Z removed
  have info (w) : w∈kept ↔ w∈Z ∧ w∉removed := Erdos556.DistinctRepresentatives.mem_available _ _ _
  have count : Z.length≤kept.length+removed.length := Erdos556.DistinctRepresentatives.available_budget _ _ zDistinct
  have removedCount : removed.length≤2 := by
    have first := badCount 0;have last := badCount 1
    simp only [removed,List.length_append]
    omega
  have greenOnlyThird : ∀ w∈kept,∀ i,colour w (D i)=F.cutColour → i=2 := by
    intro w hw i greenEdge
    have reverseEdge : colour (D i) w=F.cutColour := (symmetric _ _).trans greenEdge
    by_cases first : i=0
    · subst i
      exact False.elim (((info w).mp hw).2 (List.mem_append_left _
        (List.mem_filter.mpr ⟨((info w).mp hw).1,decide_eq_true reverseEdge⟩)))
    · by_cases second : i=1
      · subst i
        exact False.elim (((info w).mp hw).2 (List.mem_append_right _
          (List.mem_filter.mpr ⟨((info w).mp hw).1,decide_eq_true reverseEdge⟩)))
      · have fval : i.val≠0 := fun equal => first (Fin.ext equal)
        have sval : i.val≠1 := fun equal => second (Fin.ext equal)
        exact Fin.ext (by have := i.isLt;omega)
  exact ⟨{
    D := D
    dDistinct := dDistinct
    dInside := dInside
    kept := kept
    keptDistinct := zDistinct.filter _
    subset := fun w hw => ((info w).mp hw).1
    stock := by omega
    loss := by change Z.length≤kept.length+2;omega
    noGreenOwn := fun w hw => (F.type_at bit w ((info w).mp hw).1).1
    greenOnlyThird := greenOnlyThird
    uniqueGreenThird := fun w hw v hv first last => unique 2 w ((info w).mp hw).1 v ((info v).mp hv).1
      ((symmetric _ _).trans first) ((symmetric _ _).trans last) }⟩

variable {F : Data colour red green blue sides side m} {bit : Bool}

theorem row_bound_291 (T : SmallFrame F bit) (O : Ordered T) (tail : 291≤m) (i : Fin m) :
    4≤(choices T O i).card := by
  classical
  let P := T.kept.toFinset
  let C := choices T O i
  let B0 := P.filter (fun w => colour w (O.order i.castSucc)≠F.cliqueColour)
  let B1 := P.filter (fun w => colour w (O.order i.succ)≠F.cliqueColour)
  change 4≤C.card
  have cover : P ⊆ C∪B0∪B1 := by
    intro w hw
    by_cases first : colour w (O.order i.castSucc)=F.cliqueColour
    · by_cases last : colour w (O.order i.succ)=F.cliqueColour
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hw,first,last⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw,last⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw,first⟩))))
  have count := Finset.card_le_card cover
  have union0 := Finset.card_union_le C B0
  have union1 := Finset.card_union_le (C∪B0) B1
  have firstCount : B0.card=T.kept.countP (fun w => decide (colour w (O.order i.castSucc)≠F.cliqueColour)) :=
    T.keptDistinct.card_eq_countP
  have lastCount : B1.card=T.kept.countP (fun w => decide (colour w (O.order i.succ)≠F.cliqueColour)) :=
    T.keptDistinct.card_eq_countP
  have size : P.card=T.kept.length := List.toFinset_card_of_nodup T.keptDistinct
  have firstBound := O.degree i.castSucc
  have lastBound := O.degree i.succ
  have stock := T.stock
  omega

theorem recruit_actual_matching (T : SmallFrame F bit) (O : Ordered T) (tail : 291≤m) :
    ∃ pick : Fin m → Fin N,Function.Injective pick ∧ ∀ i,pick i∈T.kept ∧
      colour (pick i) (O.order i.castSucc)=F.cliqueColour ∧
      colour (pick i) (O.order i.succ)=F.cliqueColour := by
  classical
  have capacity : m≤T.kept.toFinset.card := by
    rw [List.toFinset_card_of_nodup T.keptDistinct]
    exact T.stock
  obtain ⟨pick,distinct,actual⟩ := RobustHall.actual_representatives (k:=4) T.kept.toFinset capacity
    (choices T O) (fun _ _ hw => (Finset.mem_filter.mp hw).1)
    (row_bound_291 T O tail) (column_bound T O)
  refine ⟨pick,distinct,?_⟩
  intro i
  have fields := Finset.mem_filter.mp (actual i)
  exact ⟨List.mem_toFinset.mp fields.1,fields.2⟩

theorem cycle (T : SmallFrame F bit) (tail : 291≤m)
    (symmetric : ∀ x y,colour x y=colour y x) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  obtain ⟨O⟩ := NucleusAnchorOrder.prepare T (by omega)
  obtain ⟨pick,pickDistinct,actual⟩ := recruit_actual_matching T O tail
  let G := colourGraph colour symmetric F.cliqueColour
  have apart : ∀ i j,O.order i≠pick j := by
    intro i j same
    have outside := F.outside (pick j) (F.witness_at bit _ (T.subset (actual j).1))
    exact outside (same ▸ NucleusSmallDefectBudget.anchors_inside_pool T _ (O.inside i))
  let path := G.alternatingPath O.order pick O.distinct pickDistinct apart
    (fun i => ⟨apart i.castSucc i,(symmetric _ _).trans (actual i).2.1⟩)
    (fun i => ⟨Ne.symm (apart i.succ i),(actual i).2.2⟩)
  let p : Erdos556.OddWindows.Path (fun x y => colour x y=F.cliqueColour) (2*m+1) := {
    vertex := path.vertex
    injective := path.injective
    step := by
      intro i
      have bound : i.val<2*m := by have := i.isLt;omega
      exact (path.consecutive ⟨i.val,bound⟩).2 }
  have closing : colour (p.vertex ⟨2*m+1-1,by omega⟩) (p.vertex ⟨0,by omega⟩)=F.cliqueColour := by
    have lastIndex : (⟨2*m+1-1,by omega⟩ : Fin (2*m+1))=Fin.last (2*m) :=
      Fin.ext (by change 2*m+1-1=2*m;omega)
    change colour (path.vertex ⟨2*m+1-1,by omega⟩) (path.vertex ⟨0,by omega⟩)=F.cliqueColour
    rw [lastIndex,path.last,path.first]
    exact O.closing
  exact UniformAlternating.close_simple_path colour F.cliqueColour (by omega) p closing



#check impossible_when_both_types_large
#print axioms impossible_when_both_types_large
#check prepare_small_frame
#print axioms prepare_small_frame
#check cycle
#print axioms cycle
end Erdos556External.CoupledNucleusReturn291
