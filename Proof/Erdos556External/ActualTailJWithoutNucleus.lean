module
import all Erdos556External.ActualTailOneSmallType
import all Erdos556External.CutEdgeBudget
import all Erdos556External.UniformAlternating
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card

/-! Private #556, Christian Hissibini. One coherent source lot for the full
nucleus return and SAME-stage J recruitment. Sections retain their actual
proof namespaces. Earlier separated development files are preserved as
private source snapshots and are not independent admissions.
-/


/-! Private #556, Christian Hissibini. r85 BLOC1, small-type branch:
recruit three actual anchors outside the rich clique, then delete at most
two actual witnesses. Only the third anchor can retain a green edge,
to at most one retained witness. No defect budget or Hall matching claimed.
-/
namespace Erdos556External.NucleusSmallTypeFrame
open RamseyC9 ActualNucleusWitnessFrame NucleusWitnessTypes CompleteCutPaths
set_option autoImplicit false
variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}

theorem rich_order_at_most_twice (F : Data colour red green blue sides side m) (four : 4≤m)
    (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) (bit : Bool) :
    (F.richList bit).length≤2*m := by
  classical
  apply Classical.byContradiction
  intro tooLarge
  have stock : 2*m+1≤(F.richList bit).length := by omega
  let vertices : Fin (2*m+1) → Fin N := fun i => BoolDomainTransport.label (F.richList bit)
    ⟨i.val,Nat.lt_of_lt_of_le i.isLt stock⟩
  have distinct : Function.Injective vertices := by
    intro i j same
    have rd : (F.richList bit).Nodup := F.otherDistinct.filter _
    have labels := BoolDomainTransport.label_injective _ rd same
    exact Fin.ext (congrArg (fun t : Fin (F.richList bit).length => t.val) labels)
  have inside (i) : vertices i∈sides (!side) ∧ F.Rich bit (vertices i) := by
    have member : vertices i∈F.richList bit := List.getElem_mem _
    have fields := List.mem_filter.mp member
    exact ⟨fields.1,of_decide_eq_true fields.2⟩
  apply cycleFree
  refine ⟨vertices,distinct,F.cliqueColour,?_⟩
  intro i
  exact F.rich_anchors_red four symmetric cycleFree bit _ (inside i).1 _ (inside (Erdos556.next i)).1
    (fun same => Erdos556.next_ne (by omega) i (distinct same)) (inside i).2 (inside (Erdos556.next i)).2

theorem recruit_three_anchors (F : Data colour red green blue sides side m) (tail : 1499≤m)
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

theorem nodup_subsingleton_length {α : Type} (xs : List α) (distinct : xs.Nodup)
    (unique : ∀ x∈xs,∀ y∈xs,x=y) : xs.length≤1 := by
  cases xs with
  | nil => simp
  | cons x rest =>
    cases rest with
    | nil => simp
    | cons y rest =>
      have same := unique x (by simp) y (by simp)
      exact False.elim ((List.nodup_cons.mp distinct).1 (by rw [same];simp))

structure SmallFrame (F : Data colour red green blue sides side m) (bit : Bool) where
  D : Fin 3 → Fin N
  dDistinct : Function.Injective D
  dInside : ∀ i,D i∈sides (!side)
  kept : List (Fin N)
  keptDistinct : kept.Nodup
  subset : kept ⊆ F.classList bit
  stock : m≤kept.length
  loss : (F.classList bit).length≤kept.length+2
  noGreenOwn : ∀ w∈kept,∀ i,colour w (own F.P F.Q bit i)≠F.cutColour
  greenOnlyThird : ∀ w∈kept,∀ i,colour w (D i)=F.cutColour → i=2
  uniqueGreenThird : ∀ w∈kept,∀ v∈kept,colour w (D 2)=F.cutColour → colour v (D 2)=F.cutColour → w=v

theorem prepare (F : Data colour red green blue sides side m) (tail : 1499≤m)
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

end Erdos556External.NucleusSmallTypeFrame


/-! Private #556, Christian Hissibini. r85 small-type branch:
count actual red defects. One blue anchor per witness plus one actual
green pair imply total defects≤h+1 and defects per witness≤2. Row/column
transport is the admitted unbounded count_rows_flip, not a script table.
-/
namespace Erdos556External.NucleusSmallDefectBudget
open RamseyC9 ActualNucleusWitnessFrame NucleusSmallTypeFrame NucleusWitnessTypes BipartiteLayerTransport
set_option autoImplicit false

def defects {N : Nat} (colour : Erdos556.EdgeColouring N) (c : Fin 3)
    (anchors : List (Fin N)) (w : Fin N) : Nat :=
  anchors.countP (fun a => decide (colour w a≠c))

private theorem sum_le_length_add_count {α : Type} (xs : List α) (f : α → Nat) (p : α → Bool)
    (each : ∀ x∈xs,f x≤1+(if p x then 1 else 0)) :
    (xs.map f).sum≤xs.length+xs.countP p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
    have head := each x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons]
    cases flag : p x <;> simp [flag] at head ⊢ <;> omega

theorem from_unique_blue_and_green {N : Nat} (colour : Erdos556.EdgeColouring N)
    (c d blue : Fin 3) (cd : c≠d) (cb : c≠blue) (db : d≠blue)
    (W A : List (Fin N)) (wd : W.Nodup) (ad : A.Nodup)
    (oneBlue : ∀ w∈W,∀ a∈A,∀ b∈A,colour w a=blue → colour w b=blue → a=b)
    (oneGreen : ∀ w∈W,∀ v∈W,∀ a∈A,∀ b∈A,
      colour w a=d → colour v b=d → w=v ∧ a=b) :
    (A.map (fun a => W.countP (fun w => decide (colour w a≠c)))).sum≤W.length+1 ∧
      ∀ w∈W,defects colour c A w≤2 := by
  classical
  let B := fun w => A.filter (fun a => decide (colour w a=blue))
  let G := fun w => A.filter (fun a => decide (colour w a=d))
  have blueCount (w) (hw : w∈W) : (B w).length≤1 :=
    nodup_subsingleton_length (B w) (ad.filter _) (by
      intro a ha b hb
      exact oneBlue w hw a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
        (of_decide_eq_true (List.mem_filter.mp ha).2) (of_decide_eq_true (List.mem_filter.mp hb).2))
  have greenCount (w) (hw : w∈W) : (G w).length≤1 :=
    nodup_subsingleton_length (G w) (ad.filter _) (by
      intro a ha b hb
      exact (oneGreen w hw w hw a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
        (of_decide_eq_true (List.mem_filter.mp ha).2) (of_decide_eq_true (List.mem_filter.mp hb).2)).2)
  have combined (w) : defects colour c A w≤(B w).length+(G w).length := by
    have subset : A.filter (fun a => decide (colour w a≠c)) ⊆ B w++G w := by
      intro a ha
      have member := (List.mem_filter.mp ha).1
      have notRed := of_decide_eq_true (List.mem_filter.mp ha).2
      by_cases blueEdge : colour w a=blue
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨member,decide_eq_true blueEdge⟩)
      · have greenEdge := (CleanedBluePalette.remaining_two_colours c d blue _ cd cb db blueEdge).resolve_left notRed
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨member,decide_eq_true greenEdge⟩)
    have count := (List.Nodup.length_le_of_subset (ad.filter _)) subset
    rw [List.length_append] at count
    simpa only [defects,List.countP_eq_length_filter] using count
  have rowBound (w) (hw : w∈W) : defects colour c A w≤2 := by
    have blueBound := blueCount w hw
    have greenBound := greenCount w hw
    have total := combined w
    omega
  let active : Fin N → Bool := fun w => decide (∃ a∈A,colour w a=d)
  have activeCount : W.countP active≤1 := by
    rw [List.countP_eq_length_filter]
    apply nodup_subsingleton_length _ (wd.filter _)
    intro w hw v hv
    obtain ⟨a,ha,first⟩ := of_decide_eq_true (List.mem_filter.mp hw).2
    obtain ⟨b,hb,last⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
    exact (oneGreen w (List.mem_filter.mp hw).1 v (List.mem_filter.mp hv).1 a ha b hb first last).1
  have variableRow (w) (hw : w∈W) : defects colour c A w≤1+(if active w then 1 else 0) := by
    by_cases hasGreen : ∃ a∈A,colour w a=d
    · simpa [active,hasGreen] using rowBound w hw
    · have zero : A.countP (fun a => decide (colour w a=d))=0 := List.countP_eq_zero.mpr (by
        intro a ha edge
        exact hasGreen ⟨a,ha,of_decide_eq_true edge⟩)
      have greenZero : (G w).length=0 := by simpa only [List.countP_eq_length_filter] using zero
      have blueBound := blueCount w hw
      have total := combined w
      simp only [active,hasGreen,decide_false]
      omega
  have summed := sum_le_length_add_count W (defects colour c A) active variableRow
  have flip := CutEdgeBudget.count_rows_flip W A (fun w a => decide (colour w a≠c))
  refine ⟨?_,rowBound⟩
  have rowTotal : (W.map (defects colour c A)).sum≤W.length+1 := by omega
  rw [←flip]
  exact rowTotal

section ActualFrame
variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}
  {F : Data colour red green blue sides side m} {bit : Bool}

def anchors (T : SmallFrame F bit) : List (Fin N) :=
  List.ofFn (own F.P F.Q bit)++List.ofFn T.D

theorem anchors_length (T : SmallFrame F bit) : (anchors T).length=m+3 := by
  simp only [anchors,List.length_append,List.length_ofFn]

private theorem own_inside (F : Data colour red green blue sides side m) (bit : Bool) (i : Fin m) :
    own F.P F.Q bit i∈sides side := by
  cases bit <;> first | exact F.pIn i | exact F.qIn i

theorem anchors_distinct (T : SmallFrame F bit) : (anchors T).Nodup := by
  have ownDistinct : Function.Injective (own F.P F.Q bit) := by
    cases bit <;> first | exact F.pDistinct | exact F.qDistinct
  have apart : ∀ a∈List.ofFn (own F.P F.Q bit),∀ b∈List.ofFn T.D,a≠b := by
    intro a ha b hb same
    obtain ⟨i,atOwn⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,atD⟩ := List.mem_ofFn.mp hb
    exact F.sideApart _ (own_inside F bit i) _ (T.dInside j) (atOwn.trans (same.trans atD.symm))
  exact List.nodup_append.mpr ⟨List.nodup_ofFn.mpr ownDistinct,List.nodup_ofFn.mpr T.dDistinct,apart⟩

theorem anchors_inside_pool (T : SmallFrame F bit) : ∀ a∈anchors T,a∈pool sides := by
  have poolMember (s : Bool) (v : Fin N) (hv : v∈sides s) : v∈pool sides := by
    cases s
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ hv
  intro a ha
  rcases List.mem_append.mp ha with atOwn | atD
  · obtain ⟨i,same⟩ := List.mem_ofFn.mp atOwn
    exact same ▸ poolMember side _ (own_inside F bit i)
  · obtain ⟨i,same⟩ := List.mem_ofFn.mp atD
    exact same ▸ poolMember (!side) _ (T.dInside i)

theorem green_anchor_is_third (T : SmallFrame F bit) (w : Fin N) (hw : w∈T.kept)
    (a : Fin N) (ha : a∈anchors T) (greenEdge : colour w a=F.cutColour) : a=T.D 2 := by
  rcases List.mem_append.mp ha with atOwn | atD
  · obtain ⟨i,same⟩ := List.mem_ofFn.mp atOwn
    have edge : colour w (own F.P F.Q bit i)=F.cutColour := by rw [same];exact greenEdge
    exact False.elim (T.noGreenOwn w hw i edge)
  · obtain ⟨i,same⟩ := List.mem_ofFn.mp atD
    have edge : colour w (T.D i)=F.cutColour := by rw [same];exact greenEdge
    have third := T.greenOnlyThird w hw i edge
    exact same.symm.trans (congrArg T.D third)

theorem actual_defect_budget (T : SmallFrame F bit) :
    ((anchors T).map (fun a => T.kept.countP (fun w => decide (colour w a≠F.cliqueColour)))).sum≤T.kept.length+1 ∧
      ∀ w∈T.kept,defects colour F.cliqueColour (anchors T) w≤2 := by
  apply from_unique_blue_and_green colour F.cliqueColour F.cutColour blue F.cliqueCutDistinct
    F.cliqueBlueDistinct F.cutBlueDistinct T.kept (anchors T) T.keptDistinct (anchors_distinct T)
  · intro w hw a ha b hb
    exact F.oneBlue w (F.witness_at bit w (T.subset hw)) a (anchors_inside_pool T a ha)
      b (anchors_inside_pool T b hb)
  · intro w hw v hv a ha b hb first last
    have aPoint := green_anchor_is_third T w hw a ha first
    have bPoint := green_anchor_is_third T v hv b hb last
    have wEdge : colour w (T.D 2)=F.cutColour := by rw [←aPoint];exact first
    have vEdge : colour v (T.D 2)=F.cutColour := by rw [←bPoint];exact last
    exact ⟨T.uniqueGreenThird w hw v hv wEdge vEdge,aPoint.trans bPoint.symm⟩

end ActualFrame

end Erdos556External.NucleusSmallDefectBudget


/-! Private #556, Christian Hissibini. r85 BLOC1 small-type return:
at most two actual anchors have more than(h+1)/3 red defects. Retain
m+1 actual anchors, choosing two own-clique vertices as prescribed ends.
The order has an actual red closing edge; matching still remains separate.
-/
namespace Erdos556External.NucleusAnchorOrder
open RamseyC9 ActualNucleusWitnessFrame NucleusSmallTypeFrame NucleusSmallDefectBudget NucleusWitnessTypes
set_option autoImplicit false

private theorem filter_sum_le {α : Type} (xs : List α) (f : α → Nat) (p : α → Bool) :
    ((xs.filter p).map f).sum≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases flag : p x <;> simp [flag] <;> omega

theorem at_most_two_heavy {α : Type} (A : List α) (f : α → Nat) (cap : Nat)
    (budget : (A.map f).sum≤cap) :
    (A.filter (fun a => decide (cap<3*f a))).length≤2 := by
  let bad := A.filter (fun a => decide (cap<3*f a))
  change bad.length≤2
  have counted := (filter_sum_le A f (fun a => decide (cap<3*f a))).trans budget
  change (bad.map f).sum≤cap at counted
  have heavy (a) (ha : a∈bad) : cap<3*f a := of_decide_eq_true (List.mem_filter.mp ha).2
  cases first : bad with
  | nil => simp
  | cons a rest =>
    cases second : rest with
    | nil => simp
    | cons b rest =>
      cases third : rest with
      | nil => simp
      | cons c rest =>
        have ha := heavy a (by rw [first];simp)
        have hb := heavy b (by rw [first,second];simp)
        have hc := heavy c (by rw [first,second,third];simp)
        rw [first,second,third] at counted
        simp only [List.map_cons,List.sum_cons] at counted
        omega

section ActualFrame
variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}
  {F : Data colour red green blue sides side m} {bit : Bool}

structure Ordered (T : SmallFrame F bit) where
  order : Fin (m+1) → Fin N
  distinct : Function.Injective order
  inside : ∀ i,order i∈anchors T
  degree : ∀ i,3*(T.kept.countP (fun w => decide (colour w (order i)≠F.cliqueColour)))≤T.kept.length+1
  closing : colour (order (Fin.last m)) (order 0)=F.cliqueColour

theorem prepare (T : SmallFrame F bit) (four : 4≤m) : Nonempty (Ordered T) := by
  classical
  let A := anchors T
  let f := fun a => T.kept.countP (fun w => decide (colour w a≠F.cliqueColour))
  let cap := T.kept.length+1
  let good := A.filter (fun a => decide (3*f a≤cap))
  let bad := A.filter (fun a => decide (cap<3*f a))
  have budget : (A.map f).sum≤cap := (actual_defect_budget T).1
  have badCount : bad.length≤2 := at_most_two_heavy A f cap budget
  have partition : A.length=good.length+bad.length := by
    have count := List.length_eq_countP_add_countP (fun a => decide (3*f a≤cap)) (l:=A)
    have complement : (fun a => decide (¬(decide (3*f a≤cap)=true)))=(fun a => decide (cap<3*f a)) := by
      funext a
      by_cases small : 3*f a≤cap
      · simp [small,Nat.not_lt.mpr small]
      · have large : cap<3*f a := by omega
        simp [small,large]
    rw [complement] at count
    simpa only [List.countP_eq_length_filter] using count
  have sizeA : A.length=m+3 := anchors_length T
  have enough : m+1≤good.length := by omega
  have goodDistinct : good.Nodup := (anchors_distinct T).filter _
  let R := own F.P F.Q bit
  have rDistinct : Function.Injective R := by cases bit <;> first | exact F.pDistinct | exact F.qDistinct
  have rClique : ∀ i j,i≠j → colour (R i) (R j)=F.cliqueColour := by
    cases bit <;> first | exact F.pClique | exact F.qClique
  let free := Erdos556.DistinctRepresentatives.available (List.ofFn R) bad
  have ownCount : m≤free.length+bad.length := by
    have counted := Erdos556.DistinctRepresentatives.available_budget (List.ofFn R) bad (List.nodup_ofFn.mpr rDistinct)
    simpa only [List.length_ofFn] using counted
  have freeStock : 2≤free.length := by omega
  let ends : Fin 2 → Fin N := fun i => BoolDomainTransport.label free ⟨i.val,by have := i.isLt;omega⟩
  have endsInfo (i) : ends i∈List.ofFn R ∧ ends i∉bad := by
    have member : ends i∈free := List.getElem_mem _
    exact (Erdos556.DistinctRepresentatives.mem_available _ _ _).mp member
  have endDistinct : Function.Injective ends := by
    intro i j same
    have fd : free.Nodup := (List.nodup_ofFn.mpr rDistinct).filter _
    have labels := BoolDomainTransport.label_injective free fd same
    exact Fin.ext (congrArg (fun t : Fin free.length => t.val) labels)
  have inGood (i) : ends i∈good := by
    have inA : ends i∈A := List.mem_append_left _ (endsInfo i).1
    have small : 3*f (ends i)≤cap := by
      apply Classical.byContradiction
      intro missing
      have large : cap<3*f (ends i) := by omega
      exact (endsInfo i).2 (List.mem_filter.mpr ⟨inA,decide_eq_true large⟩)
    exact List.mem_filter.mpr ⟨inA,decide_eq_true small⟩
  have different : ends 0≠ends 1 := fun same => (by decide : (0 : Fin 2)≠1) (endDistinct same)
  obtain ⟨ordered,orderedDistinct,size,subset,first,last⟩ := UniformAlternating.prescribed_order good
    goodDistinct (m+1) (by omega) enough (ends 0) (ends 1) (inGood 0) (inGood 1) different
  let order : Fin (m+1) → Fin N := fun i => ordered[i.val]'(by rw [size];exact i.isLt)
  have distinct : Function.Injective order := by
    intro i j same
    exact Fin.ext (orderedDistinct.eq_of_getElem_eq (by omega) (by omega) same)
  have goodInfo (i) : order i∈A ∧ 3*f (order i)≤cap := by
    have member : order i∈good := subset (List.getElem_mem _)
    have fields := List.mem_filter.mp member
    exact ⟨fields.1,of_decide_eq_true fields.2⟩
  have firstVertex : order 0=ends 0 := by
    have positive : 0<ordered.length := by omega
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive] at first
    exact Option.some.inj first
  have lastVertex : order (Fin.last m)=ends 1 := by
    have positive : ordered.length-1<ordered.length := by omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem positive] at last
    have equal := Option.some.inj last
    change ordered[m]'(by omega)=ends 1
    simpa only [size,Nat.add_sub_cancel] using equal
  have closing : colour (ends 1) (ends 0)=F.cliqueColour := by
    obtain ⟨i,atFirst⟩ := List.mem_ofFn.mp (endsInfo 0).1
    obtain ⟨j,atLast⟩ := List.mem_ofFn.mp (endsInfo 1).1
    have ij : i≠j := by
      intro same
      exact different (atFirst.symm.trans ((congrArg R same).trans atLast))
    rw [←atLast,←atFirst]
    exact rClique j i (Ne.symm ij)
  exact ⟨{
    order := order
    distinct := distinct
    inside := fun i => (goodInfo i).1
    degree := fun i => (goodInfo i).2
    closing := by rw [lastVertex,firstVertex];exact closing }⟩

end ActualFrame

end Erdos556External.NucleusAnchorOrder


/-! Private #556, Christian Hissibini. Structural matching criterion for
the nucleus return and prescribed-transition reserves. Small slot families
use the row lower bound; larger families meet every witness by the column
miss bound. This proves Hall coverage for the actual choice relation, not
fidelity of a separately generated table. Candidate until consuming replay.
-/
namespace Erdos556External.RobustHall
set_option autoImplicit false
universe u v

theorem finite_hall_exact_type {ι : Type u} {α : Type v} [Finite ι] [DecidableEq α]
    (choices : ι → Finset α) :
    (∀ slots : Finset ι,slots.card≤(slots.biUnion choices).card) ↔
      ∃ pick : ι → α,Function.Injective pick ∧ ∀ i,pick i∈choices i :=
  Finset.all_card_le_biUnion_card_iff_existsInjective' choices

theorem pool_hall_condition {α : Type u} [DecidableEq α] {s k : Nat}
    (pool : Finset α) (capacity : s≤pool.card) (choices : Fin s → Finset α)
    (inside : ∀ i,choices i ⊆ pool) (row : ∀ i,k≤(choices i).card)
    (column : ∀ w∈pool,(Finset.univ.filter (fun i => w∉choices i)).card≤k) :
    ∀ slots : Finset (Fin s),slots.card≤(slots.biUnion choices).card := by
  classical
  intro slots
  by_cases empty : slots=∅
  · simp [empty]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  by_cases small : slots.card≤k
  · have subset : choices i ⊆ slots.biUnion choices := by
      intro w hw
      exact Finset.mem_biUnion.mpr ⟨i,hi,hw⟩
    exact small.trans ((row i).trans (Finset.card_le_card subset))
  · have full : slots.biUnion choices=pool := by
      apply Finset.Subset.antisymm
      · intro w hw
        obtain ⟨j,_,edge⟩ := Finset.mem_biUnion.mp hw
        exact inside j edge
      · intro w hw
        apply Classical.byContradiction
        intro missing
        have subset : slots ⊆ Finset.univ.filter (fun i => w∉choices i) := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun edge => missing (Finset.mem_biUnion.mpr ⟨j,hj,edge⟩)⟩
        exact small ((Finset.card_le_card subset).trans (column w hw))
    rw [full]
    have bound : slots.card≤s := by simpa only [Fintype.card_fin] using Finset.card_le_univ slots
    exact bound.trans capacity

theorem actual_representatives {α : Type u} [DecidableEq α] {s k : Nat}
    (pool : Finset α) (capacity : s≤pool.card) (choices : Fin s → Finset α)
    (inside : ∀ i,choices i ⊆ pool) (row : ∀ i,k≤(choices i).card)
    (column : ∀ w∈pool,(Finset.univ.filter (fun i => w∉choices i)).card≤k) :
    ∃ pick : Fin s → α,Function.Injective pick ∧ ∀ i,pick i∈choices i :=
  (finite_hall_exact_type choices).mp (pool_hall_condition pool capacity choices inside row column)

end Erdos556External.RobustHall


/-! Private #556, Christian Hissibini. r85 small-type return.
The Hall sets below are the actual common-red witnesses of consecutive
actual anchors. Both row coverage and column misses are proved from the
real defect budget and injectivity of the anchor order.
-/
namespace Erdos556External.NucleusSmallReturn
open RamseyC9 ActualNucleusWitnessFrame NucleusSmallTypeFrame NucleusSmallDefectBudget NucleusAnchorOrder
set_option autoImplicit false
variable {N m : Nat} {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
  {sides : Bool → List (Fin N)} {side : Bool}
  {F : Data colour red green blue sides side m} {bit : Bool}

def choices (T : SmallFrame F bit) (O : Ordered T) (i : Fin m) : Finset (Fin N) :=
  T.kept.toFinset.filter (fun w => colour w (O.order i.castSucc)=F.cliqueColour ∧
    colour w (O.order i.succ)=F.cliqueColour)

theorem row_bound (T : SmallFrame F bit) (O : Ordered T) (tail : 1499≤m) (i : Fin m) :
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

theorem column_bound (T : SmallFrame F bit) (O : Ordered T) (w : Fin N)
    (member : w∈T.kept.toFinset) :
    (Finset.univ.filter (fun i => w∉choices T O i)).card≤4 := by
  classical
  let B := (anchors T).toFinset.filter (fun a => colour w a≠F.cliqueColour)
  have actual := (actual_defect_budget T).2 w (List.mem_toFinset.mp member)
  have count : B.card=(anchors T).countP (fun a => decide (colour w a≠F.cliqueColour)) :=
    (anchors_distinct T).card_eq_countP
  have bound : B.card≤2 := by
    rw [count]
    exact actual
  let L := Finset.univ.filter (fun i : Fin m => colour w (O.order i.castSucc)≠F.cliqueColour)
  let R := Finset.univ.filter (fun i : Fin m => colour w (O.order i.succ)≠F.cliqueColour)
  have leftInjective : Function.Injective (fun i : Fin m => O.order i.castSucc) := by
    intro i j same
    have indices := O.distinct same
    exact Fin.ext (congrArg (fun t : Fin (m+1) => t.val) indices)
  have rightInjective : Function.Injective (fun i : Fin m => O.order i.succ) := by
    intro i j same
    have values := congrArg (fun t : Fin (m+1) => t.val) (O.distinct same)
    exact Fin.ext (by change i.val+1=j.val+1 at values;omega)
  have leftImage : L.image (fun i => O.order i.castSucc) ⊆ B := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (O.inside i.castSucc),(Finset.mem_filter.mp hi).2⟩
  have rightImage : R.image (fun i => O.order i.succ) ⊆ B := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (O.inside i.succ),(Finset.mem_filter.mp hi).2⟩
  have leftCount : L.card≤2 := by
    have images := Finset.card_le_card leftImage
    rw [Finset.card_image_of_injective L leftInjective] at images
    exact images.trans bound
  have rightCount : R.card≤2 := by
    have images := Finset.card_le_card rightImage
    rw [Finset.card_image_of_injective R rightInjective] at images
    exact images.trans bound
  have cover : Finset.univ.filter (fun i => w∉choices T O i) ⊆ L∪R := by
    intro i hi
    have missing := (Finset.mem_filter.mp hi).2
    by_cases first : colour w (O.order i.castSucc)=F.cliqueColour
    · have last : colour w (O.order i.succ)≠F.cliqueColour := by
        intro edge
        exact missing (Finset.mem_filter.mpr ⟨member,first,edge⟩)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,last⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first⟩))
  have total := Finset.card_le_card cover
  have union := Finset.card_union_le L R
  omega

theorem recruit_actual_matching (T : SmallFrame F bit) (O : Ordered T) (tail : 1499≤m) :
    ∃ pick : Fin m → Fin N,Function.Injective pick ∧ ∀ i,pick i∈T.kept ∧
      colour (pick i) (O.order i.castSucc)=F.cliqueColour ∧
      colour (pick i) (O.order i.succ)=F.cliqueColour := by
  classical
  have capacity : m≤T.kept.toFinset.card := by
    rw [List.toFinset_card_of_nodup T.keptDistinct]
    exact T.stock
  obtain ⟨pick,distinct,actual⟩ := RobustHall.actual_representatives (k:=4) T.kept.toFinset capacity
    (choices T O) (fun _ _ hw => (Finset.mem_filter.mp hw).1)
    (row_bound T O tail) (column_bound T O)
  refine ⟨pick,distinct,?_⟩
  intro i
  have fields := Finset.mem_filter.mp (actual i)
  exact ⟨List.mem_toFinset.mp fields.1,fields.2⟩

theorem cycle (T : SmallFrame F bit) (tail : 1499≤m)
    (symmetric : ∀ x y,colour x y=colour y x) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  obtain ⟨O⟩ := NucleusAnchorOrder.prepare T (by omega)
  obtain ⟨pick,pickDistinct,actual⟩ := recruit_actual_matching T O tail
  let G := colourGraph colour symmetric F.cliqueColour
  have apart : ∀ i j,O.order i≠pick j := by
    intro i j same
    have outside := F.outside (pick j) (F.witness_at bit _ (T.subset (actual j).1))
    exact outside (same ▸ anchors_inside_pool T _ (O.inside i))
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


end Erdos556External.NucleusSmallReturn


/-! Private #556, Christian Hissibini. r85 BLOC1:
actual nucleus return in both branches excludes the nucleus alternative;
recruit actual cleaned J at the SAME canonical stage. Initial departure,
paths, global blue-stable cap, density and cycle absence remain explicit.
No nucleus, typed reserve, anchor order, Hall relation/bounds or J supplied.
The separate J return, FLPS and universal master remain OPEN.
-/
namespace Erdos556External.ActualTailJWithoutNucleus
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment ActualTailJFromSparse
set_option autoImplicit false

theorem recruit_same_stage_with_J {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j≤TailLayerLengths.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      (pool (stage initial colour blue j)).length<7*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
      ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,branch⟩ :=
    ActualTailOneSmallType.recruit_same_stage_with_one_small_type tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  refine ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,?_⟩
  rcases branch with nucleus | cleanedJ
  · obtain ⟨side,F,⟨bit,_,largeType⟩,_,_,_⟩ := nucleus
    obtain ⟨T⟩ := NucleusSmallTypeFrame.prepare F tail symmetric cycleFree (both (!side)) (!bit) largeType
    exact False.elim (cycleFree (NucleusSmallReturn.cycle T tail symmetric))
  · exact cleanedJ

end Erdos556External.ActualTailJWithoutNucleus


/-! Private #556, Christian Hissibini. r85 BLOC1:
actual nucleus return in both branches excludes the nucleus alternative;
recruit actual cleaned J at the SAME canonical stage. Initial departure,
paths, global blue-stable cap, density and cycle absence remain explicit.
No nucleus, typed reserve, anchor order, Hall relation/bounds or J supplied.
The separate J return, FLPS and universal master remain OPEN.
-/
namespace Erdos556ActualJWithoutNucleusConformance
open Erdos556External
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior
open ExteriorPartitionBudget DominantBudgetRecruitment ActualTailJFromSparse
set_option autoImplicit false

theorem expected_actual_J_without_nucleus {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j≤TailLayerLengths.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      (pool (stage initial colour blue j)).length<7*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
      ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order := by
  exact Erdos556External.ActualTailJWithoutNucleus.recruit_same_stage_with_J tail initial
    colour symmetric red green blue rg rb gb initialPaths initialDistinct initialApart initialIndependent
    cycleFree initialLower stableCap dominant

end Erdos556ActualJWithoutNucleusConformance

#check Erdos556External.ActualTailJWithoutNucleus.recruit_same_stage_with_J
#print axioms Erdos556External.ActualTailJWithoutNucleus.recruit_same_stage_with_J
#check Erdos556ActualJWithoutNucleusConformance.expected_actual_J_without_nucleus
#print axioms Erdos556ActualJWithoutNucleusConformance.expected_actual_J_without_nucleus
#check Finset.all_card_le_biUnion_card_iff_existsInjective'
#print axioms Finset.all_card_le_biUnion_card_iff_existsInjective'
