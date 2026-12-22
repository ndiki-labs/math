module
import all Erdos556External.C6TriangleFanBlock
import all Erdos556External.C6InducedHull
import all Erdos556External.C6FiveVertexSeed

/-! Christian Hissibini. The union of two full triangle fans, with
disjoint off-core leaf sides, gives an actual fan seed. Its exterior
path obstruction controls the support of the entire block. -/
namespace Erdos556External.C6TriangleSeed

open C6SquareBlocks C6MaximalBicliques C6FanEdgePaths C6IsolatedBlockEdges
open C6FanStrongInduction C6ShortCyclePaths SimpleGraph
open C6StrongInduction C6BlockDisjointnessAdjacent
set_option autoImplicit false
universe u

def side {V : Type u} (G : SimpleGraph V) (hub anchor omitted : V) : Set V :=
  {v | G.Adj hub v ∧ G.Adj anchor v ∧ v ≠ omitted}

def raw {V : Type u} (G : SimpleGraph V) (hub a b : V) : SimpleGraph V :=
  full G hub a ⊔ full G hub b

/-- The two full common-neighbour sets have leaves on both sides
and are disjoint away from their common triangle. -/
structure Seed {V : Type u} (G : SimpleGraph V) (hub a b : V) : Prop where
  hubA : G.Adj hub a
  hubB : G.Adj hub b
  base : G.Adj a b
  separate : Disjoint (side G hub a b) (side G hub b a)
  left : (side G hub a b).Nonempty
  right : (side G hub b a).Nonempty

private theorem raw_le {V : Type u} {G : SimpleGraph V} {hub a b : V} (data : Seed G hub a b) :
    raw G hub a b ≤ G :=
  sup_le
    (chosen_subgraph (G := G) data.hubA.ne (fun _ => hub) (fun _ => .inl rfl)).2.1
    (chosen_subgraph (G := G) data.hubB.ne (fun _ => hub) (fun _ => .inl rfl)).2.1

/-- Give the fan view of the actual union of the full bicliques. -/
noncomputable def fan_view {V : Type u} {G : SimpleGraph V} {hub a b : V} (data : Seed G hub a b) :
    Fans (raw G hub a b) := by
  classical
  let C : Set V := {hub,a,b}
  let L := side G hub a b
  let R := side G hub b a
  let S := L ∪ R
  let other (l : S) : V := if l.val ∈ L then a else b
  have coreH : hub ∈ C := by simp [C]
  have coreA : a ∈ C := by simp [C]
  have coreB : b ∈ C := by simp [C]
  have rightRule (r : S) (hr : r.val ∈ R) : other r = b := by
    have outsideL : r.val ∉ L := fun hl => (Set.disjoint_left.1 data.separate hl) hr
    simp [other,outsideL]
  have leftRule (l : S) (hl : l.val ∈ L) : other l = a := if_pos hl
  have leftEdge {x y : V} (h : (full G hub a).Adj x y) : (raw G hub a b).Adj x y := .inl h
  have rightEdge {x y : V} (h : (full G hub b).Adj x y) : (raw G hub a b).Adj x y := .inr h
  have hubToA : (raw G hub a b).Adj hub a :=
    rightEdge (full_adj.2 (.inl ⟨.inl rfl,data.hubA,data.base.symm⟩))
  have hubToB : (raw G hub a b).Adj hub b :=
    leftEdge (full_adj.2 (.inl ⟨.inl rfl,data.hubB,data.base⟩))
  have edgeBase : (raw G hub a b).Adj a b :=
    leftEdge (full_adj.2 (.inl ⟨.inr rfl,data.hubB,data.base⟩))
  have away : Disjoint C S := by
    rw [Set.disjoint_left]
    intro x hx fan
    have core : x = hub ∨ x = a ∨ x = b := by simpa [C] using hx
    rcases fan with ⟨first,second,away⟩ | ⟨first,second,away⟩
    · exact core.elim first.ne' (fun h => h.elim second.ne' away)
    · exact core.elim first.ne' (fun h => h.elim away second.ne')
  have between {x y : V} (hx : x ∈ C) (hy : y ∈ C) (different : x ≠ y) :
      (raw G hub a b).Adj x y := by
    have xCore : x = hub ∨ x = a ∨ x = b := by simpa [C] using hx
    have yCore : y = hub ∨ y = a ∨ y = b := by simpa [C] using hy
    rcases xCore with rfl | rfl | rfl <;> rcases yCore with rfl | rfl | rfl
    all_goals first
      | exact (different rfl).elim
      | exact hubToA
      | exact hubToA.symm
      | exact hubToB
      | exact hubToB.symm
      | exact edgeBase
      | exact edgeBase.symm
  have classify (anchor omitted : V) (anchorIn : anchor ∈ C) (omittedIn : omitted ∈ C)
      (chooseLeaf : ∀ {y : V}, y ∈ side G hub anchor omitted → ∃ l : S, l.val = y ∧ other l = anchor)
      {x y : V} (place : x = hub ∨ x = anchor) (edges : G.Adj hub y ∧ G.Adj anchor y) :
      (x ∈ C ∧ y ∈ C) ∨ ∃ l : S, y = l.val ∧ (x = hub ∨ x = other l) := by
    by_cases core : y = omitted
    · exact .inl ⟨place.elim (fun h => h.symm ▸ coreH) (fun h => h.symm ▸ anchorIn),core.symm ▸ omittedIn⟩
    obtain ⟨l,value,anchorAt⟩ := chooseLeaf ⟨edges.1,edges.2,core⟩
    exact .inr ⟨l,value.symm,place.imp id (fun h => h.trans anchorAt.symm)⟩
  have useL {y : V} (h : y ∈ L) : ∃ l : S, l.val = y ∧ other l = a :=
    ⟨⟨y,.inl h⟩,rfl,leftRule ⟨y,.inl h⟩ h⟩
  have useR {y : V} (h : y ∈ R) : ∃ l : S, l.val = y ∧ other l = b :=
    ⟨⟨y,.inr h⟩,rfl,rightRule ⟨y,.inr h⟩ h⟩
  refine ⟨C,S,away,hub,coreH,other,?_,?_,between,?_,?_,?_⟩
  · intro l
    rcases l.property with hl | hr
    · rw [leftRule l hl]; exact coreA
    · rw [rightRule l hr]; exact coreB
  · intro l
    rcases l.property with hl | hr
    · rw [leftRule l hl]; exact data.hubA.ne'
    · rw [rightRule l hr]; exact data.hubB.ne'
  · intro l
    rcases l.property with hl | hr
    · exact leftEdge (full_adj.2 (.inl ⟨.inl rfl,hl.1,hl.2.1⟩))
    · exact rightEdge (full_adj.2 (.inl ⟨.inl rfl,hr.1,hr.2.1⟩))
  · intro l
    rcases l.property with hl | hr
    · rw [leftRule l hl]
      exact leftEdge (full_adj.2 (.inl ⟨.inr rfl,hl.1,hl.2.1⟩))
    · rw [rightRule l hr]
      exact rightEdge (full_adj.2 (.inl ⟨.inr rfl,hr.1,hr.2.1⟩))
  · intro x y edge
    rcases edge with onLeft | onRight
    · rcases full_adj.1 onLeft with ⟨root,leaf⟩ | ⟨root,leaf⟩
      · exact (classify a b coreA coreB useL root leaf).imp id Or.inr
      · exact (classify a b coreA coreB useL root leaf).imp And.symm Or.inl
    · rcases full_adj.1 onRight with ⟨root,leaf⟩ | ⟨root,leaf⟩
      · exact (classify b a coreB coreA useR root leaf).imp id Or.inr
      · exact (classify b a coreB coreA useR root leaf).imp And.symm Or.inl

/-- A triangle-fan seed has no short exterior segment, even before its
ambient induced adjacency has been identified. -/
theorem no_exterior {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {hub a b : V} (data : Seed G hub a b) : NoExternalSegment G (raw G hub a b) := by
  classical
  let H := fan_view data
  have onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b := by
    intro v hv
    change v ∈ ({hub,a,b} : Set V) at hv
    change v=hub ∨ v=a ∨ v=b
    simpa using hv
  have anchor (l : H.leaves) : H.other l = a ∨ H.other l = b := by
    change (if l.val ∈ side G hub a b then a else b) = a ∨
      (if l.val ∈ side G hub a b then a else b) = b
    split <;> simp
  have left : ∃ l, H.other l = a := by
    obtain ⟨x,hx⟩ := data.left
    exact ⟨⟨x,.inl hx⟩,if_pos hx⟩
  have right : ∃ l, H.other l = b := by
    obtain ⟨x,hx⟩ := data.right
    have outside : x ∉ side G hub a b := fun hx' => Set.disjoint_left.1 data.separate hx' hx
    exact ⟨⟨x,.inr hx⟩,if_neg outside⟩
  have commonA (x : V) (hx : G.Adj H.hub x) (ax : G.Adj a x) : x ∈ (raw G hub a b).support := by
    have edge : (full G hub a).Adj hub x := full_adj.2 (.inl ⟨.inl rfl,hx,ax⟩)
    have inRaw : (raw G hub a b).Adj hub x := .inl edge
    exact inRaw.symm.mem_support_left
  have commonB (x : V) (hx : G.Adj H.hub x) (bx : G.Adj b x) : x ∈ (raw G hub a b).support := by
    have edge : (full G hub b).Adj hub x := full_adj.2 (.inl ⟨.inl rfl,hx,bx⟩)
    have inRaw : (raw G hub a b).Adj hub x := .inr edge
    exact inRaw.symm.mem_support_left
  exact triangle_no_outside H no6 (raw_le data) (by change a ∈ ({hub,a,b} : Set V); simp)
    (by change b ∈ ({hub,a,b} : Set V); simp) data.base.ne onlyCore anchor left right commonA commonB

/-- A maximal family containing the two disjoint-sided fans has exactly
the vertex support of the seed. -/
theorem support_of_pair {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6) (family : Block G)
    {hub a b : V} (data : Seed G hub a b) (left right : Biclique G)
    (leftMem : left ∈ family.val) (rightMem : right ∈ family.val)
    (leftShape : left.val = full G hub a) (rightShape : right.val = full G hub b) :
    raw G hub a b ≤ graph family ∧ (graph family).support = (raw G hub a b).support := by
  have leftLe : full G hub a ≤ graph family := by
    rw [← leftShape]
    exact le_iSup (fun i : ↥family.val => i.val.val) ⟨left,leftMem⟩
  have rightLe : full G hub b ≤ graph family := by
    rw [← rightShape]
    exact le_iSup (fun i : ↥family.val => i.val.val) ⟨right,rightMem⟩
  have seedIncluded : raw G hub a b ≤ graph family := sup_le leftLe rightLe
  have seedLe : left.val ≤ raw G hub a b := by rw [leftShape]; exact le_sup_left
  have limit := (C6InducedHull.block_support (raw_le data) (no_exterior no6 data) family left leftMem seedLe).2
  refine ⟨seedIncluded, le_antisymm limit ?_⟩
  intro x xh
  obtain ⟨y,edge⟩ := (mem_support (raw G hub a b)).1 xh
  exact (mem_support (graph family)).2 ⟨y,seedIncluded edge⟩

private def flipped {V : Type u} {G : SimpleGraph V} {hub a b : V} (data : Seed G hub a b) :
    Seed G hub b a :=
  ⟨data.hubB,data.hubA,data.base.symm,data.separate.symm,data.right,data.left⟩

private theorem no_chord_in_side {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {hub a b x y : V} (data : Seed G hub a b)
    (xLeft : x ∈ side G hub a b) (yLeft : y ∈ side G hub a b) (xy : G.Adj x y) : False := by
  obtain ⟨r,rRight⟩ := data.right
  have xr : x ≠ r := fun eq => Set.disjoint_left.1 data.separate xLeft (eq.symm ▸ rRight)
  have yr : y ≠ r := fun eq => Set.disjoint_left.1 data.separate yLeft (eq.symm ▸ rRight)
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    xy yLeft.2.1.symm data.base rRight.2.1 rRight.1.symm xLeft.1
    (by simp [List.nodup_cons,xy.ne,xLeft.2.1.ne',xLeft.2.2,xr,xLeft.1.ne',
      yLeft.2.1.ne',yLeft.2.2,yr,yLeft.1.ne',data.base.ne,rRight.2.2.symm,data.hubA.ne',
      rRight.2.1.ne,data.hubB.ne',rRight.1.ne']))

private theorem single_with_cross_chord {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {hub a b x y : V} (data : Seed G hub a b)
    (xLeft : x ∈ side G hub a b) (yRight : y ∈ side G hub b a) (xy : G.Adj x y)
    {z : V} (zLeft : z ∈ side G hub a b) : z = x := by
  classical
  by_contra zx
  have yz : y ≠ z := fun eq => Set.disjoint_left.1 data.separate zLeft (eq ▸ yRight)
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    xy yRight.2.1.symm data.base.symm zLeft.2.1 zLeft.1.symm xLeft.1
    (by simp [List.nodup_cons,xy.ne,xLeft.2.2,xLeft.2.1.ne',(Ne.symm (show z ≠ x from zx)),xLeft.1.ne',
      yRight.2.1.ne',yRight.2.2,yz,yRight.1.ne',data.base.ne',zLeft.2.2.symm,
      data.hubB.ne',zLeft.2.1.ne,data.hubA.ne',zLeft.1.ne']))

def LocalResult {V : Type u} (G : SimpleGraph V) (family : Block G) : Prop :=
  (StronglyInduced G (graph family) ∧ AdjacentThroughThird (graph family)) ∧
  ∃ J : SimpleGraph V, J ≤ graph family ∧
    Nat.card (graph family).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
    ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph family ≤ J → AvoidsShortCyclesOn X (graph family)

private theorem equal_to_seed {V : Type u} [Fintype V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (family : Block G) {hub a b : V} (data : Seed G hub a b)
    (same : graph family = raw G hub a b) : LocalResult G family := by
  classical
  have matched {B : SimpleGraph V} (equal : graph family = B) (H : Fans B)
      (ha : a ∈ H.core) (hb : b ∈ H.core)
      (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b)
      (anchors : ∀ l, H.other l = a ∨ H.other l = b)
      (left : ∃ l, H.other l = a) (right : ∃ l, H.other l = b) :
      LocalResult G family := by
    subst B
    exact C6TriangleFanBlock.retain family H no6 ha hb data.base.ne onlyCore anchors left right
  let H := fan_view data
  refine matched same H (by change a ∈ ({hub,a,b} : Set V); simp)
    (by change b ∈ ({hub,a,b} : Set V); simp) ?_ ?_ ?_ ?_
  · intro v hv
    change v ∈ ({hub,a,b} : Set V) at hv
    change v=hub ∨ v=a ∨ v=b
    simpa using hv
  · intro l
    change (if l.val ∈ side G hub a b then a else b) = a ∨
      (if l.val ∈ side G hub a b then a else b) = b
    split <;> simp
  · obtain ⟨x,hx⟩ := data.left
    exact ⟨⟨x,.inl hx⟩,if_pos hx⟩
  · obtain ⟨x,hx⟩ := data.right
    have away : x ∉ side G hub a b := fun hl => Set.disjoint_left.1 data.separate hl hx
    exact ⟨⟨x,.inr hx⟩,if_neg away⟩

private theorem core_to_leaf {V : Type u} {G : SimpleGraph V} {hub a b v w : V} (data : Seed G hub a b)
    (vCore : v ∈ (fan_view data).core) (leaf : w ∈ (fan_view data).leaves) (vw : G.Adj v w) :
    (raw G hub a b).Adj v w := by
  have hubW : G.Adj hub w := leaf.elim And.left And.left
  have places : v = hub ∨ v = a ∨ v = b := by
    change v ∈ ({hub,a,b} : Set V) at vCore
    simpa using vCore
  rcases places with rfl | rfl | rfl
  · rcases leaf with onLeft | onRight
    · exact .inl (full_adj.2 (.inl ⟨.inl rfl,hubW,onLeft.2.1⟩))
    · exact .inr (full_adj.2 (.inl ⟨.inl rfl,hubW,onRight.2.1⟩))
  · exact .inl (full_adj.2 (.inl ⟨.inr rfl,hubW,vw⟩))
  · exact .inr (full_adj.2 (.inl ⟨.inr rfl,hubW,vw⟩))

private theorem five_from_cross_chord {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (seed : Biclique G) (member : seed ∈ family.val)
    {hub a b x y : V} (data : Seed G hub a b)
    (seedIncluded : raw G hub a b ≤ graph family) (support : (graph family).support = (raw G hub a b).support)
    (xLeft : x ∈ side G hub a b) (yRight : y ∈ side G hub b a) (chord : (graph family).Adj x y) :
    LocalResult G family := by
  classical
  let H := fan_view data
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  have xy : G.Adj x y := sub chord
  let labels := [x,b,y,a,hub]
  have distinct : labels.Nodup := by
    simp [labels,List.nodup_cons,xLeft.2.2,xy.ne,xLeft.2.1.ne',xLeft.1.ne',
      yRight.2.1.ne,data.base.ne',data.hubB.ne',yRight.2.2,yRight.1.ne',data.hubA.ne']
  let f : Fin 5 ↪ V :=
    { toFun := fun i => labels[i.val]'(by exact i.isLt)
      inj' := fun i j same => Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same) }
  have blockInside : (graph family).support ⊆ Set.range f := by
    intro v hv
    rw [support] at hv
    rcases C6TriangleFanBlock.support_cases H hv with vCore | vLeaf
    · have places : v = hub ∨ v = a ∨ v = b := by
        change v ∈ ({hub,a,b} : Set V) at vCore
        simpa using vCore
      rcases places with rfl | rfl | rfl
      · exact ⟨4,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨1,rfl⟩
    · rcases vLeaf with vLeft | vRight
      · exact ⟨0,(single_with_cross_chord no6 data xLeft yRight xy vLeft).symm⟩
      · exact ⟨2,(single_with_cross_chord no6 (flipped data) yRight xLeft xy.symm vRight).symm⟩
  have seedLe : seed.val ≤ graph family :=
    le_iSup (fun i : ↥family.val => i.val.val) ⟨seed,member⟩
  have seedInside : seed.val.support ⊆ Set.range f := by
    intro v hv
    obtain ⟨w,edge⟩ := (mem_support seed.val).1 hv
    exact blockInside ((seedLe edge).mem_support_left)
  have leftEdge {u v : V} (e : (full G hub a).Adj u v) : (graph family).Adj u v := seedIncluded (.inl e)
  have rightEdge {u v : V} (e : (full G hub b).Adj u v) : (graph family).Adj u v := seedIncluded (.inr e)
  have e03 : (graph family).Adj x a := (leftEdge (full_adj.2 (.inl ⟨.inr rfl,xLeft.1,xLeft.2.1⟩))).symm
  have e04 : (graph family).Adj x hub := (leftEdge (full_adj.2 (.inl ⟨.inl rfl,xLeft.1,xLeft.2.1⟩))).symm
  have e12 : (graph family).Adj b y := rightEdge (full_adj.2 (.inl ⟨.inr rfl,yRight.1,yRight.2.1⟩))
  have e13 : (graph family).Adj b a := rightEdge (full_adj.2 (.inl ⟨.inr rfl,data.hubA,data.base.symm⟩))
  have e14 : (graph family).Adj b hub := (leftEdge (full_adj.2 (.inl ⟨.inl rfl,data.hubB,data.base⟩))).symm
  have e24 : (graph family).Adj y hub := (rightEdge (full_adj.2 (.inl ⟨.inl rfl,yRight.1,yRight.2.1⟩))).symm
  have e34 : (graph family).Adj a hub := (rightEdge (full_adj.2 (.inl ⟨.inl rfl,data.hubA,data.base.symm⟩))).symm
  apply C6FiveVertexSeed.block_of_seed no6 family seed member f seedInside
  intro i j edge
  fin_cases i <;> fin_cases j <;> first
    | exact chord
    | exact e03
    | exact e04
    | exact e12
    | exact e13
    | exact e14
    | exact e24
    | exact e34
    | exact chord.symm
    | exact e03.symm
    | exact e04.symm
    | exact e12.symm
    | exact e13.symm
    | exact e14.symm
    | exact e24.symm
    | exact e34.symm
    | exact (by decide : ¬ C6FiveVertexTemplate.adj _ _) edge |>.elim

/-- Recruit the entire block from a pair of triangle fans. Any extra
edge forces the five-vertex alternative. -/
theorem retain_pair {V : Type u} [Fintype V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (family : Block G) {hub a b : V} (data : Seed G hub a b) (left right : Biclique G)
    (leftMem : left ∈ family.val) (rightMem : right ∈ family.val)
    (leftShape : left.val = full G hub a) (rightShape : right.val = full G hub b) :
    LocalResult G family := by
  classical
  obtain ⟨seedIncluded,support⟩ := support_of_pair no6 family data left right leftMem rightMem leftShape rightShape
  by_cases equal : graph family ≤ raw G hub a b
  · exact equal_to_seed no6 family data (le_antisymm equal seedIncluded)
  change ¬ (∀ x y, (graph family).Adj x y → (raw G hub a b).Adj x y) at equal
  obtain ⟨x,missingX⟩ := Classical.not_forall.mp equal
  obtain ⟨y,missingY⟩ := Classical.not_forall.mp missingX
  obtain ⟨chord,missing⟩ := Classical.not_imp.mp missingY
  have xy := (graph_le_allSquares family).trans (allSquares_le G) chord
  have hx : x ∈ (raw G hub a b).support := support ▸ chord.mem_support_left
  have hy : y ∈ (raw G hub a b).support := support ▸ chord.symm.mem_support_left
  let H := fan_view data
  rcases C6TriangleFanBlock.support_cases H hx with xCore | xLeaf <;> rcases C6TriangleFanBlock.support_cases H hy with yCore | yLeaf
  · exact (missing (H.central xCore yCore xy.ne)).elim
  · exact (missing (core_to_leaf data xCore yLeaf xy)).elim
  · exact (missing (core_to_leaf data yCore xLeaf xy.symm).symm).elim
  rcases xLeaf with xLeft | xRight <;> rcases yLeaf with yLeft | yRight
  · exact (no_chord_in_side no6 data xLeft yLeft xy).elim
  · exact five_from_cross_chord no6 family left leftMem data seedIncluded support xLeft yRight chord
  · exact five_from_cross_chord no6 family left leftMem data seedIncluded support yLeft xRight chord.symm
  · exact (no_chord_in_side no6 (flipped data) xRight yRight xy).elim

#check support_of_pair
#check retain_pair
#print axioms support_of_pair
#print axioms retain_pair

end Erdos556External.C6TriangleSeed
