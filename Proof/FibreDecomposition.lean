module
import all RamseyC9.BlockDecomposition
import all RamseyC9.Stable15

namespace RamseyC9

private def Graph.SimplePath.prefix {G : Graph n} {a b : Fin n}
    (path : G.SimplePath d a b) (last : Fin (d + 1)) :
    G.SimplePath last.val a (path.vertex last) where
  vertex := path.vertex ∘ Fin.castLE (by have := last.isLt; omega)
  injective := fun _ _ h => Fin.ext (congrArg (fun i : Fin (d + 1) => i.val) (path.injective h))
  first := path.first
  last := congrArg path.vertex (Fin.ext rfl)
  consecutive i := path.consecutive ⟨i.val, by have := i.isLt; have := last.isLt; omega⟩

private def Graph.ReachesAvoiding (G : Graph n) (removed start finish : Fin n) : Prop :=
  ∃ (length : Nat) (path : G.SimplePath length start finish), ∀ i, path.vertex i ≠ removed

private theorem Graph.reaches_avoiding_self (G : Graph n) {removed start : Fin n}
    (h : start ≠ removed) : G.ReachesAvoiding removed start start :=
  ⟨0, ⟨fun _ => start, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), rfl, rfl, Fin.elim0⟩, fun _ => h⟩

private theorem Graph.reaches_avoiding_finish {G : Graph n} {removed start finish : Fin n}
    (h : G.ReachesAvoiding removed start finish) : finish ≠ removed := by
  obtain ⟨length, path, hpath⟩ := h
  exact path.last ▸ hpath (Fin.last length)

private theorem Graph.reaches_avoiding_extend {G : Graph n} {removed start finish next : Fin n}
    (hpath : G.ReachesAvoiding removed start finish) (hne : next ≠ removed)
    (hedge : G.Adj finish next) : G.ReachesAvoiding removed start next := by
  obtain ⟨length, path, hav⟩ := hpath
  by_cases hmem : ∃ i, path.vertex i = next
  · obtain ⟨i, rfl⟩ := hmem
    exact ⟨i.val, path.prefix i, fun j => hav _⟩
  · refine ⟨length + 1, path.snoc next (fun i hi => hmem ⟨i, hi⟩) hedge, ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa [Graph.SimplePath.snoc] using hne
    | cast i => simpa [Graph.SimplePath.snoc] using hav i

/-- The sides of a separator share its vertex, so each side is induced and
every edge belongs to exactly one side. -/
private structure Graph.VertexSplit (G : Graph n) where
  joint : Fin n
  left : Fin n → Prop
  right : Fin n → Prop
  cover : ∀ x, left x ∨ right x
  left_joint : left joint
  right_joint : right joint
  overlap : ∀ x, left x → right x → x = joint
  left_only : ∃ x, left x ∧ ¬ right x
  right_only : ∃ x, right x ∧ ¬ left x
  no_cross : ∀ {x y}, left x → ¬ right x → right y → ¬ left y → ¬ G.Adj x y

private theorem Graph.exists_vertex_split (G : Graph n) (hn : 3 ≤ n)
    (hconn : ¬ G.IsTwoConnected) : Nonempty G.VertexSplit := by
  classical
  have hfailure : ∃ t x y, x ≠ t ∧ y ≠ t ∧ ¬ G.ReachesAvoiding t x y := by
    apply Classical.byContradiction
    intro h
    apply hconn
    refine ⟨hn, fun t x y hx hy => ?_⟩
    exact Classical.byContradiction fun hpath => h ⟨t, x, y, hx, hy, hpath⟩
  obtain ⟨t, x, y, hx, hy, hunreachable⟩ := hfailure
  let reaches := G.ReachesAvoiding t x
  let left := fun v => v = t ∨ reaches v
  let right := fun v => ¬ reaches v
  have hreach : reaches x := G.reaches_avoiding_self hx
  refine ⟨⟨t, left, right, ?_, Or.inl rfl, ?_, ?_, ⟨x, Or.inr hreach, not_not_intro hreach⟩,
    ⟨y, hunreachable, ?_⟩, ?_⟩⟩
  · intro v
    by_cases hv : reaches v
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
  · intro h
    exact G.reaches_avoiding_finish h rfl
  · intro v hl hr
    exact hl.resolve_right hr
  · exact fun h => h.elim hy hunreachable
  · intro a b _ hna _ hnb hab
    exact hnb (Or.inr (G.reaches_avoiding_extend
      (Classical.byContradiction hna) (fun h => hnb (Or.inl h)) hab))


private def selectVertices (p : Fin n → Prop) [DecidablePred p] : List (Fin n) :=
  (List.finRange n).filter fun x => decide (p x)

private theorem mem_selectVertices (p : Fin n → Prop) [DecidablePred p] (x : Fin n) :
    x ∈ selectVertices p ↔ p x := by
  simp [selectVertices, List.mem_finRange]

private theorem selectVertices_sorted (p : Fin n → Prop) [DecidablePred p] :
    (selectVertices p).Pairwise (fun a b => a < b) :=
  (List.pairwise_lt_finRange n).filter _

private def VertexSubset.select (p : Fin n → Prop) [DecidablePred p] : VertexSubset n where
  order := (selectVertices p).length
  vertex i := (selectVertices p)[i.val]'i.isLt
  injective := by
    intro i j h
    have hn : (selectVertices p).Nodup := (List.nodup_finRange n).filter _
    exact Fin.ext (hn.eq_of_getElem_eq _ _ h)

private theorem VertexSubset.select_lt (p : Fin n → Prop) [DecidablePred p]
    {i j : Fin (VertexSubset.select p).order} (h : i < j) :
    (VertexSubset.select p).vertex i < (VertexSubset.select p).vertex j :=
  List.pairwise_iff_getElem.mp (selectVertices_sorted p) i.val j.val i.isLt j.isLt h

private theorem VertexSubset.select_mem (p : Fin n → Prop) [DecidablePred p]
    (i : Fin (VertexSubset.select p).order) : p ((VertexSubset.select p).vertex i) :=
  (mem_selectVertices p _).mp (List.getElem_mem i.isLt)

private theorem VertexSubset.select_surj (p : Fin n → Prop) [DecidablePred p]
    {v : Fin n} (hv : p v) : ∃ i, (VertexSubset.select p).vertex i = v := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ((mem_selectVertices p v).mpr hv)
  exact ⟨⟨i, hi⟩, he⟩

private theorem VertexSubset.select_order_lt (p : Fin n → Prop) [DecidablePred p]
    {v : Fin n} (hv : ¬ p v) : (VertexSubset.select p).order < n := by
  have sub : (selectVertices p).Sublist (List.finRange n) := List.filter_sublist
  apply Nat.lt_of_not_ge
  intro hge
  change n ≤ (selectVertices p).length at hge
  have hlength : (List.finRange n).length ≤ (selectVertices p).length := by simpa only [List.length_finRange] using hge
  exact hv ((mem_selectVertices p v).mp
    (sub.eq_of_length_le hlength ▸ List.mem_finRange v))

private theorem VertexSubset.select_order_pos (p : Fin n → Prop) [DecidablePred p]
    {v : Fin n} (hv : p v) : 0 < (VertexSubset.select p).order := by
  obtain ⟨i, _⟩ := VertexSubset.select_surj p hv
  exact Nat.zero_lt_of_lt i.isLt

private theorem Graph.VertexSplit.side_orders {G : Graph n} (S : G.VertexSplit)
    [DecidablePred S.left] [DecidablePred S.right] :
    (VertexSubset.select S.left).order + (VertexSubset.select S.right).order = n + 1 := by
  let rest := selectVertices fun x => ¬ S.left x
  have hrest : rest.Nodup := (List.nodup_finRange n).filter _
  have hr : (selectVertices S.right).Nodup := (List.nodup_finRange n).filter _
  have hj : S.joint ∉ rest := fun h => (mem_selectVertices (fun x => ¬ S.left x) _).mp h S.left_joint
  have heq : (selectVertices S.right).Perm (S.joint :: rest) := by
    apply (List.perm_ext_iff_of_nodup hr (List.nodup_cons.mpr ⟨hj, hrest⟩)).mpr
    intro x
    simp only [mem_selectVertices, List.mem_cons, rest]
    constructor
    · intro h
      by_cases hl : S.left x
      · exact Or.inl (S.overlap x hl h)
      · exact Or.inr hl
    · rintro (rfl | hn)
      · exact S.right_joint
      · exact (S.cover x).resolve_left hn
  have hlen := List.length_eq_countP_add_countP (fun x => decide (S.left x)) (l := List.finRange n)
  simp only [List.length_finRange, List.countP_eq_length_filter, decide_eq_true_eq] at hlen
  have hright := heq.length_eq
  change (selectVertices S.right).length = rest.length + 1 at hright
  change n = (selectVertices S.left).length + rest.length at hlen
  change (selectVertices S.left).length + (selectVertices S.right).length = n + 1
  omega

private def VertexSubset.mapEdge (b : VertexSubset n) (e : Fin b.order × Fin b.order) :
    Fin n × Fin n :=
  (b.vertex e.1, b.vertex e.2)

private theorem VertexSubset.mapEdge_injective (b : VertexSubset n) :
    Function.Injective b.mapEdge :=
  fun _ _ h => Prod.ext (b.injective (congrArg Prod.fst h)) (b.injective (congrArg Prod.snd h))

private theorem Graph.mem_selectedEdges (G : Graph n) (p : Fin n → Prop) [DecidablePred p]
    (e : Fin n × Fin n) :
    e ∈ ((G.induced (VertexSubset.select p).vertex).orderedEdges.map
      (VertexSubset.select p).mapEdge) ↔ e ∈ G.orderedEdges ∧ p e.1 ∧ p e.2 := by
  constructor
  · intro hm
    obtain ⟨⟨i, j⟩, hi, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hlt, ha⟩ := Graph.mem_orderedEdges.mp hi
    exact ⟨Graph.mem_orderedEdges.mpr ⟨VertexSubset.select_lt p hlt, ha⟩,
      VertexSubset.select_mem p i, VertexSubset.select_mem p j⟩
  · rintro ⟨hm, hfirst, hsecond⟩
    obtain ⟨i, he₁⟩ := VertexSubset.select_surj p hfirst
    obtain ⟨j, he₂⟩ := VertexSubset.select_surj p hsecond
    obtain ⟨hlt, ha⟩ := Graph.mem_orderedEdges.mp hm
    have hij : i < j := by
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact h
      · apply False.elim
        have he : e.1 = e.2 := he₁.symm.trans (he₂ ▸ congrArg (VertexSubset.select p).vertex (Fin.ext h))
        exact Fin.ne_of_lt hlt he
      · have hgt := VertexSubset.select_lt p (show j < i from h)
        rw [he₁, he₂] at hgt
        exact False.elim (Nat.lt_asymm hlt hgt)
    refine List.mem_map.mpr ⟨(i, j), Graph.mem_orderedEdges.mpr ⟨hij, ?_⟩, Prod.ext he₁ he₂⟩
    change G.Adj ((VertexSubset.select p).vertex i) ((VertexSubset.select p).vertex j)
    simpa only [he₁, he₂] using ha

private theorem Graph.VertexSplit.edge_covered {G : Graph n} (S : G.VertexSplit)
    {x y : Fin n} (he : G.Adj x y) : (S.left x ∧ S.left y) ∨ (S.right x ∧ S.right y) := by
  classical
  by_cases hx : S.left x
  · by_cases hy : S.left y
    · exact Or.inl ⟨hx, hy⟩
    · have hry := (S.cover y).resolve_left hy
      exact Or.inr ⟨Classical.byContradiction (fun hrx => S.no_cross hx hrx hry hy he), hry⟩
  · have hrx := (S.cover x).resolve_left hx
    exact Or.inr ⟨hrx, Classical.byContradiction (fun hry =>
      S.no_cross ((S.cover y).resolve_right hry) hry hrx hx (G.symmetric he))⟩

private theorem Graph.VertexSplit.edge_count {G : Graph n} (S : G.VertexSplit)
    [DecidablePred S.left] [DecidablePred S.right] :
    G.edgeCount = (G.induced (VertexSubset.select S.left).vertex).edgeCount +
      (G.induced (VertexSubset.select S.right).vertex).edgeCount := by
  let L := VertexSubset.select S.left
  let R := VertexSubset.select S.right
  let EL := (G.induced L.vertex).orderedEdges.map L.mapEdge
  let ER := (G.induced R.vertex).orderedEdges.map R.mapEdge
  have hL : EL.Nodup := List.pairwise_map.mpr
    ((G.induced L.vertex).orderedEdges_nodup.imp fun hne h => hne (L.mapEdge_injective h))
  have hR : ER.Nodup := List.pairwise_map.mpr
    ((G.induced R.vertex).orderedEdges_nodup.imp fun hne h => hne (R.mapEdge_injective h))
  have hdisj : (EL ++ ER).Nodup := List.nodup_append.mpr ⟨hL, hR, by
    intro e he e' he' h
    subst e'
    obtain ⟨hg, hl₁, hl₂⟩ := (G.mem_selectedEdges S.left e).mp he
    obtain ⟨_, hr₁, hr₂⟩ := (G.mem_selectedEdges S.right e).mp he'
    exact Fin.ne_of_lt (Graph.mem_orderedEdges.mp hg).1
      ((S.overlap _ hl₁ hr₁).trans (S.overlap _ hl₂ hr₂).symm)⟩
  have hperm : G.orderedEdges.Perm (EL ++ ER) := by
    apply (List.perm_ext_iff_of_nodup G.orderedEdges_nodup hdisj).mpr
    intro e
    rw [List.mem_append, G.mem_selectedEdges S.left e, G.mem_selectedEdges S.right e]
    constructor
    · intro hm
      rcases S.edge_covered (Graph.mem_orderedEdges.mp hm).2 with h | h
      · exact Or.inl ⟨hm, h⟩
      · exact Or.inr ⟨hm, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  simp only [Graph.edgeCount_eq_length_orderedEdges]
  simpa only [EL, ER, L, R, List.length_append, List.length_map] using hperm.length_eq


private def VertexSubset.lift (side : VertexSubset n) (piece : VertexSubset side.order) :
    VertexSubset n where
  order := piece.order
  vertex := side.vertex ∘ piece.vertex
  injective := side.injective.comp piece.injective

/-- Each exterior point has a unique label in the piece. The label is
constant along any edge with at least one exterior endpoint. -/
def Graph.Anchoring (G : Graph n) (b : VertexSubset n) : Prop :=
  ∃ f : Fin n → Fin b.order, (∀ i, f (b.vertex i)=i) ∧
    ∀ x y, (∀ i,b.vertex i≠x) → G.Adj x y → f x=f y

structure Graph.FibreDecomposition (G : Graph n) where
  blocks : List (VertexSubset n)
  order_ge_two : ∀ b ∈ blocks, 2 ≤ b.order
  connected : ∀ b ∈ blocks, b.order = 2 ∨ (G.induced b.vertex).IsTwoConnected
  vertex_budget : (blocks.map fun b => b.order - 1).sum ≤ n - 1
  edge_sum : G.edgeCount = (blocks.map fun b => (G.induced b.vertex).edgeCount).sum
  outside_attachment : ∀ b ∈ blocks, G.Anchoring b

private theorem Graph.FibreDecomposition.lift_attachment {G : Graph n} {p : Fin n → Prop}
    [DecidablePred p] (D : (G.induced (VertexSubset.select p).vertex).FibreDecomposition)
    (joint : Fin n) (retained : p joint)
    (hattach : ∀ x v, ¬ p x → p v → G.Adj x v → v = joint)
    (b : VertexSubset (VertexSubset.select p).order) (hb : b ∈ D.blocks) :
    G.Anchoring ((VertexSubset.select p).lift b) := by
  classical
  obtain ⟨f,fixed,flat⟩ := D.outside_attachment b hb
  let A := VertexSubset.select p
  let choose : ∀ x, p x → Fin A.order := fun x h=>Classical.choose (VertexSubset.select_surj p h)
  have right (x : Fin n) (h : p x) : A.vertex (choose x h)=x :=
    Classical.choose_spec (VertexSubset.select_surj p h)
  let F := fun x=>if h : p x then f (choose x h) else f (choose joint retained)
  have matchF (i : Fin A.order) : F (A.vertex i)=f i := by
    have h := VertexSubset.select_mem p i
    unfold F
    rw [dite_eq_left h]
    exact congrArg f (A.injective (right _ h))
  have remote (x : Fin n) (h : ¬p x) : F x=F joint := by
    unfold F
    rw [dite_eq_right h,dite_eq_left retained]
  refine ⟨F,fun i=>(matchF (b.vertex i)).trans (fixed i),?_⟩
  intro x y outside edge
  by_cases hx : p x
  · by_cases hy : p y
    · obtain ⟨i,hi⟩ := VertexSubset.select_surj p hx
      obtain ⟨j,hj⟩ := VertexSubset.select_surj p hy
      subst x;subst y
      rw [matchF,matchF]
      exact flat i j (fun k e=>outside k (congrArg A.vertex e)) edge
    exact (congrArg F (hattach _ _ hy hx (G.symmetric edge))).trans (remote y hy).symm
  by_cases hy : p y
  · exact (remote x hx).trans (congrArg F (hattach _ _ hx hy edge)).symm
  exact (remote x hx).trans (remote y hy).symm

private theorem Graph.VertexSplit.merge {G : Graph n} (S : G.VertexSplit)
    [DecidablePred S.left] [DecidablePred S.right]
    (L : (G.induced (VertexSubset.select S.left).vertex).FibreDecomposition)
    (R : (G.induced (VertexSubset.select S.right).vertex).FibreDecomposition) :
    Nonempty G.FibreDecomposition := by
  let A := VertexSubset.select S.left
  let B := VertexSubset.select S.right
  let pieces := (L.blocks.map A.lift) ++ (R.blocks.map B.lift)
  have hpieces (b : VertexSubset n) (hb : b ∈ pieces) :
      (∃ x ∈ L.blocks, A.lift x = b) ∨ (∃ x ∈ R.blocks, B.lift x = b) := by
    simpa only [pieces, List.mem_append, List.mem_map] using hb
  refine ⟨{
    blocks := pieces
    order_ge_two := ?_
    connected := ?_
    vertex_budget := ?_
    edge_sum := ?_
    outside_attachment := ?_
  }⟩
  · intro b hb
    rcases hpieces b hb with ⟨_, hx, rfl⟩ | ⟨_, hx, rfl⟩
    · exact L.order_ge_two _ hx
    · exact R.order_ge_two _ hx
  · intro b hb
    rcases hpieces b hb with ⟨_, hx, rfl⟩ | ⟨_, hx, rfl⟩
    · exact L.connected _ hx
    · exact R.connected _ hx
  · have horders := S.side_orders
    have hA := VertexSubset.select_order_pos S.left S.left_joint
    have hB := VertexSubset.select_order_pos S.right S.right_joint
    have hL := L.vertex_budget
    have hR := R.vertex_budget
    simp only [pieces, List.map_append, List.map_map, List.sum_append, Function.comp_def,
      VertexSubset.lift]
    exact Nat.le_trans (Nat.add_le_add hL hR) (by omega)
  · rw [S.edge_count, L.edge_sum, R.edge_sum]
    simp only [pieces, List.map_append, List.map_map, List.sum_append, Function.comp_def]
    rfl
  · intro b hb
    rcases hpieces b hb with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · refine L.lift_attachment S.joint S.left_joint (fun u w hu hw hadj => ?_) v hv
      have hru := (S.cover u).resolve_left hu
      have hrw : S.right w := Classical.byContradiction fun hn =>
        S.no_cross hw hn hru hu (G.symmetric hadj)
      exact S.overlap w hw hrw
    · refine R.lift_attachment S.joint S.right_joint (fun u w hu hw hadj => ?_) v hv
      have hlu := (S.cover u).resolve_right hu
      have hlw : S.left w := Classical.byContradiction fun hn =>
        S.no_cross hlu hu hw hn hadj
      exact S.overlap w hlw hw

private theorem Graph.edge_count_zero_of_order_lt_two (G : Graph n) (hn : n < 2) :
    G.edgeCount = 0 := by
  have he : G.orderedEdges = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e hm
    have hlt := (Graph.mem_orderedEdges.mp hm).1
    have h₂ := e.2.isLt
    change e.1.val < e.2.val at hlt
    omega
  simp [Graph.edgeCount_eq_length_orderedEdges, he]

private theorem Graph.empty_decomposition (G : Graph n) (he : G.edgeCount = 0) :
    Nonempty G.FibreDecomposition :=
  ⟨{
    blocks := []
    order_ge_two := by simp
    connected := by simp
    vertex_budget := by simp
    edge_sum := by simpa using he
    outside_attachment := by simp
  }⟩

private theorem Graph.single_block (G : Graph n) (hn : 2 ≤ n)
    (hconnected : n = 2 ∨ G.IsTwoConnected) : Nonempty G.FibreDecomposition := by
  let block : VertexSubset n := ⟨n, id, fun _ _ h => h⟩
  have hid : G.induced id = G := by cases G; rfl
  refine ⟨{
    blocks := [block]
    order_ge_two := ?_
    connected := ?_
    vertex_budget := by simp [block]
    edge_sum := by simpa [block] using congrArg Graph.edgeCount hid.symm
    outside_attachment := ?_
  }⟩
  · intro b hb
    rw [List.mem_singleton.mp hb]
    exact hn
  · intro b hb
    rw [List.mem_singleton.mp hb]
    simpa only [block, hid] using hconnected
  · intro b hb
    have he := List.mem_singleton.mp hb
    subst b
    exact ⟨id,fun i=>rfl,fun x y h _=>False.elim (h x rfl)⟩

/-- Every finite simple graph has the induced block decomposition needed for
the Ramsey bounds. Split at a vertex whose deletion separates two vertices,
and recurse on both proper induced sides. -/
theorem Graph.exists_fibreDecomposition (G : Graph n) : Nonempty G.FibreDecomposition := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : G.edgeCount = 0
    · exact G.empty_decomposition he
    have horder : 2 ≤ n := by
      apply Nat.le_of_not_lt
      exact fun h => he (G.edge_count_zero_of_order_lt_two h)
    by_cases htwo : n = 2
    · exact G.single_block horder (Or.inl htwo)
    by_cases hconn : G.IsTwoConnected
    · exact G.single_block horder (Or.inr hconn)
    obtain ⟨S⟩ := G.exists_vertex_split (by omega) hconn
    obtain ⟨_, _, hleft⟩ := S.right_only
    obtain ⟨_, _, hright⟩ := S.left_only
    obtain ⟨L⟩ := ih _ (VertexSubset.select_order_lt S.left hleft)
      (G.induced (VertexSubset.select S.left).vertex)
    obtain ⟨R⟩ := ih _ (VertexSubset.select_order_lt S.right hright)
      (G.induced (VertexSubset.select S.right).vertex)
    exact S.merge L R

#print axioms Graph.exists_fibreDecomposition

end RamseyC9
