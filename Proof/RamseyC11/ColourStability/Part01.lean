module
import all RamseyC9.KopylovNine
import all RamseyC11.LowerBound.Part01
import all RamseyC9.LongCycle13
import all RamseyC9.BlockDecomposition
import all RamseyC9.Stable13Star

section
namespace RamseyC11

open RamseyC9

private def withExtraEdge (G : Graph n) (a b : Fin n) (hne : a ≠ b) : Graph n where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symmetric := by
    rintro x y (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl (G.symmetric h)
    · exact Or.inr (Or.inr ⟨h₂, h₁⟩)
    · exact Or.inr (Or.inl ⟨h₂, h₁⟩)
  loopless x := by
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact G.loopless x h
    · exact hne (h₁.symm.trans h₂)
    · exact hne (h₂.symm.trans h₁)

private theorem path_of_new_edge {G : Graph n} {a b : Fin n} (hne : a ≠ b)
    (havoid : ¬ G.HasCycleAtLeast 11) (hcycle : (withExtraEdge G a b hne).HasCycleAtLeast 11) :
    ∃ d, 10 ≤ d ∧ Nonempty (G.SimplePath d a b) := by
  classical
  obtain ⟨length, hlo, vertices, hinj, hadj⟩ := hcycle
  have hbad : ∃ i, ¬ G.Adj (vertices i) (vertices (cycleStep i 1)) := by
    apply Classical.byContradiction
    intro h
    exact havoid ⟨length, hlo, vertices, hinj, fun i =>
      Classical.byContradiction (fun hn => h ⟨i, hn⟩)⟩
  obtain ⟨i, hi⟩ := hbad
  cases length with
  | zero => omega
  | succ d =>
    let start := cycleStep i 1
    let path := (withExtraEdge G a b hne).path_along_cycle vertices hinj hadj start
      (show d < d + 1 by omega)
    have last : cycleStep start d = i := by
      rw [show start = cycleStep i 1 from rfl, cycleStep_add, Nat.add_comm 1 d, cycleStep_period]
    have clone (x y : Fin n) (hx : vertices start = x) (hy : vertices i = y)
        (labels : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) : G.SimplePath d x y := by
      have first : path.vertex 0 = x := path.first.trans hx
      have finish : path.vertex (Fin.last d) = y :=
        path.last.trans ((congrArg vertices last).trans hy)
      refine ⟨path.vertex, path.injective, first, finish, ?_⟩
      intro j
      have edge := path.consecutive j
      change G.Adj _ _ ∨
        (path.vertex j.castSucc = a ∧ path.vertex j.succ = b) ∨
        (path.vertex j.castSucc = b ∧ path.vertex j.succ = a) at edge
      have forwards (hu : path.vertex j.castSucc = x) (hv : path.vertex j.succ = y) : False := by
        have hz := congrArg Fin.val (path.injective (hu.trans first.symm))
        have he := congrArg Fin.val (path.injective (hv.trans finish.symm))
        change j.val = 0 at hz
        change j.val + 1 = d at he
        omega
      have backwards (hu : path.vertex j.castSucc = y) : False := by
        have he := congrArg Fin.val (path.injective (hu.trans finish.symm))
        change j.val = d at he
        exact Nat.ne_of_lt j.isLt he
      rcases edge with e | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact e
      · rcases labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (forwards hu hv)
        · exact False.elim (backwards hu)
      · rcases labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact False.elim (backwards hu)
        · exact False.elim (forwards hu hv)
    rcases (hadj i).resolve_left hi with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨d, by omega, ⟨(clone b a hb ha (Or.inr ⟨rfl, rfl⟩)).reverse⟩⟩
    · exact ⟨d, by omega, ⟨clone a b ha hb (Or.inl ⟨rfl, rfl⟩)⟩⟩

/-- Every missing edge of a saturated graph closes a cycle of length at
least eleven. Equivalently, its endpoints already have a ten-edge path or longer. -/
def SaturatedAtEleven (G : Graph n) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ d, 10 ≤ d ∧ Nonempty (G.SimplePath d x y)

private theorem exists_saturated_superset (G : Graph n) (havoid : ¬ G.HasCycleAtLeast 11) :
    ∃ H : Graph n, (∀ x y, G.Adj x y → H.Adj x y) ∧ ¬ H.HasCycleAtLeast 11 ∧
      SaturatedAtEleven H := by
  let eligible (e : Nat) := ∃ H : Graph n, (∀ x y, G.Adj x y → H.Adj x y) ∧
    ¬ H.HasCycleAtLeast 11 ∧ H.edgeCount = e
  obtain ⟨e, ⟨H, sub, no, hcount⟩, maximal⟩ :=
    exists_maximal_nat_of_bound eligible (edgePairs n).length
      ⟨G.edgeCount, G, fun _ _ h => h, havoid, rfl⟩ (by
        rintro t ⟨H, _, _, rfl⟩
        classical
        exact List.countP_le_length)
  refine ⟨H, sub, no, fun x y hne hny => path_of_new_edge hne no ?_⟩
  apply Classical.byContradiction
  intro h
  let J := withExtraEdge H x y hne
  have he : eligible J.edgeCount := ⟨J, fun u v hadj => Or.inl (sub u v hadj), h, rfl⟩
  have grows := Graph.edgeCount_lt_of_proper_edge_subset
    (G := H) (H := J) (fun _ _ h => Or.inl h) hny (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have le := maximal _ he
  omega

private def NonadjacentEnds (G : Graph n) (X Y : List (Fin n)) (x y : Fin n) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ x ≠ y ∧ ¬ G.Adj x y

private theorem degree_at_path_end {G : Graph n} {X Y : List (Fin n)}
    {a b : Fin n} (P : G.SimplePath d a b) (hlen : 10 ≤ d)
    (havoid : ¬ G.HasCycleAtLeast 11) (hnodup : Y.Nodup) (ha : a ∈ X)
    (maximal : ∀ l u v, G.SimplePath l u v → NonadjacentEnds G X Y u v → l ≤ d) :
    G.degreeIn Y b ≤ G.degreeIn P.vertexList b := by
  classical
  unfold Graph.degreeIn
  simp only [List.countP_eq_length_filter]
  have hfiltered : (Y.filter fun z => decide (G.Adj b z)).Nodup := hnodup.filter _
  apply hfiltered.length_le_of_subset
  intro z hz
  obtain ⟨hzY, hedge⟩ := List.mem_filter.mp hz
  refine List.mem_filter.mpr ⟨Classical.byContradiction (fun hno => ?_), hedge⟩
  have hfresh (i : Fin (d + 1)) : P.vertex i ≠ z :=
    fun he => hno ((P.mem_vertexList z).mpr ⟨i, he⟩)
  let Q := P.snoc z hfresh (of_decide_eq_true hedge)
  by_cases hza : G.Adj z a
  · exact havoid ⟨d + 2, by omega, Q.vertex, Q.injective, G.cycle_embedding_of_closed_path Q hza⟩
  · have han : a ≠ z := fun h => hfresh 0 (P.first.trans h)
    have hm := maximal _ a z Q ⟨ha, hzY, han, fun h => hza (G.symmetric h)⟩
    omega

private theorem long_cycle_of_nonadjacent_end_degrees {G : Graph n}
    (hconn : G.IsTwoConnected) (hsat : SaturatedAtEleven G) (havoid : ¬ G.HasCycleAtLeast 11)
    {X Y : List (Fin n)} (hX : X.Nodup) (hY : Y.Nodup)
    (hne : ∃ x y, NonadjacentEnds G X Y x y)
    (hdense : ∀ x y, NonadjacentEnds G X Y x y → 11 ≤ G.degreeIn X x + G.degreeIn Y y) : False := by
  obtain ⟨x, y, hx⟩ := hne
  obtain ⟨l, hl, ⟨P⟩⟩ := hsat x y hx.2.2.1 hx.2.2.2
  let eligible (s : Nat) := ∃ u v, Nonempty (G.SimplePath s u v) ∧ NonadjacentEnds G X Y u v
  obtain ⟨d, ⟨a, b, ⟨Q⟩, hab⟩, maxlen⟩ := exists_maximal_nat_of_bound eligible n
    ⟨l, x, y, ⟨P⟩, hx⟩ (by
      rintro s ⟨u, v, ⟨R⟩, _⟩
      have hsub : R.vertexList ⊆ List.finRange n := fun _ _ => List.mem_finRange _
      have card := R.vertexList_nodup.length_le_of_subset hsub
      simp only [Graph.SimplePath.vertexList, List.length_map, List.length_finRange] at card
      omega)
  have hlen : 10 ≤ d := Nat.le_trans hl (maxlen _ ⟨x, y, ⟨P⟩, hx⟩)
  have db := degree_at_path_end Q hlen havoid hY hab.1
    (fun s u v R h => maxlen s ⟨u, v, ⟨R⟩, h⟩)
  have da := degree_at_path_end Q.reverse hlen havoid hX hab.2.1
    (fun s u v R h => maxlen s ⟨v, u, ⟨R.reverse⟩, h.2.1, h.1, h.2.2.1.symm,
      fun he => h.2.2.2 (G.symmetric he)⟩)
  have sub : Q.reverse.vertexList ⊆ Q.vertexList := by
    intro z hz
    obtain ⟨i, hi⟩ := (Q.reverse.mem_vertexList z).mp hz
    exact (Q.mem_vertexList z).mpr ⟨i.rev, hi⟩
  have da' := G.degreeIn_le_of_subset Q.reverse.vertexList_nodup sub a
  have add := hdense a b hab
  exact havoid (G.cycleAtLeast_of_path_endpoint_degrees hconn Q (by omega)
    (by omega) (by omega))

private theorem two_connected_of_supergraph {G H : Graph n}
    (sub : ∀ a b, G.Adj a b → H.Adj a b) (hc : G.IsTwoConnected) : H.IsTwoConnected := by
  refine ⟨hc.1, fun r x y hx hy => ?_⟩
  obtain ⟨d, P, hp⟩ := hc.2 r x y hx hy
  exact ⟨d, ⟨P.vertex, P.injective, P.first, P.last, fun i => sub _ _ (P.consecutive i)⟩, hp⟩

private theorem degree_at_least_two {G : Graph n} (hc : G.IsTwoConnected) (x : Fin n) :
    2 ≤ G.degreeIn (List.finRange n) x := by
  classical
  have hn := hc.1
  have pick (r : Fin n) (hr : x ≠ r) : ∃ z, z ≠ r ∧ G.Adj x z := by
    obtain ⟨ys, _, fresh⟩ := choose_indices (s := 1) [x, r] (by simp; omega)
    have hy : ys 0 ≠ x ∧ ys 0 ≠ r := by simpa using fresh 0
    obtain ⟨d, P, havoid⟩ := hc.2 r x (ys 0) hr hy.2
    cases d with
    | zero =>
      exact False.elim (hy.1 (P.last.symm.trans P.first))
    | succ d =>
      have e := P.consecutive (0 : Fin (d + 1))
      change G.Adj (P.vertex 0) (P.vertex (0 : Fin (d + 1)).succ) at e
      have first : P.vertex 0 = x := P.first
      rw [first] at e
      exact ⟨_, havoid _, e⟩
  obtain ⟨rs, _, fresh⟩ := choose_indices (s := 1) [x] (by simp; omega)
  have hr : rs 0 ≠ x := by simpa using fresh 0
  obtain ⟨a, _, ha⟩ := pick (rs 0) hr.symm
  obtain ⟨b, hb, he⟩ := pick a (fun h => G.loopless x (h ▸ ha))
  have count := G.degreeIn_le_of_subset
    (show [a, b].Nodup by simp [hb.symm]) (show [a, b] ⊆ List.finRange n from
      fun _ _ => List.mem_finRange _) x
  simpa [Graph.degreeIn, ha, he] using count

private theorem degree_in_clique {G : Graph n} {xs : List (Fin n)} {x : Fin n}
    (hx : x ∈ xs) (hn : xs.Nodup) (edges : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    G.degreeIn xs x = xs.length - 1 := by
  classical
  have h := (List.perm_cons_erase hx).countP_eq (fun y => decide (G.Adj x y))
  simp only [List.countP_cons, decide_eq_true_eq, G.loopless x, ite_false] at h
  change G.degreeIn xs x = G.degreeIn (xs.erase x) x at h
  have hall : G.degreeIn (xs.erase x) x = (xs.erase x).length :=
    List.countP_eq_length.mpr fun y hy =>
      decide_eq_true (edges x hx y (hn.mem_erase_iff.mp hy).2 (hn.mem_erase_iff.mp hy).1.symm)
  rw [h, hall, List.length_erase_of_mem hx]

private theorem edge_count_in_le_complete {G : Graph n} (xs : List (Fin n)) (hx : xs.length ≤ 10) :
    G.edgeCountIn xs ≤ deletionBudget 9 xs.length := by
  classical
  induction xs with
  | nil => simp [Graph.edgeCountIn, deletionBudget]
  | cons x rest ih =>
    have hlen : rest.length ≤ 9 := by simpa using hx
    have hd : G.degreeIn rest x ≤ rest.length := List.countP_le_length
    have hrest := ih (by omega)
    simp only [Graph.edgeCountIn, List.length_cons, deletionBudget, Nat.min_eq_right hlen]
    omega

/-- A nonempty core after peeling at degree five leaves a clique of
order seven, eight or nine, with a reduced deletion budget. -/
private theorem nonempty_five_core_bound {G : Graph n} (hn : 11 ≤ n) (hc : G.IsTwoConnected)
    (hsat : SaturatedAtEleven G) (havoid : ¬ G.HasCycleAtLeast 11)
    (core : G.DegreeCore 5 (List.finRange n)) (hne : core.vertices ≠ []) :
    G.edgeCount ≤ max (4 * n - 7) (2 * n + 18) := by
  classical
  let X := core.vertices
  let r := X.length
  have hclique : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    apply Classical.byContradiction
    intro hno
    apply long_cycle_of_nonadjacent_end_degrees hc hsat havoid core.nodup core.nodup
      ⟨u, v, hu, hv, huv, hno⟩
    intro x y h
    have hx := core.min_degree x h.1
    have hy := core.min_degree y h.2.1
    omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil X hne
  have hr₇ : 7 ≤ r := by
    have hd : 5 < G.degreeIn X x := core.min_degree x hx
    have hl : G.degreeIn X x ≤ r - 1 := G.degreeIn_le_pred_length hx
    omega
  have hr₁₀ : r ≤ 10 := by
    apply Nat.le_of_not_lt
    intro h
    let cast : Fin 11 → Fin X.length := Fin.castLE h
    let f := inList X ∘ cast
    have hf : Function.Injective f := (inList_injective X core.nodup).comp
      (fun _ _ he => Fin.ext (congrArg (fun i : Fin X.length => i.val) he))
    have ne : ∀ i : Fin 11, i ≠ cycleStep i 1 := by decide
    exact havoid ⟨11, by decide, f, hf, fun i =>
      hclique _ (inList_mem X (cast i)) _ (inList_mem X (cast (cycleStep i 1)))
        (fun h => ne i (hf h))⟩
  obtain ⟨smaller⟩ := G.exists_degreeCore (11 - r) (List.finRange n) (List.nodup_finRange n)
  have hX : X ⊆ smaller.vertices :=
    smaller.keeps X core.nodup core.subset (fun v hv => by
      have hd : 5 < G.degreeIn X v := core.min_degree v hv
      omega)
  have hY : smaller.vertices ⊆ X := by
    intro v hv
    apply Classical.byContradiction
    intro hnot
    have hbad : ∃ a b, NonadjacentEnds G X smaller.vertices a b := by
      apply Classical.byContradiction
      intro hnone
      have hmin : ∀ w ∈ smaller.vertices, 5 < G.degreeIn smaller.vertices w := by
        intro w hw
        have hle : G.degreeIn X w ≤ G.degreeIn smaller.vertices w :=
          G.degreeIn_le_of_subset core.nodup hX w
        by_cases hwX : w ∈ X
        · exact Nat.lt_of_lt_of_le (core.min_degree w hwX) hle
        · have all : ∀ y ∈ X, G.Adj w y := by
            intro y hy
            apply Classical.byContradiction
            intro no
            exact hnone ⟨y, w, hy, hw, fun he => hwX (he ▸ hy), fun he => no (G.symmetric he)⟩
          have deg : G.degreeIn X w = r := List.countP_eq_length.mpr
            (fun y hy => decide_eq_true (all y hy))
          omega
      exact hnot (core.keeps _ smaller.nodup smaller.subset hmin hv)
    apply long_cycle_of_nonadjacent_end_degrees hc hsat havoid core.nodup smaller.nodup hbad
    intro a b h
    have ha : G.degreeIn X a = r - 1 := degree_in_clique h.1 core.nodup hclique
    have hb := smaller.min_degree b h.2.1
    change 11 ≤ G.degreeIn X a + G.degreeIn smaller.vertices b
    omega
  have hr₉ : r ≤ 9 := by
    apply Nat.le_of_not_lt
    intro hten
    have cutoff : 11 - r = 1 := by omega
    have all : List.finRange n ⊆ X := by
      intro v hv
      apply hY
      apply smaller.keeps _ (List.nodup_finRange _) (fun _ h => h) _ hv
      intro w _
      rw [cutoff]
      exact degree_at_least_two hc w
    have hs := (List.nodup_finRange n).length_le_of_subset all
    change (List.finRange n).length ≤ r at hs
    rw [List.length_finRange] at hs
    omega
  have perm := (List.perm_ext_iff_of_nodup core.nodup smaller.nodup).mpr
    (fun u => ⟨fun h => hX h, fun h => hY h⟩)
  have budget := smaller.budget
  rw [G.edgeCountIn_finRange, List.length_finRange, G.edgeCountIn_perm perm.symm,
    perm.length_eq.symm] at budget
  change G.edgeCount ≤ G.edgeCountIn X + (11 - r) * (n - r) at budget
  have inside : G.edgeCountIn X ≤ deletionBudget 9 r := edge_count_in_le_complete X hr₁₀
  have cases : r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases cases with h | h | h
  · rw [h] at inside budget
    change G.edgeCountIn X ≤ 21 at inside
    change G.edgeCount ≤ G.edgeCountIn X + 4 * (n - 7) at budget
    exact Nat.le_trans (show G.edgeCount ≤ 4 * n - 7 by omega) (Nat.le_max_left _ _)
  · rw [h] at inside budget
    change G.edgeCountIn X ≤ 28 at inside
    change G.edgeCount ≤ G.edgeCountIn X + 3 * (n - 8) at budget
    exact Nat.le_trans (show G.edgeCount ≤ 4 * n - 7 by omega) (Nat.le_max_left _ _)
  · rw [h] at inside budget
    change G.edgeCountIn X ≤ 36 at inside
    change G.edgeCount ≤ G.edgeCountIn X + 2 * (n - 9) at budget
    exact Nat.le_trans (show G.edgeCount ≤ 2 * n + 18 by omega) (Nat.le_max_right _ _)

private theorem deletionBudget_five {m : Nat} (hm : 5 ≤ m) :
    deletionBudget 5 m = 5 * m - 15 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 5 ≤ m
    · rw [deletionBudget, Nat.min_eq_left h, ih h]
      omega
    · have he : m = 4 := by omega
      subst m
      decide

/-- Kopylov's bound at circumference ten, using the general endpoint-degree
lemma and two rounds of degree peeling. -/
theorem kopylov_eleven {G : Graph n} (hn : 11 ≤ n) (hc : G.IsTwoConnected)
    (havoid : ¬ G.HasCycleAtLeast 11) : G.edgeCount ≤ 5 * n - 15 := by
  obtain ⟨H, sub, no, sat⟩ := exists_saturated_superset G havoid
  have hconn := two_connected_of_supergraph sub hc
  obtain ⟨core⟩ := H.exists_degreeCore 5 (List.finRange n) (List.nodup_finRange n)
  apply Nat.le_trans (Graph.edgeCount_le_of_edge_subset sub)
  by_cases he : core.vertices = []
  · have budget := core.refined_budget
    simpa [he, Graph.edgeCountIn, List.length_finRange, deletionBudget,
      H.edgeCountIn_finRange, deletionBudget_five (by omega : 5 ≤ n)] using budget
  · have cap := nonempty_five_core_bound hn hconn sat no core he
    exact Nat.le_trans cap (Nat.max_le.mpr ⟨by omega, by omega⟩)

/-- At order 17 the dense branch embeds in a saturated supergraph with
an empty five-core, reducing stability to the case of degree-five peeling. -/
theorem dense_order17_saturated_empty_five_core (G : Graph 17)
    (hc : G.IsTwoConnected) (havoid : ¬ G.HasCycleAtLeast 11) (hdense : 68 ≤ G.edgeCount) :
    ∃ H : Graph 17, (∀ x y, G.Adj x y → H.Adj x y) ∧ H.IsTwoConnected ∧
      ¬ H.HasCycleAtLeast 11 ∧ 68 ≤ H.edgeCount ∧ H.edgeCount ≤ 70 ∧ SaturatedAtEleven H ∧
      ∃ core : H.DegreeCore 5 (List.finRange 17), core.vertices = [] := by
  obtain ⟨H, sub, no, sat⟩ := exists_saturated_superset G havoid
  have hconn := two_connected_of_supergraph sub hc
  have hlarge := Nat.le_trans hdense (Graph.edgeCount_le_of_edge_subset sub)
  have hcap := kopylov_eleven (by decide) hconn no
  obtain ⟨core⟩ := H.exists_degreeCore 5 (List.finRange 17) (List.nodup_finRange 17)
  refine ⟨H, sub, hconn, no, hlarge, hcap, sat, core, ?_⟩
  apply Classical.byContradiction
  intro he
  have limit := nonempty_five_core_bound (by decide) hconn sat no core he
  change H.edgeCount ≤ 61 at limit
  omega

private theorem outside_degree_cap {G : Graph n} (D : G.BlockDecomposition)
    (b : VertexSubset n) (hb : b ∈ D.blocks) (x : Fin n) (hx : ∀ i, b.vertex i ≠ x) :
    G.degreeIn (List.finRange n) x + b.order ≤ n := by
  classical
  let inside := (List.finRange b.order).map b.vertex
  let missed := inside.filter fun y => !decide (G.Adj x y)
  let neighbours := (List.finRange n).filter fun y => decide (G.Adj x y)
  have hnInside : inside.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp fun h he => h (b.injective he))
  have degree := G.neighbourCountOn_le_one b.vertex x (D.outside_attachment b hb x hx)
  have hmissed : b.order ≤ missed.length + 1 := by
    have partition := List.length_eq_countP_add_countP
      (fun i => decide (G.Adj x (b.vertex i))) (l := List.finRange b.order)
    have hm : List.countP (fun i => decide ¬decide (G.Adj x (b.vertex i)) = true)
        (List.finRange b.order) = missed.length := by
      simp [missed, inside, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def]
    rw [List.length_finRange, hm] at partition
    change b.order = G.neighbourCountOn b.vertex x + missed.length at partition
    omega
  have hnodup : (neighbours ++ x :: missed).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _,
      List.nodup_cons.mpr ⟨?_, hnInside.filter _⟩, ?_⟩
    · intro hxmem
      obtain ⟨i, _, he⟩ := List.mem_map.mp (List.mem_filter.mp hxmem).1
      exact hx i he
    · intro u hu v hv he
      subst v
      have adj := of_decide_eq_true (List.mem_filter.mp hu).2
      rcases List.mem_cons.mp hv with h | h
      · exact G.loopless x (h ▸ adj)
      · simpa [adj] using (List.mem_filter.mp h).2
  have hcount := hnodup.length_le_of_subset (show neighbours ++ x :: missed ⊆ List.finRange n
    from fun y _ => List.mem_finRange y)
  have he : neighbours.length = G.degreeIn (List.finRange n) x := by
    simp only [neighbours, Graph.degreeIn, List.countP_eq_length_filter]
  simp only [List.length_append, List.length_cons, List.length_finRange, he] at hcount
  omega

private theorem two_connected_of_spanning_block {G : Graph n} (b : VertexSubset n)
    (hfull : b.order = n) (hc : (G.induced b.vertex).IsTwoConnected) : G.IsTwoConnected := by
  classical
  have preimage (v : Fin n) : ∃ i, b.vertex i = v := by
    apply Classical.byContradiction
    intro h
    let img := (List.finRange b.order).map b.vertex
    have hn : img.Nodup := List.pairwise_map.mpr
      ((List.nodup_finRange _).imp fun h he => h (b.injective he))
    have fresh : v ∉ img := fun hv => by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hv
      exact h ⟨i, hi⟩
    have size := (List.nodup_cons.mpr ⟨fresh, hn⟩).length_le_of_subset
      (show v :: img ⊆ List.finRange n from fun x _ => List.mem_finRange x)
    simp [img, hfull] at size
    omega
  refine ⟨hfull ▸ hc.1, fun r x y hx hy => ?_⟩
  obtain ⟨u, rfl⟩ := preimage r
  obtain ⟨v, rfl⟩ := preimage x
  obtain ⟨w, rfl⟩ := preimage y
  obtain ⟨d, P, avoid⟩ := hc.2 u v w (fun h => hx (congrArg b.vertex h))
    (fun h => hy (congrArg b.vertex h))
  exact ⟨d, P.liftInduced b.vertex b.injective, fun i h => avoid i (b.injective h)⟩

private theorem subset_edge_budget {G : Graph n} (core : G.DegreeCore 5 (List.finRange n))
    (empty : core.vertices = []) {xs : List (Fin n)} (hx : xs.Nodup) :
    G.edgeCountIn xs ≤ deletionBudget 5 xs.length := by
  obtain ⟨order, perm, peel⟩ := core.exists_peeling_order empty xs hx (fun x _ => List.mem_finRange x)
  rw [G.edgeCountIn_perm perm, perm.length_eq]
  exact peel.edge_bound (perm.nodup_iff.mp hx)

private theorem two_connected_of_dense_peelable_graph {G : Graph n} (hn : n ≤ 17)
    (hdeg : ∀ x, 5 ≤ G.degreeIn (List.finRange n) x) (hdense : 4 * n ≤ G.edgeCount)
    (core : G.DegreeCore 5 (List.finRange n)) (empty : core.vertices = []) (hlo : 15 ≤ n) :
    G.IsTwoConnected := by
  apply Classical.byContradiction
  intro no
  obtain ⟨D⟩ := G.exists_blockDecomposition
  have cap (b : VertexSubset n) (hb : b ∈ D.blocks) : b.order ≤ 12 := by
    have hsize := b.order_le
    by_cases full : b.order = n
    · have hconn := (D.connected b hb).resolve_left (by omega)
      exact False.elim (no (two_connected_of_spanning_block b full hconn))
    · obtain ⟨outside, fresh⟩ := b.exists_outside (by omega)
      have h := outside_degree_cap D b hb outside fresh
      have hd := hdeg outside
      omega
  have edge_cap (b : VertexSubset n) (hb : b ∈ D.blocks) :
      11 * (G.induced b.vertex).edgeCount ≤ 45 * (b.order - 1) := by
    let xs := (List.finRange b.order).map b.vertex
    have hx : xs.Nodup := List.pairwise_map.mpr
      ((List.nodup_finRange _).imp fun h he => h (b.injective he))
    have budget := subset_edge_budget core empty hx
    rw [show G.edgeCountIn xs = (G.induced b.vertex).edgeCount by
      rw [← G.edgeCountIn_induced, Graph.edgeCountIn_finRange]] at budget
    simp only [xs, List.length_map, List.length_finRange] at budget
    have verify : ∀ i : Fin 13, 11 * deletionBudget 5 i.val ≤ 45 * (i.val - 1) := by decide
    exact Nat.le_trans (Nat.mul_le_mul_left _ budget) (verify ⟨b.order, by have := cap b hb; omega⟩)
  have total (blocks : List (VertexSubset n)) (hsub : blocks ⊆ D.blocks) :
      11 * (blocks.map fun b => (G.induced b.vertex).edgeCount).sum ≤
        45 * (blocks.map fun b => b.order - 1).sum := by
    induction blocks with
    | nil => simp
    | cons b rest ih =>
      have first := edge_cap b (hsub (by simp))
      have tail := ih (fun _ h => hsub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega
  have hsum := total D.blocks (fun _ h => h)
  rw [← D.edge_sum] at hsum
  have hbudget := D.vertex_budget
  omega

/-- A dense order-17 graph whose degree-five peeling exhausts the graph
contains an induced core of order 15–17, of minimum degree at least five
and average degree at least eight. This core is 2-connected. -/
theorem dense_four_core17 (G : Graph 17) (hdense : 68 ≤ G.edgeCount)
    (core : G.DegreeCore 5 (List.finRange 17)) (empty : core.vertices = []) :
    ∃ b : VertexSubset 17, 15 ≤ b.order ∧
      let H := G.induced b.vertex
      4 * b.order ≤ H.edgeCount ∧ H.IsTwoConnected ∧
        ∀ x, 5 ≤ H.degreeIn (List.finRange b.order) x := by
  obtain ⟨four⟩ := G.exists_degreeCore 4 (List.finRange 17) (List.nodup_finRange 17)
  let b : VertexSubset 17 := ⟨four.vertices.length, inList four.vertices,
    inList_injective _ four.nodup⟩
  let H := G.induced b.vertex
  have mapped : (List.finRange b.order).map b.vertex = four.vertices := by
    apply List.ext_getElem
    · simp [b]
    · intro i hi hj
      simp [b, inList]
  have hi := b.order_le
  have density := four.budget
  rw [List.length_finRange, G.edgeCountIn_finRange] at density
  change G.edgeCount ≤ G.edgeCountIn four.vertices + 4 * (17 - b.order) at density
  have low : 4 * b.order ≤ G.edgeCountIn four.vertices := by omega
  have limit := subset_edge_budget core empty four.nodup
  change G.edgeCountIn four.vertices ≤ deletionBudget 5 b.order at limit
  have hlo : 15 ≤ b.order := by
    by_cases enough : 5 ≤ b.order
    · rw [deletionBudget_five enough] at limit
      omega
    · have neverEmpty : b.order ≠ 0 := by
        intro h
        have noVertices : four.vertices = [] := List.length_eq_zero_iff.mp h
        have cap := four.edgeCount_le_of_empty noVertices (by decide : 4 ≤ 17)
        omega
      have check : ∀ i : Fin 5, i.val ≠ 0 → deletionBudget 5 i.val < 4 * i.val := by decide
      have strict := check ⟨b.order, by omega⟩ neverEmpty
      change deletionBudget 5 b.order < 4 * b.order at strict
      omega
  have hdegree (x : Fin b.order) : 5 ≤ H.degreeIn (List.finRange b.order) x := by
    rw [Graph.degreeIn_induced, mapped]
    exact four.min_degree _ (inList_mem _ x)
  have hd : 4 * b.order ≤ H.edgeCount := by
    rw [← H.edgeCountIn_finRange, Graph.edgeCountIn_induced, mapped]
    exact low
  obtain ⟨coreH⟩ := H.exists_degreeCore 5 (List.finRange b.order) (List.nodup_finRange b.order)
  have emptyH := core.induced_empty empty b.vertex b.injective coreH
  exact ⟨b, hlo, hd, two_connected_of_dense_peelable_graph hi hdegree hd coreH emptyH hlo, hdegree⟩

/-- A 2-connected graph of minimum degree five with at least eleven
vertices and no longer cycle contains a 10-cycle. -/
theorem ten_cycle_of_minimum_degree_five {G : Graph n} (hn : 11 ≤ n)
    (hc : G.IsTwoConnected) (degrees : ∀ x, 5 ≤ G.degreeIn (List.finRange n) x)
    (avoid : ¬ G.HasCycleAtLeast 11) :
    ∃ cycle : Fin 10 → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)) := by
  classical
  let eligible (l : Nat) := ∃ x y, Nonempty (G.SimplePath l x y)
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨d, ⟨x, y, ⟨P⟩⟩, longest⟩ := exists_maximal_nat_of_bound eligible n
    ⟨0, z, z, ⟨Graph.SimplePath.single G z⟩⟩ (by
      rintro l ⟨a, b, ⟨Q⟩⟩
      have order := (⟨l + 1, Q.vertex, Q.injective⟩ : VertexSubset n).order_le
      change l + 1 ≤ n at order
      omega)
  have degree_at_end {a b : Fin n} (Q : G.SimplePath d a b) : 5 ≤ G.degreeIn Q.vertexList b := by
    unfold Graph.degreeIn at degrees ⊢
    simp only [List.countP_eq_length_filter] at degrees ⊢
    have nodup : ((List.finRange n).filter fun v => decide (G.Adj b v)).Nodup :=
      (List.nodup_finRange _).filter _
    apply Nat.le_trans (degrees b) (nodup.length_le_of_subset ?_)
    intro v hv
    obtain ⟨_, ha⟩ := List.mem_filter.mp hv
    apply List.mem_filter.mpr
    refine ⟨Classical.byContradiction (fun no => ?_), ha⟩
    let extended := Q.snoc v (fun i he => no ((Q.mem_vertexList v).mpr ⟨i, he⟩))
      (of_decide_eq_true ha)
    have h := longest (d + 1) ⟨a, v, ⟨extended⟩⟩
    omega
  have dy := degree_at_end P
  have dx' := degree_at_end P.reverse
  have cover : P.reverse.vertexList ⊆ P.vertexList := by
    intro v hv
    obtain ⟨i, hi⟩ := (P.reverse.mem_vertexList v).mp hv
    exact (P.mem_vertexList v).mpr ⟨i.rev, hi⟩
  have dx := Nat.le_trans dx' (G.degreeIn_le_of_subset P.reverse.vertexList_nodup cover x)
  have len := G.degreeIn_le_pred_length ((P.mem_vertexList y).mpr ⟨Fin.last d, P.last⟩)
  have order : P.vertexList.length = d + 1 := by simp [Graph.SimplePath.vertexList]
  rw [order] at len
  have large : G.HasCycleAtLeast 10 := by
    by_cases enough : 9 ≤ d
    · exact G.cycleAtLeast_of_path_endpoint_degrees hc P (by omega) (by omega) (by omega)
    obtain ⟨c, hinj, edges, _⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P (by omega)
    let ring : VertexSubset n := ⟨d + 1, c, hinj⟩
    obtain ⟨outside, fresh⟩ := ring.exists_outside (by change d + 1 < n; omega)
    let one : Fin (d + 1) := ⟨1, by omega⟩
    let onCycle (v : Fin n) := ∃ i, c i = v
    have neq : c 0 ≠ c one := fun e => by
      have h := congrArg Fin.val (hinj e)
      change 0 = 1 at h
      omega
    obtain ⟨l, _, Q, ⟨j, rfl⟩, _, htail⟩ := G.path_to_set_avoiding hc onCycle
      (fun h : outside = c one => fresh one h.symm) neq ⟨0, rfl⟩
    have pos : 0 < l := by
      apply Nat.pos_of_ne_zero
      intro h
      have eq : (0 : Fin (l + 1)) = Fin.last l := Fin.ext (by simp [h])
      exact fresh j (Q.last.symm.trans ((congrArg Q.vertex eq).symm.trans Q.first))
    let prev : Fin l := ⟨l - 1, by omega⟩
    let v := Q.vertex prev.castSucc
    have hv : ¬ onCycle v := htail prev.castSucc (by change l - 1 < l; omega)
    have hj : prev.succ = Fin.last l := Fin.ext (by change l - 1 + 1 = l; omega)
    have hvj : G.Adj v (c j) := by simpa only [v, hj, Q.last] using Q.consecutive prev
    let traverse := G.path_along_cycle c hinj edges j (show d < d + 1 by omega)
    let longer := traverse.reverse.snoc v (fun i h => hv ⟨cycleStep j i.rev.val, h⟩)
      (G.symmetric hvj)
    exact False.elim (Nat.not_lt_of_ge (longest (d + 1) ⟨_, _, ⟨longer⟩⟩) (Nat.lt_succ_self d))
  obtain ⟨l, lo, c, hi, he⟩ := large
  have eq : l = 10 := by
    apply Classical.byContradiction
    intro h
    exact avoid ⟨l, by omega, c, hi, he⟩
  subst l
  exact ⟨c, hi, he⟩

#print axioms kopylov_eleven
#print axioms dense_order17_saturated_empty_five_core
#print axioms dense_four_core17
#print axioms ten_cycle_of_minimum_degree_five

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9 (Graph colourGraph edgePairs edgePairs_lt_of_mem)

private def colourEdgeCount (colour : EdgeColouring n) (c : Fin 3) : Nat :=
  ((edgePairs n).map fun edge => colour edge.1 edge.2).count c

private theorem colourGraph_edgeCount (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (c : Fin 3) :
    (colourGraph colour hsym c).edgeCount = colourEdgeCount colour c := by
  classical
  unfold Graph.edgeCount colourEdgeCount
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro edge he
  simp [colourGraph, Fin.ne_of_lt (edgePairs_lt_of_mem he)]

private theorem colour_counts (colours : List (Fin 3)) :
    colours.count 0 + colours.count 1 + colours.count 2 = colours.length := by
  induction colours with
  | nil => rfl
  | cons c rest ih =>
    have cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    rcases cases c with h | h | h <;> subst c <;> simp <;> omega

set_option maxRecDepth 8192 in
private theorem edgePairs41_length : (edgePairs 41).length = 820 := by decide

/-- At least one colour class of a symmetric colouring of `K₄₁` has 274 edges. -/
theorem exists_dense_colourGraph (colour : EdgeColouring 41)
    (hsym : ∀ u v, colour u v = colour v u) :
    ∃ c, 274 ≤ (colourGraph colour hsym c).edgeCount := by
  have total := colour_counts ((edgePairs 41).map fun edge => colour edge.1 edge.2)
  rw [List.length_map, edgePairs41_length] at total
  change colourEdgeCount colour 0 + colourEdgeCount colour 1 +
    colourEdgeCount colour 2 = 820 at total
  simp only [colourGraph_edgeCount]
  by_cases h₀ : 274 ≤ colourEdgeCount colour 0
  · exact ⟨0, h₀⟩
  · by_cases h₁ : 274 ≤ colourEdgeCount colour 1
    · exact ⟨1, h₁⟩
    · exact ⟨2, by omega⟩

/-- A counterexample on 41 vertices supplies a dense simple graph with no `C₁₁`. -/
theorem exists_dense_c11_free_colourGraph (colour : EdgeColouring 41)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour) :
    ∃ c, 274 ≤ (colourGraph colour hsym c).edgeCount ∧
      ¬ ContainsC11 (colourGraph colour hsym c) := by
  obtain ⟨c, hdense⟩ := exists_dense_colourGraph colour hsym
  exact ⟨c, hdense, fun hcycle => havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨c, hcycle⟩)⟩

#print axioms exists_dense_c11_free_colourGraph

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- A stable in one colour inherits a colouring in the other two colours.
The labels and the correspondence of colours are retained for lifting
clique and cut witnesses. -/
structure StableTwoColouring (colour : EdgeColouring n) (red : Fin 3) (order : Nat) where
  vertices : Fin order → Fin n
  injective : Function.Injective vertices
  paint : TwoColouring order
  colours : Bool → Fin 3
  colours_injective : Function.Injective colours
  not_red : ∀ c, colours c ≠ red
  edge : ∀ i j, i ≠ j → colour (vertices i) (vertices j) = colours (paint i j)
  symmetric : ∀ i j, paint i j = paint j i
  no_cycle : ¬ paint.MonochromaticCycle 11

theorem stable_two_colouring_on (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour)
    (red : Fin 3) (stable : Fin order → Fin n) (hinj : Function.Injective stable)
    (hstable : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    ∃ T : StableTwoColouring colour red order, T.vertices = stable := by
  have other : ∀ r : Fin 3, ∃ b g : Fin 3, b ≠ r ∧ g ≠ r ∧ b ≠ g := by decide
  obtain ⟨blue, green, hb, hg, hbg⟩ := other red
  let paint (i j : Fin order) := decide (colour (stable i) (stable j) = blue)
  let colours (c : Bool) := if c then blue else green
  have hcol : Function.Injective colours := by
    intro c d h
    cases c <;> cases d <;> simp_all [colours]
  have hnotRed (c : Bool) : colours c ≠ red := by cases c <;> simp [colours, hb, hg]
  have mapEdge (i j : Fin order) (hne : i ≠ j) :
      colour (stable i) (stable j) = colours (paint i j) := by
    by_cases hblue : colour (stable i) (stable j) = blue
    · simp [colours, paint, hblue]
    · have third : ∀ r b g c : Fin 3,
          b ≠ r → g ≠ r → b ≠ g → c ≠ r → c ≠ b → c = g := by decide
      have hr : colour (stable i) (stable j) ≠ red :=
        fun h => hstable i j ⟨fun h' => hne (hinj h'), h⟩
      simpa [colours, paint, hblue] using third red blue green _ hb hg hbg hr hblue
  refine ⟨⟨stable, hinj, paint, colours, hcol, hnotRed, mapEdge, ?_, ?_⟩, rfl⟩
  · intro i j
    simp [paint, hsym]
  · rintro ⟨cycle, hcycle, c, hpaint⟩
    apply havoid
    refine ⟨stable ∘ cycle, fun _ _ h => hcycle (hinj h), colours c, fun i => ?_⟩
    exact (mapEdge _ _ (fun h => ne_next i (hcycle h))).trans (congrArg colours (hpaint i))

/-- The finite two-colour Ramsey statement used to forbid a red stable of
size 21. It is an explicit input until its Lean proof is available. -/
def TwoColourRamsey21 : Prop :=
  ∀ paint : TwoColouring 21, (∀ i j, paint i j = paint j i) → paint.MonochromaticCycle 11

theorem no_independent_twenty_one_of_two_colour_ramsey (ramsey : TwoColourRamsey21)
    (colour : EdgeColouring n) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3) :
    ¬ (colourGraph colour hsym red).HasIndependentSet 21 := by
  rintro ⟨stable, hinj, hs⟩
  obtain ⟨T, _⟩ := stable_two_colouring_on colour hsym havoid red stable hinj hs
  exact T.no_cycle (ramsey T.paint T.symmetric)

/-- Closing a simple path of ten edges by an edge yields a genuine 11-cycle. -/
theorem containsC11_of_ten_path {G : Graph n} {a b : Fin n}
    (path : G.SimplePath 10 a b) (hclose : G.Adj b a) : ContainsC11 G := by
  apply G.cycle_of_two_paths path (Graph.SimplePath.one hclose) (by decide) (by decide)
  intro i j hi hj heq
  change j.val < 1 at hj
  have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj))
  subst j
  have he : path.vertex i = path.vertex (Fin.last 10) :=
    heq.trans ((Graph.SimplePath.one hclose).first.trans path.last.symm)
  have hval := congrArg Fin.val (path.injective he)
  change i.val = 10 at hval
  omega

theorem containsC11_of_nine_path {G : Graph n} {a b v : Fin n}
    (path : G.SimplePath 9 a b) (hfresh : ∀ i, path.vertex i ≠ v)
    (hb : G.Adj b v) (ha : G.Adj v a) : ContainsC11 G :=
  containsC11_of_ten_path (path.snoc v hfresh hb) ha

/-- In a complete cut, or a cut missing a star centred on the right
whose centre retains two neighbours, each opposite-side pair is joined
by a nine-edge path inside the cut. -/
theorem nine_path_of_cut {G : Graph n}
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 5 ≤ a) (hb : 6 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (centre : Fin b) (hcross : ∀ i j, j ≠ centre → G.Adj (A i) (B j))
    (hcentre : ∃ i k, i ≠ k ∧ G.Adj (A i) (B centre) ∧ G.Adj (A k) (B centre))
    (i : Fin a) (j : Fin b) :
    ∃ path : G.SimplePath 9 (A i) (B j),
      ∀ k, (∃ l, path.vertex k = A l) ∨ (∃ r, path.vertex k = B r) := by
  obtain ⟨finish, hne, hedge⟩ : ∃ k, i ≠ k ∧ G.Adj (A k) (B j) := by
    by_cases hj : j = centre
    · subst j
      obtain ⟨k, l, hkl, hk, hl⟩ := hcentre
      by_cases hi : i = k
      · exact ⟨l, hi ▸ hkl, hl⟩
      · exact ⟨k, hi, hk⟩
    · obtain ⟨k, _, hf⟩ := choose_indices (s := 1) [i] (by simp; omega)
      exact ⟨k 0, Ne.symm (by simpa using hf 0), hcross (k 0) j hj⟩
  let complete : Graph a :=
    { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
  obtain ⟨left, _⟩ := complete.clique_paths (length := 4) id (fun _ _ h => h)
    (fun _ _ h => h) i finish hne (by decide) (by omega)
  obtain ⟨right, hright, hf⟩ := choose_indices (s := 4) [j, centre] (by simp; omega)
  have hfresh (k) : right k ≠ j ∧ right k ≠ centre := by simpa using hf k
  let path := G.alternatingPath (A ∘ left.vertex) (B ∘ right)
    (fun _ _ h => left.injective (hA h)) (fun _ _ h => hright (hB h))
    (fun k l => hdisj (left.vertex k) (right l))
    (fun k => hcross _ _ (hfresh k).2)
    (fun k => G.symmetric (hcross _ _ (hfresh k).2))
  have hmem (k : Fin 9) : (∃ l, path.vertex k = A l) ∨ (∃ r, path.vertex k = B r ∧ r ≠ j) := by
    by_cases hk : k.val % 2 = 0
    · exact Or.inl ⟨left.vertex ⟨k.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hk]⟩
    · let r : Fin 4 := ⟨k.val / 2, by omega⟩
      exact Or.inr ⟨right r, by simp [path, Graph.alternatingPath, hk, r], (hfresh r).1⟩
  have hnew (k : Fin 9) : path.vertex k ≠ B j := by
    rcases hmem k with ⟨l, hl⟩ | ⟨r, hr, hneq⟩
    · rw [hl]; exact hdisj l j
    · rw [hr]; exact fun eq => hneq (hB eq)
  have hstart : left.vertex 0 = i := left.first
  have hfinal : G.Adj ((A ∘ left.vertex) (Fin.last 4)) (B j) := by
    simpa only [Function.comp_apply, left.last, id_eq] using hedge
  let full := path.snoc (B j) hnew hfinal
  have hpaths : ∀ k, (∃ l, full.vertex k = A l) ∨ (∃ r, full.vertex k = B r) := by
    intro k
    induction k using Fin.lastCases with
    | last => exact Or.inr ⟨j, full.last⟩
    | cast k =>
      simpa only [full, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using
        (hmem k).imp id (fun ⟨r, hr, _⟩ => ⟨r, hr⟩)
  rw [← congrArg A hstart]
  exact ⟨full, hpaths⟩

theorem not_both_sides_of_cut {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 5 ≤ a) (hb : 6 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (centre : Fin b) (hcross : ∀ i j, j ≠ centre → G.Adj (A i) (B j))
    (hcentre : ∃ i k, i ≠ k ∧ G.Adj (A i) (B centre) ∧ G.Adj (A k) (B centre))
    (v : Fin n) (hfA : ∀ i, A i ≠ v) (hfB : ∀ j, B j ≠ v)
    (i : Fin a) (j : Fin b) : ¬ (G.Adj v (A i) ∧ G.Adj v (B j)) := by
  rintro ⟨hi, hj⟩
  obtain ⟨path, hmem⟩ := nine_path_of_cut A B ha hb hA hB hdisj centre hcross hcentre i j
  apply havoid (containsC11_of_nine_path path (fun k => ?_) (G.symmetric hj) hi)
  rcases hmem k with ⟨l, hl⟩ | ⟨r, hr⟩
  · rw [hl]; exact hfA l
  · rw [hr]; exact hfB r

/-- Two attachments of the same vertex to a ten-clique must coincide. -/
theorem clique10_attachment_unique {G : Graph n} (havoid : ¬ ContainsC11 G)
    (side : Fin 10 → Fin n) (hside : Function.Injective side)
    (hedge : ∀ i j, i ≠ j → G.Adj (side i) (side j))
    (v : Fin n) (hfresh : ∀ i, v ≠ side i)
    (i j : Fin 10) (hi : G.Adj v (side i)) (hj : G.Adj v (side j)) : i = j := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨path, hmem⟩ := G.clique_paths (length := 9)
    side hside hedge i j hne (by decide) (by decide)
  apply havoid (containsC11_of_nine_path path (fun k => ?_) (G.symmetric hj) hi)
  obtain ⟨l, hl⟩ := hmem k
  rw [hl]
  exact (hfresh l).symm

/-- A blue clique of size ten admits at most one blue attachment per exterior vertex. -/
theorem clique10_attachment_at_most_one {G : Graph n} (havoid : ¬ ContainsC11 G)
    (side : Fin 10 → Fin n) (hside : Function.Injective side)
    (hedge : ∀ i j, i ≠ j → G.Adj (side i) (side j))
    (v : Fin n) (hfresh : ∀ i, v ≠ side i) : G.neighbourCountOn side v ≤ 1 :=
  G.neighbourCountOn_le_one side v (clique10_attachment_unique havoid side hside hedge v hfresh)

private theorem reaches_one_of_pair {G : Graph n} (side : Fin m → Fin n) (v : Fin n)
    (hdense : m ≤ G.neighbourCountOn side v + 1) {i j : Fin m} (hne : i ≠ j) :
    G.Adj v (side i) ∨ G.Adj v (side j) := by
  classical
  apply Classical.byContradiction
  intro h
  let p := G.neighbourProfile side v
  let missing := (List.finRange m).filter fun i => !p i
  have member (k : Fin m) (hk : ¬ G.Adj v (side k)) : k ∈ missing := by
    simp [missing, p, Graph.neighbourProfile, hk]
  have covers : [i, j] ⊆ missing := by
    intro k hk
    rcases (List.mem_cons.mp hk) with rfl | hk
    · exact member _ (fun hi => h (Or.inl hi))
    · have hj : k = j := List.mem_singleton.mp hk
      subst k
      exact member j (fun hj => h (Or.inr hj))
  have hl := (show [i, j].Nodup by simp [hne]).length_le_of_subset covers
  have hparts : m = (List.finRange m).countP p + (List.finRange m).countP (fun i => !p i) := by
    simpa only [List.length_finRange, decide_not, Bool.decide_coe] using
      (List.length_eq_countP_add_countP p (l := List.finRange m))
  rw [List.countP_eq_length_filter (p := fun i => !p i)] at hparts
  change m = G.neighbourCountOn side v + missing.length at hparts
  simp only [List.length_cons, List.length_nil] at hl
  omega

private def insertionOrder (firstPair : Bool) (i : Fin 11) : Fin 11 :=
  (if firstPair then [0, 9, 1, 2, 3, 4, 5, 6, 7, 8, 10]
    else [0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10])[i.val]'(by cases firstPair <;> exact i.isLt)

private theorem insertionOrder_injective (firstPair : Bool) :
    Function.Injective (insertionOrder firstPair) := by
  cases firstPair
  · exact (by decide : ∀ i j, insertionOrder false i = insertionOrder false j → i = j)
  · exact (by decide : ∀ i j, insertionOrder true i = insertionOrder true j → i = j)

private theorem insertionOrder_edges : ∀ (firstPair : Bool) (i : Fin 11),
    let x := insertionOrder firstPair i
    let y := insertionOrder firstPair (next i)
    (∃ k : Fin 8, x = k.castSucc.castSucc.castSucc ∧ y = k.succ.castSucc.castSucc) ∨
      (x = (if firstPair then 0 else 2) ∧ y = 9) ∨
      (x = 9 ∧ y = (if firstPair then 1 else 3)) ∨
      (x = 8 ∧ y = 10) ∨ (x = 10 ∧ y = 0) := by decide

/-- In the special `7+9` model the distinguished vertex and any other
exterior vertex cannot both be inserted in the large clique. -/
theorem clique9_attachment_with_special_at_most_one {G : Graph n} (havoid : ¬ ContainsC11 G)
    (side : Fin 9 → Fin n) (hside : Function.Injective side)
    (hedge : ∀ i j, i ≠ j → G.Adj (side i) (side j))
    (special v : Fin n) (hspecial : ∀ i, special ≠ side i)
    (hv : ∀ i, v ≠ side i) (hne : v ≠ special)
    (hlarge : 8 ≤ G.neighbourCountOn side special) : G.neighbourCountOn side v ≤ 1 := by
  classical
  apply G.neighbourCountOn_le_one
  intro a b ha hb
  apply Classical.byContradiction
  intro hab
  obtain ⟨path, hmem⟩ := G.clique_paths (length := 8) side hside hedge a b hab
    (by decide) (by decide)
  have reaches (i j : Fin 9) (hij : i ≠ j) :
      G.Adj special (path.vertex i) ∨ G.Adj special (path.vertex j) := by
    obtain ⟨x, hx⟩ := hmem i
    obtain ⟨y, hy⟩ := hmem j
    have hxy : x ≠ y := fun h => hij (path.injective (hx.trans (h ▸ hy.symm)))
    rw [hx, hy]
    exact reaches_one_of_pair side special (by omega) hxy
  have pair : (G.Adj special (path.vertex 0) ∧ G.Adj special (path.vertex 1)) ∨
      (G.Adj special (path.vertex 2) ∧ G.Adj special (path.vertex 3)) := by
    by_cases h₀ : G.Adj special (path.vertex 0)
    · by_cases h₁ : G.Adj special (path.vertex 1)
      · exact Or.inl ⟨h₀, h₁⟩
      · exact Or.inr ⟨(reaches 1 2 (by decide)).resolve_left h₁,
          (reaches 1 3 (by decide)).resolve_left h₁⟩
    · exact Or.inr ⟨(reaches 0 2 (by decide)).resolve_left h₀,
        (reaches 0 3 (by decide)).resolve_left h₀⟩
  obtain ⟨firstPair, hpair₀, hpair₁⟩ : ∃ firstPair : Bool,
      G.Adj special (path.vertex (if firstPair then 0 else 2)) ∧
      G.Adj special (path.vertex (if firstPair then 1 else 3)) := by
    rcases pair with hp | hp
    · exact ⟨true, hp⟩
    · exact ⟨false, hp⟩
  let mid : Fin 10 → Fin n := Fin.lastCases special path.vertex
  have hmid : Function.Injective mid :=
    injective_lastCases special path.injective (fun i => by
      obtain ⟨j, hj⟩ := hmem i
      rw [hj]
      exact (hspecial j).symm)
  let label : Fin 11 → Fin n := Fin.lastCases v mid
  have hlabel : Function.Injective label := injective_lastCases v hmid (fun i => by
    induction i using Fin.lastCases with
    | last => exact hne.symm
    | cast i =>
      obtain ⟨j, hj⟩ := hmem i
      simpa [mid, hj] using (hv j).symm)
  have label_path (i : Fin 9) : label i.castSucc.castSucc = path.vertex i := by simp [label, mid]
  have label_special : label 9 = special := rfl
  have label_exterior : label 10 = v := rfl
  apply havoid
  refine ⟨label ∘ insertionOrder firstPair,
    fun _ _ h => insertionOrder_injective firstPair (hlabel h), fun i => ?_⟩
  rcases insertionOrder_edges firstPair i with ⟨k, hk, hl⟩ | ⟨hk, hl⟩ | ⟨hk, hl⟩ |
      ⟨hk, hl⟩ | ⟨hk, hl⟩
  · simpa only [Function.comp_apply, hk, hl, label_path] using path.consecutive k
  · rw [Function.comp_apply, Function.comp_apply, hk, hl, label_special]
    cases firstPair <;> exact G.symmetric hpair₀
  · rw [Function.comp_apply, Function.comp_apply, hk, hl, label_special]
    cases firstPair <;> exact hpair₁
  · rw [Function.comp_apply, Function.comp_apply, hk, hl, label_exterior]
    change G.Adj (path.vertex (Fin.last 8)) v
    simpa only [path.last] using G.symmetric hb
  · rw [Function.comp_apply, Function.comp_apply, hk, hl, label_exterior]
    have hfirst : path.vertex 0 = side a := path.first
    change G.Adj v (path.vertex 0)
    simpa only [hfirst] using ha

/-- Five common red connectors force a group of at least six exterior
vertices to be red independent. This is the length-ten path test on `W`. -/
theorem independent_of_five_common_neighbours {G : Graph n} (havoid : ¬ ContainsC11 G)
    (side : Fin m → Fin n) (outer : Fin s → Fin n) (hs : 6 ≤ s)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisjoint : ∀ i j, outer i ≠ side j)
    (hcommon : ∀ i j, i ≠ j → 5 ≤ G.commonNeighbourCountOn side (outer i) (outer j)) :
    ∀ i j, ¬ G.Adj (outer i) (outer j) := by
  intro i j he
  have hne : i ≠ j := fun h => G.loopless (outer j) (h ▸ he)
  let complete : Graph s :=
    { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ h => h) (fun _ _ h => h)
    i j hne (show 0 < 5 by decide) (by omega)
  obtain ⟨path, _⟩ := G.alternatingPath_of_common_counts side (outer ∘ order.vertex)
    hside (fun _ _ h => order.injective (houter h)) (fun _ _ => hdisjoint _ _) (by
      intro k
      exact Nat.lt_of_lt_of_le k.isLt (hcommon _ _ (order.consecutive k)))
  apply havoid (containsC11_of_ten_path path ?_)
  have hfirst : order.vertex 0 = i := order.first
  simpa only [Function.comp_apply, hfirst, order.last, id_eq] using G.symmetric he

/-- In either stable-17 model, the vertices with at most one blue and
at most one green neighbour on the larger side form a red stable once
there are at least six of them. -/
theorem exterior_independent_of_low_blue_green (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (side : Fin m → Fin n) (outer : Fin s → Fin n) (hm : 9 ≤ m) (hs : 6 ≤ s)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisjoint : ∀ i j, outer i ≠ side j)
    (hb : ∀ i, (colourGraph colour hsym blue).neighbourCountOn side (outer i) ≤ 1)
    (hg : ∀ i, (colourGraph colour hsym green).neighbourCountOn side (outer i) ≤ 1) :
    ∀ i j, ¬ (colourGraph colour hsym red).Adj (outer i) (outer j) := by
  have hnoRed : ¬ ContainsC11 (colourGraph colour hsym red) :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, h⟩)
  apply independent_of_five_common_neighbours hnoRed side outer hs hside houter hdisjoint
  intro i j _
  have count (k : Fin s) := colour_neighbourCountOn_sum colour hsym side
    (outer k) (hdisjoint k) red blue green hrb hrg hbg
  have hcommon := (colourGraph colour hsym red).commonNeighbourCountOn_lower
    side (outer i) (outer j)
  have hbi := hb i
  have hbj := hb j
  have hgi := hg i
  have hgj := hg j
  have hi := count i
  have hj := count j
  omega

/-- The colour-class independence bound and the remaining one-colour
graph exclusion suffice for the equality. Both are explicit hypotheses. -/
theorem isRamseyNumber41_of_graph_bounds
    (independence : ∀ (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u),
      ¬ MonochromaticC11 colour → ∀ c, ¬ (colourGraph colour hsym c).HasIndependentSet 17)
    (extremal : ∀ G : Graph 41, 274 ≤ G.edgeCount → ¬ G.HasIndependentSet 17 → ContainsC11 G) :
    IsRamseyNumber 41 := by
  apply ramsey_number_iff_upper_bound.mpr
  intro colour hsym
  apply Classical.byContradiction
  intro havoid
  obtain ⟨c, hdense, hno⟩ := exists_dense_c11_free_colourGraph colour hsym havoid
  exact hno (extremal (colourGraph colour hsym c) hdense (independence colour hsym havoid c))

#print axioms stable_two_colouring_on
#print axioms not_both_sides_of_cut
#print axioms clique10_attachment_at_most_one
#print axioms clique9_attachment_with_special_at_most_one
#print axioms exterior_independent_of_low_blue_green
#print axioms isRamseyNumber41_of_graph_bounds

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

theorem containsC11_of_induced {G : Graph n} (vertices : Fin m → Fin n)
    (hinj : Function.Injective vertices) (h : ContainsC11 (G.induced vertices)) :
    ContainsC11 G := by
  obtain ⟨cycle, hcycle, hedge⟩ := h
  exact ⟨vertices ∘ cycle, hinj.comp hcycle, hedge⟩

/-- The extremal edge function used in the C₁₁ block budget. -/
def cycleFreeEdgeBound (order : Nat) : Nat :=
  if order ≤ 10 then order * (order - 1) / 2
  else if order ≤ 17 then 45 + (order - 9) * (order - 10) / 2
  else order * order / 4

private def smallBlockBudget (available : Nat) : Nat :=
  (#[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 46, 48, 51, 55, 60, 66,
    73, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225,
    226, 228, 231, 235, 240, 246, 253, 261, 270, 271, 273] : Array Nat)[available]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_step : ∀ t : Fin 41, ∀ c : Fin 30,
    c.val ≤ t.val → cycleFreeEdgeBound (c.val + 1) + smallBlockBudget (t.val - c.val) ≤
      smallBlockBudget t.val := by decide

private theorem outside_step : ∀ t c : Fin 11, c.val ≤ t.val →
    cycleFreeEdgeBound (c.val + 1) + cycleFreeEdgeBound (t.val - c.val + 1) ≤
      cycleFreeEdgeBound (t.val + 1) := by decide

private def blockCost (block : Nat × Nat) : Nat := block.1 - 1

/-- Sum numerical edge bounds under an additive budget on the orders
minus one. The same induction checks the small and exterior budgets. -/
private theorem sum_le_budget (allowed : Nat × Nat → Prop) (budget : Nat → Nat) (limit : Nat)
    (step : ∀ b, allowed b → ∀ t, blockCost b ≤ t → t ≤ limit →
      b.2 + budget (t - blockCost b) ≤ budget t)
    (blocks : List (Nat × Nat)) (t : Nat) (ht : t ≤ limit)
    (hcost : (blocks.map blockCost).sum ≤ t) (hallowed : ∀ b ∈ blocks, allowed b) :
    (blocks.map Prod.snd).sum ≤ budget t := by
  induction blocks generalizing t with
  | nil => simp
  | cons b rest ih =>
    simp only [List.map_cons, List.sum_cons] at hcost ⊢
    have hb : blockCost b ≤ t := by omega
    have htail := ih (t - blockCost b) (by omega) (by omega) fun d hd =>
      hallowed d (List.mem_cons_of_mem _ hd)
    exact Nat.le_trans (Nat.add_le_add_left htail _) (step b (hallowed b (by simp)) t hb ht)

private theorem small_blocks_le_budget (blocks : List (Nat × Nat)) (cost : Nat) (hc : cost ≤ 40)
    (hcost : (blocks.map blockCost).sum ≤ cost)
    (hentry : ∀ b ∈ blocks, 2 ≤ b.1 ∧ b.1 ≤ 30 ∧ b.2 ≤ cycleFreeEdgeBound b.1) :
    (blocks.map Prod.snd).sum ≤ smallBlockBudget cost := by
  refine sum_le_budget (fun b => 2 ≤ b.1 ∧ b.1 ≤ 30 ∧ b.2 ≤ cycleFreeEdgeBound b.1)
    smallBlockBudget 40 ?_ blocks cost hc hcost hentry
  intro b hb t hbt ht
  have hsize : blockCost b + 1 = b.1 := by unfold blockCost; omega
  have h := small_step ⟨t, by omega⟩ ⟨blockCost b, by omega⟩ hbt
  change cycleFreeEdgeBound (blockCost b + 1) + smallBlockBudget (t - blockCost b) ≤
    smallBlockBudget t at h
  rw [hsize] at h
  exact Nat.le_trans (Nat.add_le_add_right hb.2.2 _) h

private theorem outside_edges_le (blocks : List (Nat × Nat)) (t : Nat) (ht : t ≤ 10)
    (hcost : (blocks.map blockCost).sum ≤ t)
    (hentry : ∀ b ∈ blocks, 2 ≤ b.1 ∧ b.2 ≤ cycleFreeEdgeBound b.1) :
    (blocks.map Prod.snd).sum ≤ cycleFreeEdgeBound (t + 1) := by
  refine sum_le_budget (fun b => 2 ≤ b.1 ∧ b.2 ≤ cycleFreeEdgeBound b.1)
    (fun u => cycleFreeEdgeBound (u + 1)) 10 ?_ blocks t ht hcost hentry
  intro b hb u hbu hu
  have hsize : blockCost b + 1 = b.1 := by unfold blockCost; omega
  have h := outside_step ⟨u, by omega⟩ ⟨blockCost b, by omega⟩ hbu
  change cycleFreeEdgeBound (blockCost b + 1) + cycleFreeEdgeBound (u - blockCost b + 1) ≤
    cycleFreeEdgeBound (u + 1) at h
  rw [hsize] at h
  exact Nat.le_trans (Nat.add_le_add_right hb.2 _) h

/-- The edge floor for an order-`b` block in a graph of order 41
with at least 274 edges. -/
def requiredBlockEdges (b : Nat) : Nat := 274 - cycleFreeEdgeBound (42 - b)

private theorem large_block_in_budget (blocks : List (Nat × Nat))
    (hcost : (blocks.map blockCost).sum ≤ 40)
    (hmin : ∀ b ∈ blocks, 2 ≤ b.1)
    (hlocal : ∀ b ∈ blocks, b.1 ≤ 30 → b.2 ≤ cycleFreeEdgeBound b.1)
    (htotal : 274 ≤ (blocks.map Prod.snd).sum) :
    ∃ b ∈ blocks, 31 ≤ b.1 ∧ b.1 ≤ 41 ∧ requiredBlockEdges b.1 ≤ b.2 := by
  have hlarge : ∃ b ∈ blocks, 31 ≤ b.1 := by
    apply Classical.byContradiction
    intro h
    have cap := small_blocks_le_budget blocks 40 (by decide) hcost (fun b hb => by
      have hlo := hmin b hb
      have hun : ¬ 31 ≤ b.1 := fun h31 => h ⟨b, hb, h31⟩
      exact ⟨hlo, by omega, hlocal b hb (by omega)⟩)
    change (blocks.map Prod.snd).sum ≤ 273 at cap
    omega
  obtain ⟨b, hb, hlo⟩ := hlarge
  obtain ⟨left, right, heq⟩ := List.append_of_mem hb
  have hsplit : blockCost b + ((left ++ right).map blockCost).sum ≤ 40 := by
    rw [heq] at hcost
    simpa only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcost
  have hbCost : blockCost b = b.1 - 1 := rfl
  have hhi : b.1 ≤ 41 := by omega
  have houtside : ((left ++ right).map blockCost).sum ≤ 41 - b.1 := by omega
  have hrest := outside_edges_le (left ++ right) (41 - b.1) (by omega) houtside (by
    intro d hd
    have hm : d ∈ blocks := by
      rw [heq]
      simp only [List.mem_append, List.mem_cons] at hd ⊢
      exact hd.elim Or.inl (fun h => Or.inr (Or.inr h))
    obtain ⟨xs, ys, hrs⟩ := List.append_of_mem hd
    rw [hrs, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at houtside
    have hdcost : blockCost d = d.1 - 1 := rfl
    exact ⟨hmin d hm, hlocal d hm (by omega)⟩)
  have ht : 41 - b.1 + 1 = 42 - b.1 := by omega
  rw [ht] at hrest
  rw [heq] at htotal
  simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at hrest htotal
  exact ⟨b, hb, hlo, hhi, by unfold requiredBlockEdges; omega⟩

private theorem edge_count_le_small (G : Graph n) (hn : n ≤ 10) :
    G.edgeCount ≤ cycleFreeEdgeBound n := by
  classical
  have table : ∀ k : Fin 11, (edgePairs k.val).length = cycleFreeEdgeBound k.val := by decide
  have h : (edgePairs n).length = cycleFreeEdgeBound n := table ⟨n, by omega⟩
  unfold Graph.edgeCount
  rw [← h]
  exact List.countP_le_length

private theorem edge_count_le_small_block {G : Graph n} (D : G.BlockDecomposition)
    (avoid : ¬ ContainsC11 G)
    (extremal : ∀ (m : Nat) (H : Graph m), 11 ≤ m → m ≤ 30 → H.IsTwoConnected →
      ¬ ContainsC11 H → H.edgeCount ≤ cycleFreeEdgeBound m)
    (b : VertexSubset n) (mem : b ∈ D.blocks) (small : b.order ≤ 30) :
    (G.induced b.vertex).edgeCount ≤ cycleFreeEdgeBound b.order := by
  by_cases tiny : b.order ≤ 10
  · exact edge_count_le_small _ tiny
  · rcases D.connected b mem with two | conn
    · omega
    · exact extremal _ _ (by omega) small conn
        (fun h => avoid (containsC11_of_induced _ b.injective h))

/-- The budget on all blocks gives the same bound on an arbitrary
graph of order at most thirty. -/
theorem edgeCount_le_cycleFreeEdgeBound_of_small_blocks {G : Graph n} (hi : n ≤ 30)
    (avoid : ¬ ContainsC11 G)
    (extremal : ∀ (m : Nat) (H : Graph m), 11 ≤ m → m ≤ 30 → H.IsTwoConnected →
      ¬ ContainsC11 H → H.edgeCount ≤ cycleFreeEdgeBound m) :
    G.edgeCount ≤ cycleFreeEdgeBound n := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let data := D.blocks.map fun b => (b.order, (G.induced b.vertex).edgeCount)
  have budget : (data.map blockCost).sum ≤ n - 1 := by
    simpa only [data, List.map_map, Function.comp_def, blockCost] using D.vertex_budget
  have allowed : ∀ b ∈ data, 2 ≤ b.1 ∧ b.1 ≤ 30 ∧ b.2 ≤ cycleFreeEdgeBound b.1 := by
    intro b hb
    obtain ⟨piece, mem, rfl⟩ := List.mem_map.mp hb
    have small := Nat.le_trans piece.order_le hi
    exact ⟨D.order_ge_two piece mem, small, edge_count_le_small_block D avoid extremal piece mem small⟩
  have cap := small_blocks_le_budget data (n - 1) (by omega) budget allowed
  have table : ∀ k : Fin 31, smallBlockBudget (k.val - 1) = cycleFreeEdgeBound k.val := by decide +kernel
  rw [show smallBlockBudget (n - 1) = cycleFreeEdgeBound n from table ⟨n, by omega⟩] at cap
  rw [D.edge_sum]
  simpa only [data, List.map_map, Function.comp_def] using cap

private def properBlockBudget30 (cost : Nat) : Nat :=
  if cost = 29 then 211 else cycleFreeEdgeBound (cost+1)

private theorem properBlockStep30 : ∀ (t c : Fin 30), c.val ≤ 28 → c.val ≤ t.val →
    cycleFreeEdgeBound (c.val+1) + properBlockBudget30 (t.val-c.val) ≤ properBlockBudget30 t.val := by
  decide +kernel


theorem exists_spanning_block_of_dense30 {G : Graph 30} (D : G.BlockDecomposition)
    (avoid : ¬ ContainsC11 G) (dense : 223 ≤ G.edgeCount)
    (extremal : ∀ (m : Nat) (H : Graph m), 11 ≤ m → m ≤ 30 → H.IsTwoConnected →
      ¬ ContainsC11 H → H.edgeCount ≤ cycleFreeEdgeBound m) :
    ∃ b ∈ D.blocks, b.order = 30 := by
  apply Classical.byContradiction
  intro none
  let data := D.blocks.map fun b => (b.order, (G.induced b.vertex).edgeCount)
  have budget : (data.map blockCost).sum ≤ 29 := by
    simpa only [data,List.map_map,Function.comp_def,blockCost] using D.vertex_budget
  let allowed (b : Nat × Nat) := 2 ≤ b.1 ∧ b.1 ≤ 29 ∧ b.2 ≤ cycleFreeEdgeBound b.1
  have allowedData : ∀ b ∈ data, allowed b := by
    intro b hb
    obtain ⟨piece,mem,rfl⟩ := List.mem_map.mp hb
    have size := piece.order_le
    have notFull : piece.order ≠ 30 := fun h => none ⟨piece,mem,h⟩
    exact ⟨D.order_ge_two piece mem,by omega,edge_count_le_small_block D avoid extremal piece mem size⟩
  have cap := sum_le_budget allowed properBlockBudget30 29 (by
    intro b spec t cost hi
    have sd : blockCost b ≤ 28 := by unfold blockCost; obtain ⟨_,h,_⟩ := spec; omega
    have size : blockCost b + 1 = b.1 := by unfold blockCost; obtain ⟨h,_,_⟩ := spec; omega
    have h := properBlockStep30 ⟨t,by omega⟩ ⟨blockCost b,by omega⟩ sd cost
    change cycleFreeEdgeBound (blockCost b+1)+properBlockBudget30 (t-blockCost b) ≤ properBlockBudget30 t at h
    rw [size] at h
    exact Nat.le_trans (Nat.add_le_add_right spec.2.2 _) h) data 29 (by decide) budget allowedData
  change _ ≤ 211 at cap
  have count : G.edgeCount ≤ 211 := by
    rw [D.edge_sum]
    simpa only [data,List.map_map,Function.comp_def] using cap
  omega

/-- Use the generic block decomposition already proved in C₉. Only the
C₁₁ extremal inequality for blocks of orders 11–30 is needed here. -/
theorem exists_large_block_of_small_bounds {G : Graph 41}
    (D : G.BlockDecomposition) (hdense : 274 ≤ G.edgeCount) (havoid : ¬ ContainsC11 G)
    (extremal : ∀ (n : Nat) (H : Graph n), 11 ≤ n → n ≤ 30 → H.IsTwoConnected →
      ¬ ContainsC11 H → H.edgeCount ≤ cycleFreeEdgeBound n) :
    ∃ b ∈ D.blocks, 31 ≤ b.order ∧ b.order ≤ 41 ∧
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount ∧
      (G.induced b.vertex).IsTwoConnected ∧ ¬ ContainsC11 (G.induced b.vertex) := by
  let data := D.blocks.map fun b => (b.order, (G.induced b.vertex).edgeCount)
  have hcost : (data.map blockCost).sum ≤ 40 := by
    simpa only [data, List.map_map, Function.comp_def, blockCost] using D.vertex_budget
  have hmin : ∀ b ∈ data, 2 ≤ b.1 := by
    intro b hb
    obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.mp hb
    exact D.order_ge_two piece hpiece
  have hlocal : ∀ b ∈ data, b.1 ≤ 30 → b.2 ≤ cycleFreeEdgeBound b.1 := by
    intro b hb hsmall
    obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.mp hb
    exact edge_count_le_small_block D havoid extremal piece hpiece hsmall
  have htotal : 274 ≤ (data.map Prod.snd).sum := by
    rw [D.edge_sum] at hdense
    simpa only [data, List.map_map, Function.comp_def] using hdense
  obtain ⟨entry, hentry, hlo, hhi, hcount⟩ := large_block_in_budget data hcost hmin hlocal htotal
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hentry
  refine ⟨b, hb, hlo, hhi, hcount, ?_, ?_⟩
  · rcases D.connected b hb with htwo | hconn
    · omega
    · exact hconn
  · exact fun h => havoid (containsC11_of_induced _ b.injective h)

private def blocksThroughEightBudget (cost : Nat) : Nat :=
  (#[0, 1, 3, 6, 10, 15, 21, 28, 29, 31, 34, 38, 43, 49, 56, 57, 59] : Array Nat)[cost]?.getD 0

private theorem blocksThroughEight_step : ∀ t : Fin 17, ∀ c : Fin 8,
    c.val ≤ t.val → cycleFreeEdgeBound (c.val + 1) + blocksThroughEightBudget (t.val - c.val) ≤
      blocksThroughEightBudget t.val := by decide

/-- A graph of order 17 with at least 68 edges has a block of order at least nine. -/
theorem exists_block_at_least_nine {G : Graph 17} (D : G.BlockDecomposition)
    (hdense : 68 ≤ G.edgeCount) : ∃ b ∈ D.blocks, 9 ≤ b.order := by
  apply Classical.byContradiction
  intro h
  let data := D.blocks.map fun b => (b.order, (G.induced b.vertex).edgeCount)
  have cost : (data.map blockCost).sum ≤ 16 := by
    simpa only [data, List.map_map, Function.comp_def, blockCost] using D.vertex_budget
  have allowed : ∀ b ∈ data, 2 ≤ b.1 ∧ b.1 ≤ 8 ∧ b.2 ≤ cycleFreeEdgeBound b.1 := by
    intro b hb
    obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.mp hb
    have hlt : ¬ 9 ≤ piece.order := fun hn => h ⟨piece, hpiece, hn⟩
    exact ⟨D.order_ge_two piece hpiece, by omega, edge_count_le_small _ (by omega)⟩
  have cap := sum_le_budget (fun b => 2 ≤ b.1 ∧ b.1 ≤ 8 ∧ b.2 ≤ cycleFreeEdgeBound b.1)
    blocksThroughEightBudget 16 (by
      intro b hb t hbt ht
      have hs : blockCost b + 1 = b.1 := by unfold blockCost; omega
      have hs' := blocksThroughEight_step ⟨t, by omega⟩ ⟨blockCost b, by omega⟩ hbt
      change cycleFreeEdgeBound (blockCost b + 1) + blocksThroughEightBudget (t - blockCost b) ≤
        blocksThroughEightBudget t at hs'
      rw [hs] at hs'
      exact Nat.le_trans (Nat.add_le_add_right hb.2.2 _) hs')
    data 16 (by decide) cost allowed
  change (data.map Prod.snd).sum ≤ 59 at cap
  rw [D.edge_sum] at hdense
  change 68 ≤ (D.blocks.map fun b => (G.induced b.vertex).edgeCount).sum at hdense
  simp only [data, List.map_map, Function.comp_def] at cap
  omega

/-- In a decomposition at order 17, the blocks outside a block of
order at least eleven have a complete-graph budget on at most seven labels. -/
theorem remaining_edge_cap17 {G : Graph 17} (D : G.BlockDecomposition)
    (b : VertexSubset 17) (hb : b ∈ D.blocks) (hlo : 11 ≤ b.order) :
    G.edgeCount ≤ (G.induced b.vertex).edgeCount + cycleFreeEdgeBound (18 - b.order) := by
  let data := fun pieces : List (VertexSubset 17) =>
    pieces.map fun q => (q.order, (G.induced q.vertex).edgeCount)
  obtain ⟨left, right, hd⟩ := List.append_of_mem hb
  have cost : (D.blocks.map fun p => p.order - 1).sum ≤ 16 := D.vertex_budget
  rw [hd] at cost
  simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at cost
  have hi : b.order ≤ 17 := by omega
  have rest : ((data (left ++ right)).map blockCost).sum ≤ 17 - b.order := by
    simp only [data, blockCost, List.map_map, Function.comp_def, List.map_append, List.sum_append_nat]
    omega
  have hx := outside_edges_le (data (left ++ right)) (17 - b.order) (by omega) rest (by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    have hmem : q ∈ D.blocks := by
      rw [hd]
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      exact hq.elim Or.inl (fun h => Or.inr (Or.inr h))
    obtain ⟨xs, ys, hr⟩ := List.append_of_mem hq
    have order : q.order ≤ 7 := by
      rw [show data (left ++ right) = data (xs ++ q :: ys) by rw [hr]] at rest
      simp only [data, blockCost, List.map_map, Function.comp_def, List.map_append,
        List.map_cons, List.sum_append_nat, List.sum_cons] at rest
      omega
    exact ⟨D.order_ge_two q hmem, edge_count_le_small _ (by omega)⟩)
  have hn : 17 - b.order + 1 = 18 - b.order := by omega
  rw [hn] at hx
  simp only [data, List.map_map, Function.comp_def, List.map_append, List.sum_append_nat] at hx
  rw [D.edge_sum, hd]
  simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
  omega

private def shortBlockBound (order : Nat) : Nat :=
  if order ≤ 10 then cycleFreeEdgeBound order else 5 * order - 15

private def shortBlockBudget20 (cost : Nat) : Nat :=
  (#[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 46, 48, 51, 55, 60, 66, 73, 81, 90, 91] : Array Nat)[cost]?.getD 0

private theorem shortBlockBudget20_step : ∀ t c : Fin 20, c.val ≤ t.val →
    shortBlockBound (c.val + 1) + shortBlockBudget20 (t.val - c.val) ≤
      shortBlockBudget20 t.val := by decide +kernel

/-- The base bound at order twenty when all cycles have length at most
ten. Combining clique budgets with Kopylov block by block gives 91
rather than the coarser Erdős–Gallai bound of 95. -/
theorem edgeCount_le_91_of_no_long_cycle {G : Graph 20}
    (avoid : ¬ G.HasCycleAtLeast 11) : G.edgeCount ≤ 91 := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let data := D.blocks.map fun b => (b.order, (G.induced b.vertex).edgeCount)
  have budget : (data.map blockCost).sum ≤ 19 := by
    simpa only [data, List.map_map, Function.comp_def, blockCost] using D.vertex_budget
  have allowed : ∀ b ∈ data, 2 ≤ b.1 ∧ b.2 ≤ shortBlockBound b.1 := by
    intro b hb
    obtain ⟨piece, mem, rfl⟩ := List.mem_map.mp hb
    refine ⟨D.order_ge_two piece mem, ?_⟩
    by_cases small : piece.order ≤ 10
    · simpa only [shortBlockBound, ite_eq_left small] using edge_count_le_small _ small
    · rcases D.connected piece mem with two | conn
      · omega
      · rw [shortBlockBound, ite_eq_right small]
        apply kopylov_eleven (by omega) conn
        rintro ⟨m, hm, f, hf, edges⟩
        exact avoid ⟨m, hm, piece.vertex ∘ f, piece.injective.comp hf, edges⟩
  have cap := sum_le_budget (fun b => 2 ≤ b.1 ∧ b.2 ≤ shortBlockBound b.1)
    shortBlockBudget20 19 (by
      intro b hb t hbt ht
      have size : blockCost b + 1 = b.1 := by unfold blockCost; omega
      have step := shortBlockBudget20_step ⟨t, by omega⟩ ⟨blockCost b, by omega⟩ hbt
      change shortBlockBound (blockCost b + 1) + shortBlockBudget20 (t - blockCost b) ≤
        shortBlockBudget20 t at step
      rw [size] at step
      exact Nat.le_trans (Nat.add_le_add_right hb.2 _) step)
    data 19 (by decide) budget allowed
  rw [D.edge_sum]
  simpa only [data, List.map_map, Function.comp_def] using
    (show (data.map Prod.snd).sum ≤ 91 from cap)

/-- The hereditary bound above order 20 from the pivot certificate. -/
def densityBound (n : Nat) : Nat :=
  91 + 9 * min (n - 20) 10 + 10 * min (n - 30) 2 + 8 * (n - 32)

theorem densityBound_lt_requiredBlockEdges (b : Nat) (hlo : 31 ≤ b) (hhi : b ≤ 41) :
    densityBound b < requiredBlockEdges b := by
  have check : ∀ i : Fin 11, densityBound (31 + i.val) < requiredBlockEdges (31 + i.val) := by decide
  have he : 31 + (b - 31) = b := by omega
  simpa only [he] using check ⟨b - 31, by omega⟩

/-- The first and last five labels give the two parts of an induced biclique. -/
def ContainsInducedK55 (G : Graph n) : Prop :=
  ∃ vertices : Fin 10 → Fin n, Function.Injective vertices ∧
    ∀ u v, G.Adj (vertices u) (vertices v) ↔
      (u.val < 5 ∧ 5 ≤ v.val) ∨ (v.val < 5 ∧ 5 ≤ u.val)

/-- Compose the proof via the large-block budget. The restrictions must
hold throughout the order range 31–41 to use the hereditary route
without the separate eliminations by block order. -/
theorem isRamseyNumber41_of_block_bounds
    (independence : ∀ (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u),
      ¬ MonochromaticC11 colour → ∀ c, ¬ (colourGraph colour hsym c).HasIndependentSet 17)
    (extremal : ∀ (n : Nat) (H : Graph n), 11 ≤ n → n ≤ 30 → H.IsTwoConnected →
      ¬ ContainsC11 H → H.edgeCount ≤ cycleFreeEdgeBound n)
    (block_restrictions : ∀ (G : Graph 41) (D : G.BlockDecomposition) (b : VertexSubset 41),
      b ∈ D.blocks → 31 ≤ b.order → b.order ≤ 41 → ¬ ContainsC11 G →
      ¬ G.HasIndependentSet 17 → (G.induced b.vertex).IsTwoConnected →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
      ¬ (G.induced b.vertex).ContainsClique 8 ∧ ¬ ContainsInducedK55 (G.induced b.vertex))
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_graph_bounds independence
  intro G hdense hind
  apply Classical.byContradiction
  intro hno
  obtain ⟨D⟩ := G.exists_blockDecomposition
  obtain ⟨b, hb, hlo, hhi, he, hconn, havoid⟩ :=
    exists_large_block_of_small_bounds D hdense hno extremal
  obtain ⟨hK8, hK55⟩ := block_restrictions G D b hb hlo hhi hno hind hconn he
  have hBin : ¬ (G.induced b.vertex).HasIndependentSet 17 := by
    rintro ⟨stable, hinj, hstable⟩
    exact hind ⟨b.vertex ∘ stable, b.injective.comp hinj, hstable⟩
  have cap := hereditary_bound _ _ hlo hhi havoid hBin hK8 hK55
  have strict := densityBound_lt_requiredBlockEdges _ hlo hhi
  omega

#print axioms exists_large_block_of_small_bounds
#print axioms densityBound_lt_requiredBlockEdges
#print axioms isRamseyNumber41_of_block_bounds

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private def rimGap (a b : Fin 10) : Nat := (b.val + 10 - a.val) % 10

private theorem rimGap_spec : ∀ a b : Fin 10, a ≠ b →
    0 < rimGap a b ∧ rimGap a b < 10 ∧ cycleStep a (rimGap a b) = b ∧
      rimGap a b + rimGap b a = 10 := by decide

/-- An exterior path of length `d` can attach to two distinct rim vertices
only when both arcs between those attachments have length at least `d + 2`. -/
theorem rim_gaps_of_exterior_path {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) {u v : Fin n} (P : G.SimplePath d u v)
    (fresh : ∀ i j, P.vertex i ≠ cycle j) {a b : Fin 10} (hab : a ≠ b)
    (ha : G.Adj u (cycle a)) (hb : G.Adj v (cycle b)) :
    d + 2 ≤ rimGap a b ∧ d + 2 ≤ rimGap b a := by
  have arc {a b : Fin 10} {u v : Fin n} (P : G.SimplePath d u v)
      (hf : ∀ i j, P.vertex i ≠ cycle j) (hne : a ≠ b)
      (ha : G.Adj u (cycle a)) (hb : G.Adj v (cycle b)) : d + 2 ≤ rimGap a b := by
    obtain ⟨ear, hcore⟩ := G.attach_exterior_path cycle hinj hne P hf (G.symmetric ha) hb
    obtain ⟨pos, lt, step, _⟩ := rimGap_spec a b hne
    exact G.longestCycle_ear_bound cycle hinj edges avoid a (rimGap a b) pos lt
      (by omega) (ear.reframe rfl (congrArg cycle step.symm)) hcore
  exact ⟨arc P fresh hab ha hb, arc P.reverse (fun i j => fresh i.rev j) hab.symm hb ha⟩

theorem same_rim_contact_of_long_exterior_path {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) {u v : Fin n} (P : G.SimplePath d u v)
    (long : 4 ≤ d) (fresh : ∀ i j, P.vertex i ≠ cycle j)
    {a b : Fin 10} (ha : G.Adj u (cycle a)) (hb : G.Adj v (cycle b)) : a = b := by
  apply Classical.byContradiction
  intro h
  have hs := rim_gaps_of_exterior_path cycle hinj edges avoid P fresh h ha hb
  have sum := (rimGap_spec a b h).2.2.2
  omega

private theorem profile_has_no_consecutive {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) {v : Fin n} (outside : ∀ i, v ≠ cycle i) :
    ∀ i, (G.neighbourProfile cycle v i && G.neighbourProfile cycle v (cycleStep i 1)) = false := by
  intro i
  have hstep : ∀ j : Fin 10, j ≠ cycleStep j 1 ∧ rimGap j (cycleStep j 1) = 1 := by decide
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨ha, hb⟩ : G.Adj v (cycle i) ∧ G.Adj v (cycle (cycleStep i 1)) := by
    simpa [Graph.neighbourProfile] using h
  have bound := (rim_gaps_of_exterior_path cycle hinj edges avoid (Graph.SimplePath.single G v)
    (fun _ => outside) (hstep i).1 ha hb).1
  rw [(hstep i).2] at bound
  omega

private def maskProfile (mask : Fin 1024) (i : Fin 10) : Bool := mask.val.testBit i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem maximal_profile_is_parity_check : ∀ mask : Fin 1024,
    (∀ i, (maskProfile mask i && maskProfile mask (cycleStep i 1)) = false) →
    5 ≤ (List.finRange 10).countP (maskProfile mask) →
    ∃ parity : Bool, ∀ i, maskProfile mask i = decide (i.val % 2 = parity.toNat) := by decide

/-- All five contacts of a vertex off a longest 10-cycle form one parity class. -/
theorem five_rim_contacts_form_parity {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) {v : Fin n} (outside : ∀ i, v ≠ cycle i)
    (contacts : 5 ≤ G.neighbourCountOn cycle v) :
    ∃ parity : Bool, ∀ i, G.Adj v (cycle i) ↔ i.val % 2 = parity.toNat := by
  classical
  let p := G.neighbourProfile cycle v
  let mask : Fin 1024 := ⟨packMask p, packMask_bound p⟩
  have hp : maskProfile mask = p := funext fun i => packMask_bits p i
  have cap : 5 ≤ (List.finRange 10).countP p := contacts
  obtain ⟨parity, hs⟩ := maximal_profile_is_parity_check mask
    (by simpa only [hp] using profile_has_no_consecutive cycle hinj edges avoid outside)
    (by simpa only [hp] using cap)
  refine ⟨parity, fun i => ?_⟩
  have h := hs i
  rw [hp] at h
  exact ⟨fun e => of_decide_eq_true (h.symm.trans (decide_eq_true e)),
    fun e => of_decide_eq_true (h.trans (decide_eq_true e))⟩

private def CrossingPair (u v : Fin 10) : Prop :=
  0 < u.val ∧ u.val < 5 ∧ 5 < v.val

private instance (u v : Fin 10) : Decidable (CrossingPair u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def hasRimEdge (u v : Fin 10) : Prop :=
  cycleStep u 1 = v ∨ cycleStep v 1 = u

private instance (u v : Fin 10) : Decidable (hasRimEdge u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def crossingChordPath (u v : Fin 10) : List (Fin 10) :=
  if 10 ≤ u.val + v.val then
    (List.range (u.val + 1)).map (Fin.ofNat 10) ++
      (List.range (v.val - 4)).map (fun i => Fin.ofNat 10 (v.val - i))
  else
    (List.range (11 - v.val)).map (fun i => Fin.ofNat 10 (10 - i)) ++
      (List.range (6 - u.val)).map (fun i => Fin.ofNat 10 (u.val + i))

private def usesRimOrChord (u v a b : Fin 10) : Prop :=
  hasRimEdge a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)

private instance (u v a b : Fin 10) : Decidable (usesRimOrChord u v a b) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _) ∨ (_ ∧ _)))

set_option maxRecDepth 4096 in
private theorem crossing_path_check : ∀ u v : Fin 10, CrossingPair u v →
    let word := crossingChordPath u v
    7 ≤ word.length ∧ word.Nodup ∧ word[0]? = some 0 ∧
    word[word.length - 1]? = some 5 ∧
    ∀ i : Fin (word.length - 1),
      (word[i.val]?).any (fun a => (word[i.val + 1]?).any (fun b => decide (usesRimOrChord u v a b))) = true := by
  decide

private theorem crossing_chord_forces_long_rim_path {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (u v : Fin 10) (cross : CrossingPair u v) (chord : G.Adj (cycle u) (cycle v)) :
    ∃ d, ∃ P : G.SimplePath d (cycle 0) (cycle 5), 6 ≤ d ∧
      ∀ i, ∃ j, P.vertex i = cycle j := by
  obtain ⟨hlen, hnodup, hfirst, hlast, hadj⟩ := crossing_path_check u v cross
  let word := crossingChordPath u v
  change 7 ≤ word.length at hlen
  let d := word.length - 1
  have hd : d + 1 = word.length := by omega
  let idx (i : Fin (d + 1)) : Fin 10 := word[i.val]'(by rw [← hd]; exact i.isLt)
  have hi : Function.Injective idx := fun _ _ h => Fin.ext (hnodup.eq_of_getElem_eq _ _ h)
  have first : idx 0 = 0 := by
    change word[0]? = some 0 at hfirst
    rw [List.getElem?_eq_getElem (by omega)] at hfirst
    exact Option.some.inj hfirst
  have last : idx (Fin.last d) = 5 := by
    change word[d]? = some 5 at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  let P : G.SimplePath d (cycle 0) (cycle 5) :=
    ⟨cycle ∘ idx, hinj.comp hi, congrArg cycle first, congrArg cycle last, fun i => by
      have h := hadj i
      change (word[i.val]?).any (fun a => (word[i.val + 1]?).any (fun b =>
        decide (usesRimOrChord u v a b))) = true at h
      have lo := i.isLt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
      have he : usesRimOrChord u v (idx i.castSucc) (idx i.succ) := of_decide_eq_true h
      change G.Adj (cycle (idx i.castSucc)) (cycle (idx i.succ))
      rcases he with (h | h) | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact h ▸ edges _
      · exact h ▸ G.symmetric (edges _)
      · exact h₁.symm ▸ h₂.symm ▸ chord
      · exact h₁.symm ▸ h₂.symm ▸ G.symmetric chord⟩
  exact ⟨d, P, by omega, fun i => ⟨idx i, rfl⟩⟩

private def permittedRimGraph : Graph 10 where
  Adj a b := a ≠ b ∧ ¬ CrossingPair a b ∧ ¬ CrossingPair b a
  symmetric := fun ⟨h, h₁, h₂⟩ => ⟨h.symm, h₂, h₁⟩
  loopless _ h := h.1 rfl

private theorem permitted_rim_edge_count : permittedRimGraph.edgeCount = 29 := by
  classical
  let keep (e : Fin 10 × Fin 10) := decide
    (e.1 ≠ e.2 ∧ ¬ CrossingPair e.1 e.2 ∧ ¬ CrossingPair e.2 e.1)
  have count : (edgePairs 10).countP keep = 29 := by decide
  unfold Graph.edgeCount
  rw [← count]
  apply List.countP_congr
  intro e _
  have equivalent : permittedRimGraph.Adj e.1 e.2 ↔
    e.1 ≠ e.2 ∧ ¬ CrossingPair e.1 e.2 ∧ ¬ CrossingPair e.2 e.1 := Iff.rfl
  exact ⟨fun h => @decide_eq_true _ _ (equivalent.mp (@of_decide_eq_true _ _ h)),
    fun h => @decide_eq_true _ _ (equivalent.mpr (@of_decide_eq_true _ _ h))⟩

/-- A five-edge ear between antipodes rules out the sixteen crossing
chords. The two six-vertex arcs share just the antipodal edge, so the rim
has at most 29 edges. -/
theorem rim_edges_le29_of_antipodal_ear {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) (ear : G.SimplePath 5 (cycle 5) (cycle 0))
    (fresh : ∀ i, 0 < i.val → i.val < 5 → ∀ j, ear.vertex i ≠ cycle j) :
    (G.induced cycle).edgeCount ≤ 29 := by
  have no_cross (u v : Fin 10) (hc : CrossingPair u v) : ¬ G.Adj (cycle u) (cycle v) := by
    intro h
    obtain ⟨d, P, hd, inside⟩ := crossing_chord_forces_long_rim_path cycle hinj edges u v hc h
    obtain ⟨C, hin, he⟩ := G.cycle_of_two_paths P ear (by omega) (by decide) (fun i j hi hj => by
      intro eq
      obtain ⟨r, hr⟩ := inside i
      by_cases hz : j.val = 0
      · have hj₀ : j = 0 := Fin.ext hz
        have first : ear.vertex 0 = cycle 5 := ear.first
        have eq' := congrArg Fin.val (P.injective (eq.trans ((hj₀ ▸ first).trans P.last.symm)))
        change i.val = d at eq'
        omega
      · exact fresh j (by omega) hj r (eq.symm.trans hr))
    exact avoid ⟨d + 5, by omega, C, hin, he⟩
  rw [← permitted_rim_edge_count]
  apply Graph.edgeCount_le_of_edge_subset (G := G.induced cycle)
  intro a b hab
  exact ⟨fun eq => G.loopless _ (eq ▸ hab), fun hc => no_cross a b hc hab,
    fun hc => no_cross b a hc (G.symmetric hab)⟩

private theorem short_list_edge_budget {G : Graph n} (xs : List (Fin n)) (cap : Nat) :
    xs.length ≤ cap + 1 → G.edgeCountIn xs ≤ deletionBudget cap xs.length := by
  classical
  induction xs with
  | nil => simp [Graph.edgeCountIn, deletionBudget]
  | cons x rest ih =>
    intro hl
    have hlen : rest.length ≤ cap := by simpa using hl
    have h := ih (by omega)
    have room : G.degreeIn rest x ≤ rest.length := List.countP_le_length
    simp only [Graph.edgeCountIn, List.length_cons, deletionBudget, Nat.min_eq_right hlen]
    omega

private theorem sum_map_le_constant (xs : List α) (f : α → Nat) (cap : Nat)
    (h : ∀ x ∈ xs, f x ≤ cap) : (xs.map f).sum ≤ cap * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have h₁ := h x (by simp)
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- The exterior K₄ with its two antipodal rim contacts cannot occur in
the dense 15–17 vertex core. It alone removes sixteen allowable rim edges. -/
theorem isolated_antipodal_K4_impossible {G : Graph n} (lo : 15 ≤ n) (hi : n ≤ 17)
    (dense : 4 * n ≤ G.edgeCount) (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (rimEdges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    (K : Fin 4 → Fin n) (hK : Function.Injective K)
    (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j)) (outsideK : ∀ i j, K i ≠ cycle j)
    (rimContacts : ∀ i j, G.Adj (K i) (cycle j) ↔ j = 0 ∨ j = 5)
    (isolated : ∀ i v, (∀ j, v ≠ cycle j) → (∀ j, v ≠ K j) → ¬ G.Adj (K i) v) : False := by
  classical
  obtain ⟨P, inK⟩ := G.clique_paths (length := 3) K hK clique 0 1 (by decide) (by decide)
    (by decide)
  have fresh (i : Fin 4) (j : Fin 10) : P.vertex i ≠ cycle j := by
    obtain ⟨l, hl⟩ := inK i
    rw [hl]
    exact outsideK l j
  obtain ⟨ear, earFresh⟩ := G.attach_exterior_path cycle hinj (a := 5) (b := 0) (by decide)
    P fresh (G.symmetric ((rimContacts 0 5).mpr (Or.inr rfl)))
    ((rimContacts 1 0).mpr (Or.inl rfl))
  let rim := (List.finRange 10).map cycle
  have capRim : G.edgeCountIn rim ≤ 29 := by
    rw [show G.edgeCountIn rim = (G.induced cycle).edgeCount by
      rw [← G.edgeCountIn_induced, Graph.edgeCountIn_finRange]]
    exact rim_edges_le29_of_antipodal_ear cycle hinj rimEdges avoid ear earFresh
  obtain ⟨outside, hO, hOfresh, hOall, partition, hsize⟩ := Graph.partition_around cycle hinj
  let four := (List.finRange 4).map K
  let rest := outside.filter (fun x => !four.contains x)
  have freshR (x : Fin n) (hx : x ∈ rest) : (∀ j, x ≠ cycle j) ∧ (∀ j, x ≠ K j) := by
    have h := List.mem_filter.mp hx
    refine ⟨hOfresh x h.1, fun j he => ?_⟩
    have no : x ∉ four := by simpa using h.2
    exact no (List.mem_map.mpr ⟨j, List.mem_finRange j, he.symm⟩)
  have hfour : four.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp fun h he => h (hK he))
  have sub : four ⊆ outside := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hOall _ (outsideK i)
  have joinNodup : (four ++ rest).Nodup := List.nodup_append.mpr ⟨hfour, hO.filter _, by
    intro u hu v hv eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact (freshR v hv).2 i eq.symm⟩
  have joined : outside.Perm (four ++ rest) :=
    (List.perm_ext_iff_of_nodup hO joinNodup).mpr (fun x => by
      rw [List.mem_append]
      constructor
      · intro hx
        by_cases h : x ∈ four
        · exact Or.inl h
        · exact Or.inr (by simp [rest, hx, h])
      · rintro (h | h)
        · exact sub h
        · exact (List.mem_filter.mp h).1)
  have lenFour : four.length = 4 := by simp [four]
  have lenRest := joined.length_eq
  simp only [List.length_append, lenFour] at lenRest
  have capK := short_list_edge_budget (G := G) four 3 (by omega)
  rw [lenFour] at capK
  have capRest := short_list_edge_budget (G := G) rest 3 (by omega)
  have tiny : ∀ i : Fin 4, deletionBudget 3 i.val ≤ 3 := by decide
  have capRest' := Nat.le_trans capRest (tiny ⟨rest.length, by omega⟩)
  have restRim (x : Fin n) (hx : x ∈ rest) : G.degreeIn rim x ≤ 5 := by
    change G.degreeIn ((List.finRange 10).map cycle) x ≤ 5
    rw [G.cycle_degree_eq_contacts]
    exact G.cycle_contacts_le_half cycle (by decide) hinj rimEdges avoid (freshR x hx).1
  have fourRim (x : Fin n) (hx : x ∈ four) : G.degreeIn rim x ≤ 2 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    change G.degreeIn ((List.finRange 10).map cycle) (K i) ≤ 2
    rw [G.cycle_degree_eq_contacts, Graph.neighbourCountOn_eq_countP]
    have counts : (List.finRange 10).countP (fun j => decide (j = 0 ∨ j = 5)) = 2 := by decide
    rw [← counts]
    apply Nat.le_of_eq
    exact List.countP_congr (fun j _ =>
      ⟨fun h => decide_eq_true ((rimContacts i j).mp (of_decide_eq_true h)),
        fun h => decide_eq_true ((rimContacts i j).mpr (of_decide_eq_true h))⟩)
  have fourRest (x : Fin n) (hx : x ∈ four) : G.degreeIn rest x ≤ 0 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have hzero : G.degreeIn rest (K i) = 0 := by
      unfold Graph.degreeIn
      apply List.countP_eq_zero.mpr
      intro y hy h
      exact isolated i y (freshR y hy).1 (freshR y hy).2 (of_decide_eq_true h)
    omega
  have a := sum_map_le_constant rest (G.degreeIn rim) 5 restRim
  have b := sum_map_le_constant four (G.degreeIn rim) 2 fourRim
  have c := sum_map_le_constant four (G.degreeIn rest) 0 fourRest
  have count := G.edgeCountIn_perm (partition.trans (joined.append_right rim))
  rw [G.edgeCountIn_finRange, G.edgeCountIn_append (four ++ rest) rim,
    G.edgeCountIn_append four rest, List.map_append, List.sum_append] at count
  change G.edgeCountIn four ≤ 6 at capK
  change G.edgeCountIn rest ≤ 3 at capRest'
  rw [lenFour] at b
  omega

private def permitsContact (d : Nat) (mask : Fin 1024) (b : Fin 10) : Bool :=
  (List.finRange 10).all fun a =>
    !maskProfile mask a || decide (a = b ∨ (d + 2 ≤ rimGap a b ∧ d + 2 ≤ rimGap b a))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_contact_check : ∀ (d : Fin 3) (mask : Fin 1024),
    0 < d.val → 5 - d.val ≤ (List.finRange 10).countP (maskProfile mask) →
    (List.finRange 10).countP (permitsContact d.val mask) ≤ 2 := by decide

private theorem two_rich_ends_of_short_path_impossible {G : Graph n}
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    {u v : Fin n} (P : G.SimplePath d u v) (positive : 0 < d) (short : d ≤ 2)
    (fresh : ∀ i j, P.vertex i ≠ cycle j)
    (hu : 5 - d ≤ G.neighbourCountOn cycle u) (hv : 5 - d ≤ G.neighbourCountOn cycle v) :
    False := by
  classical
  let p := G.neighbourProfile cycle u
  let mask : Fin 1024 := ⟨packMask p, packMask_bound p⟩
  have hp : maskProfile mask = p := funext fun i => packMask_bits p i
  have hdeg : 5 - d ≤ (List.finRange 10).countP (maskProfile mask) := by
    rw [hp]
    exact hu
  have hcap := short_contact_check ⟨d, by omega⟩ mask positive hdeg
  change (List.finRange 10).countP (permitsContact d mask) ≤ 2 at hcap
  have hle : G.neighbourCountOn cycle v ≤ (List.finRange 10).countP (permitsContact d mask) := by
    rw [Graph.neighbourCountOn_eq_countP]
    apply List.countP_mono_left
    intro b _ hb
    have hedge : G.Adj v (cycle b) := of_decide_eq_true hb
    apply List.all_eq_true.mpr
    intro a _
    by_cases ha : G.Adj u (cycle a)
    · have comp : a = b ∨ (d + 2 ≤ rimGap a b ∧ d + 2 ≤ rimGap b a) := by
        by_cases he : a = b
        · exact Or.inl he
        · exact Or.inr (rim_gaps_of_exterior_path cycle hinj edges avoid P fresh he ha hedge)
      simp [comp]
    · simp [hp, p, Graph.neighbourProfile, ha]
  omega

private theorem opposite_of_three_path {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) {u v : Fin n} (P : G.SimplePath 3 u v)
    (fresh : ∀ i j, P.vertex i ≠ cycle j)
    {a b : Fin 10} (ha : G.Adj u (cycle a)) (hb : G.Adj v (cycle b)) :
    b = a ∨ b = cycleStep a 5 := by
  by_cases h : b = a
  · exact Or.inl h
  · have ne : a ≠ b := fun e => h e.symm
    have hs := rim_gaps_of_exterior_path cycle hinj edges avoid P fresh ne ha hb
    obtain ⟨_, _, step, sum⟩ := rimGap_spec a b ne
    have gap : rimGap a b = 5 := by omega
    rw [gap] at step
    exact Or.inr step.symm

private theorem exact_two_contacts {G : Graph n} (cycle : Fin 10 → Fin n) (v : Fin n)
    (a b : Fin 10) (low : 2 ≤ G.neighbourCountOn cycle v)
    (cover : ∀ i, G.Adj v (cycle i) → i = a ∨ i = b) :
    ∀ i, G.Adj v (cycle i) ↔ i = a ∨ i = b := by
  have ha : G.Adj v (cycle a) := by
    obtain ⟨i, hi, hf⟩ := G.exists_neighbourOn_avoiding cycle v [b] (by simp; omega)
    exact ((cover i hi).resolve_right (fun h => hf (by simp [h]))) ▸ hi
  have hb : G.Adj v (cycle b) := by
    obtain ⟨i, hi, hf⟩ := G.exists_neighbourOn_avoiding cycle v [a] (by simp; omega)
    exact ((cover i hi).resolve_left (fun h => hf (by simp [h]))) ▸ hi
  exact fun i => ⟨cover i, fun h => h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩

private theorem two_contacts_bound {G : Graph n} (cycle : Fin 10 → Fin n) (v : Fin n)
    (a b : Fin 10) (cover : ∀ i, G.Adj v (cycle i) → i = a ∨ i = b) :
    G.neighbourCountOn cycle v ≤ 2 := by
  classical
  rw [Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter]
  have sub : (List.finRange 10).filter (G.neighbourProfile cycle v) ⊆ [a, b] := by
    intro i hi
    exact List.mem_cons.mpr ((cover i (of_decide_eq_true (List.mem_filter.mp hi).2)).imp id
      List.mem_singleton.mpr)
  have hnodup : ((List.finRange 10).filter (G.neighbourProfile cycle v)).Nodup :=
    (List.nodup_finRange _).filter _
  exact hnodup.length_le_of_subset sub

private theorem endpoint_neighbours_on_path {G : Graph n} {outside : List (Fin n)}
    {u v : Fin n} (P : G.SimplePath d u v) (inP : ∀ i, P.vertex i ∈ outside)
    (maximal : ∀ l u v, (Q : G.SimplePath l u v) → (∀ i, Q.vertex i ∈ outside) → l ≤ d) :
    ∀ x ∈ outside, G.Adj v x → x ∈ P.vertexList := by
  classical
  intro x hx he
  apply Classical.byContradiction
  intro h
  let Q := P.snoc x (fun i heq => h ((P.mem_vertexList x).mpr ⟨i, heq⟩)) he
  have all (i : Fin (d + 2)) : Q.vertex i ∈ outside := by
    induction i using Fin.lastCases with
    | last => simpa only [Q.last] using hx
    | cast i => simpa only [Q, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using inP i
  have cap := maximal _ _ _ Q all
  omega

private theorem full_degree_on_list {G : Graph n} {vertices : List (Fin n)}
    (nodup : vertices.Nodup) (size : vertices.length = d + 1)
    {x : Fin n} (hx : x ∈ vertices) (degree : d ≤ G.degreeIn vertices x) :
    ∀ y ∈ vertices, x ≠ y → G.Adj x y := by
  classical
  have eraseSize : (vertices.erase x).length = d := by rw [List.length_erase_of_mem hx, size]; omega
  have counts := (List.perm_cons_erase hx).countP_eq (fun y => decide (G.Adj x y))
  simp only [List.countP_cons, decide_eq_true_eq, G.loopless x, ite_false, Nat.add_zero] at counts
  rw [show G.degreeIn vertices x = _ from counts] at degree
  have all : (vertices.erase x).countP (fun y => decide (G.Adj x y)) =
      (vertices.erase x).length :=
    Nat.le_antisymm List.countP_le_length (by rw [eraseSize]; exact degree)
  intro y hy hne
  exact of_decide_eq_true (List.countP_eq_length.mp all y
    (nodup.mem_erase_iff.mpr ⟨hne.symm, hy⟩))

private theorem full_degree_on_path {G : Graph n} {u v : Fin n} (P : G.SimplePath d u v)
    {x : Fin n} (hx : x ∈ P.vertexList) (degree : d ≤ G.degreeIn P.vertexList x) :
    ∀ y ∈ P.vertexList, x ≠ y → G.Adj x y :=
  full_degree_on_list P.vertexList_nodup (by simp [Graph.SimplePath.vertexList]) hx degree

private theorem endpoint_degree_on_path {G : Graph n} {outside : List (Fin n)}
    (nodup : outside.Nodup) {u v : Fin n} (P : G.SimplePath d u v)
    (inP : ∀ i, P.vertex i ∈ outside)
    (maximal : ∀ l u v, (Q : G.SimplePath l u v) → (∀ i, Q.vertex i ∈ outside) → l ≤ d) :
    G.degreeIn outside v ≤ G.degreeIn P.vertexList v ∧ G.degreeIn P.vertexList v ≤ d := by
  classical
  constructor
  · unfold Graph.degreeIn
    simp only [List.countP_eq_length_filter]
    have keep : (outside.filter fun x => decide (G.Adj v x)).Nodup := nodup.filter _
    apply keep.length_le_of_subset
    intro x hx
    obtain ⟨hm, ha⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr
      ⟨endpoint_neighbours_on_path P inP maximal x hm (of_decide_eq_true ha), ha⟩
  · have h := G.degreeIn_le_pred_length ((P.mem_vertexList v).mpr ⟨Fin.last d, P.last⟩)
    simpa [Graph.SimplePath.vertexList] using h

private theorem no_single_exit {G : Graph n} (conn : G.IsTwoConnected)
    (S : Fin n → Prop) {left right removed : Fin n}
    (hleft : S left) (hright : ¬ S right) (hneL : left ≠ removed) (hneR : right ≠ removed)
    (exit : ∀ a b, S a → ¬ S b → G.Adj a b → b = removed) : False := by
  obtain ⟨d, v, P, hv, hav, inside⟩ :=
    G.path_to_set_avoiding conn (fun v => ¬ S v) hneL hneR hright
  have pd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    have eq : (0 : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [h])
    have same := P.first.symm.trans ((congrArg P.vertex eq).trans P.last)
    exact hv (same ▸ hleft)
  let pred : Fin d := ⟨d - 1, by omega⟩
  have e := P.consecutive pred
  have last : pred.succ = Fin.last d := Fin.ext (by change d - 1 + 1 = d; omega)
  rw [last, P.last] at e
  have inS : S (P.vertex pred.castSucc) := Classical.byContradiction
    (inside pred.castSucc (by change d - 1 < d; omega))
  exact hav (Fin.last d) (P.last.trans (exit _ _ inS hv e))

private theorem no_maximum_exterior_four_path {G : Graph n} (conn : G.IsTwoConnected)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    (outside : List (Fin n)) (nodup : outside.Nodup)
    (fresh : ∀ x ∈ outside, ∀ j, x ≠ cycle j)
    (covers : ∀ x, (∀ j, x ≠ cycle j) → x ∈ outside)
    (split : ∀ x, 5 ≤ G.degreeIn outside x + G.neighbourCountOn cycle x)
    {u v : Fin n} (P : G.SimplePath 4 u v) (hP : ∀ i, P.vertex i ∈ outside)
    (maxlen : ∀ d a b, (Q : G.SimplePath d a b) → (∀ i, Q.vertex i ∈ outside) → d ≤ 4) :
    False := by
  classical
  have hv := endpoint_degree_on_path nodup P hP maxlen
  have hu := endpoint_degree_on_path nodup P.reverse (fun i => hP i.rev) maxlen
  have posU : 0 < G.neighbourCountOn cycle u := by have := split u; omega
  have posV : 0 < G.neighbourCountOn cycle v := by have := split v; omega
  obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle u [] (by simpa using posU)
  obtain ⟨b, hb, _⟩ := G.exists_neighbourOn_avoiding cycle v [] (by simpa using posV)
  have share (i j : Fin 10) (hi : G.Adj u (cycle i)) (hj : G.Adj v (cycle j)) : i = j :=
    same_rim_contact_of_long_exterior_path cycle hinj edges avoid P (by decide)
      (fun i => fresh _ (hP i)) hi hj
  have smallV : G.neighbourCountOn cycle v ≤ 1 :=
    G.neighbourCountOn_le_one cycle v (fun i j hi hj => (share a i ha hi).symm.trans (share a j ha hj))
  have lowV : 4 ≤ G.degreeIn P.vertexList v := by have := split v; omega
  have partV : v ∈ P.vertexList := (P.mem_vertexList v).mpr ⟨Fin.last 4, P.last⟩
  have partU : u ∈ P.vertexList := (P.mem_vertexList u).mpr ⟨0, P.first⟩
  have distinct : v ≠ u := fun e => by
    have idx := congrArg Fin.val (P.injective (P.last.trans (e.trans P.first.symm)))
    change 4 = 0 at idx
    omega
  have close := full_degree_on_path P partV lowV u partU distinct
  let C := P.vertex
  have cycleEdges : ∀ i, G.Adj (C i) (C (cycleStep i 1)) := G.cycle_embedding_of_closed_path P close
  have walk (i : Fin 5) : ∃ Q : G.SimplePath 4 (C (cycleStep i 1)) (C i),
      ∀ j, ∃ k, Q.vertex j = C k := by
    have back : cycleStep (cycleStep i 1) 4 = i := by
      rw [cycleStep_add]
      exact cycleStep_period i
    let Q := (G.path_along_cycle C P.injective cycleEdges (cycleStep i 1) (by decide : 4 < 5)).reframe
      rfl (congrArg C back)
    exact ⟨Q, fun j => ⟨cycleStep (cycleStep i 1) j.val, rfl⟩⟩
  have inOutside {i : Fin 5} (Q : G.SimplePath 4 (C (cycleStep i 1)) (C i))
      (hq : ∀ j, ∃ k, Q.vertex j = C k) (j : Fin 5) : Q.vertex j ∈ outside := by
    obtain ⟨k, hk⟩ := hq j
    exact hk.symm ▸ hP k
  have mark (i : Fin 5) : ∃ j, G.Adj (C i) (cycle j) := by
    obtain ⟨Q, hq⟩ := walk i
    have d := endpoint_degree_on_path nodup Q (inOutside Q hq) maxlen
    have pos : 0 < G.neighbourCountOn cycle (C i) := by have := split (C i); omega
    obtain ⟨j, hj, _⟩ := G.exists_neighbourOn_avoiding cycle (C i) [] (by simpa using pos)
    exact ⟨j, hj⟩
  let label (i : Fin 5) := Classical.choose (mark i)
  have hl (i : Fin 5) : G.Adj (C i) (cycle (label i)) := Classical.choose_spec (mark i)
  have eq (i : Fin 5) (j : Fin 10) (h : G.Adj (C i) (cycle j)) : label (cycleStep i 1) = j := by
    obtain ⟨Q, hq⟩ := walk i
    exact same_rim_contact_of_long_exterior_path cycle hinj edges avoid Q (by decide)
      (fun k => fresh _ (inOutside Q hq k)) (hl (cycleStep i 1)) h
  have equal : ∀ i, label i = label 0 := by
    have h0 : label 1 = label 0 := eq 0 _ (hl 0)
    have h1 : label 2 = label 1 := eq 1 _ (hl 1)
    have h2 : label 3 = label 2 := eq 2 _ (hl 2)
    have h3 : label 4 = label 3 := eq 3 _ (hl 3)
    intro i
    have cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases cases i with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h0
    · exact h1.trans h0
    · exact h2.trans (h1.trans h0)
    · exact h3.trans (h2.trans (h1.trans h0))
  let S (x : Fin n) := ∃ i : Fin 5, C i = x
  let other := cycleStep (label 0) 1
  have anchor_ne : other ≠ label 0 := (by decide : ∀ i : Fin 10, cycleStep i 1 ≠ i) _
  refine no_single_exit conn S (left := C 0) (right := cycle other) (removed := cycle (label 0))
    ⟨0, rfl⟩ (fun ⟨i, e⟩ => fresh _ (hP i) other e) (fresh _ (hP 0) _) (fun e => anchor_ne (hinj e)) ?_
  intro x w hx hw hwedge
  obtain ⟨i, rfl⟩ := hx
  by_cases exterior : ∀ j, w ≠ cycle j
  · obtain ⟨Q, hq⟩ := walk i
    let longer := Q.snoc w (fun j he => by
      obtain ⟨k, hk⟩ := hq j
      exact hw ⟨k, hk.symm.trans he⟩) hwedge
    have all (j : Fin 6) : longer.vertex j ∈ outside := by
      induction j using Fin.lastCases with
      | last => simpa only [longer.last] using covers w exterior
      | cast j => simpa only [longer, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using inOutside Q hq j
    have impossible := maxlen _ _ _ longer all
    omega
  · obtain ⟨j, hj⟩ : ∃ j, w = cycle j := Classical.byContradiction
      (fun h => exterior (fun j hj => h ⟨j, hj⟩))
    subst w
    exact congrArg cycle ((eq i j hwedge).symm.trans (equal (cycleStep i 1)))

private theorem closed_exterior_cycle {G : Graph n} {outside : List (Fin n)}
    (C : Fin (d + 1) → Fin n) (hinj : Function.Injective C)
    (edges : ∀ i, G.Adj (C i) (C (cycleStep i 1))) (inC : ∀ i, C i ∈ outside)
    (maxlen : ∀ l a b, (P : G.SimplePath l a b) → (∀ i, P.vertex i ∈ outside) → l ≤ d) :
    ∀ i w, w ∈ outside → (∀ j, w ≠ C j) → ¬ G.Adj (C i) w := by
  intro i w hw fresh e
  let walk := G.path_along_cycle C hinj edges i (by omega : d < d + 1)
  let P := walk.reverse.snoc w (fun j he => fresh _ he.symm) e
  have all (j : Fin (d + 2)) : P.vertex j ∈ outside := by
    induction j using Fin.lastCases with
    | last => simpa only [P.last] using hw
    | cast j =>
      simp only [P, Graph.SimplePath.snoc, Fin.lastCases_castSucc]
      change C (cycleStep i j.rev.val) ∈ outside
      exact inC _
  have bound := maxlen _ _ _ P all
  omega

/-- A closed exterior set of at least two vertices must have two
attachments with distinct hosts and distinct rim vertices. -/
private theorem two_disjoint_rim_attachments {G : Graph n} (conn : G.IsTwoConnected)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle) (C : Fin m → Fin n)
    (hC : Function.Injective C) (size : 2 ≤ m)
    (fresh : ∀ i j, C i ≠ cycle j)
    (closed : ∀ i w, (∀ j, w ≠ cycle j) → (∀ j, w ≠ C j) → ¬ G.Adj (C i) w) :
    ∃ i j a b, i ≠ j ∧ a ≠ b ∧ G.Adj (C i) (cycle a) ∧ G.Adj (C j) (cycle b) := by
  classical
  let S (v : Fin n) := ∃ i, C i = v
  have hzero (a : Fin 10) : ¬ S (cycle a) := fun ⟨i, hi⟩ => fresh i a hi
  have exit (i : Fin m) (w : Fin n) (hw : ¬ S w) (edge : G.Adj (C i) w) :
      ∃ a, w = cycle a := by
    apply Classical.byContradiction
    intro h
    exact closed i w (fun j he => h ⟨j, he⟩) (fun j he => hw ⟨j, he.symm⟩) edge
  let start : Fin m := ⟨0, by omega⟩
  obtain ⟨i, a, edge⟩ : ∃ i a, G.Adj (C i) (cycle a) := by
    apply Classical.byContradiction
    intro h
    refine no_single_exit conn S (left := C start) (right := cycle 1) (removed := cycle 0)
      ⟨start, rfl⟩ (hzero 1) (fresh _ _) (fun e => (by decide : (1 : Fin 10) ≠ 0) (hinj e)) ?_
    rintro _ w ⟨i, rfl⟩ hw he
    obtain ⟨a, rfl⟩ := exit i w hw he
    exact False.elim (h ⟨i, a, he⟩)
  apply Classical.byContradiction
  intro none
  have shares (j : Fin m) (b : Fin 10) (e : G.Adj (C j) (cycle b)) : i = j ∨ a = b := by
    by_cases hi : i = j
    · exact Or.inl hi
    · exact Or.inr (Classical.byContradiction fun ha => none ⟨i, j, a, b, hi, ha, edge, e⟩)
  by_cases multiple : ∃ j, j ≠ i ∧ G.Adj (C j) (cycle a)
  · obtain ⟨j, hji, hej⟩ := multiple
    let b : Fin 10 := cycleStep a 1
    have hba : b ≠ a := (by decide : ∀ k : Fin 10, cycleStep k 1 ≠ k) a
    refine no_single_exit conn S (left := C i) (right := cycle b) (removed := cycle a)
      ⟨i, rfl⟩ (hzero b) (fresh _ _) (fun e => hba (hinj e)) ?_
    rintro _ w ⟨k, rfl⟩ hw he
    obtain ⟨b', rfl⟩ := exit k w hw he
    rcases shares k b' he with rfl | same
    · have same : a = b' :=
        Classical.byContradiction fun h => none ⟨j, i, a, b', hji, h, hej, he⟩
      exact congrArg cycle same.symm
    · exact congrArg cycle same.symm
  · let other (v : Fin n) := ∃ j, j ≠ i ∧ C j = v
    obtain ⟨j, _, available⟩ := choose_indices (n := m) (s := 1) [i] (by simp; omega)
    have hj : j 0 ≠ i := by simpa using available 0
    refine no_single_exit conn other (left := C (j 0)) (right := cycle a) (removed := C i)
      ⟨j 0, hj, rfl⟩ (fun ⟨k, _, h⟩ => fresh k a h) (fun h => hj (hC h))
      (fun h => fresh i a h.symm) ?_
    rintro _ w ⟨k, hki, rfl⟩ hw he
    by_cases part : S w
    · obtain ⟨s, rfl⟩ := part
      by_cases h : s = i
      · exact congrArg C h
      · exact False.elim (hw ⟨s, h, rfl⟩)
    · obtain ⟨b, rfl⟩ := exit k w part he
      have same : a = b := (shares k b he).resolve_left (fun h => hki h.symm)
      subst b
      exact False.elim (multiple ⟨k, hki, he⟩)

private theorem long_arc_in_exterior_cycle {m : Nat} (size : m = 6 ∨ m = 7)
    (i j : Fin m) (ne : i ≠ j) (notAntipodal : m = 6 → j ≠ cycleStep i 3) :
    ∃ l : Fin m, 4 ≤ l.val ∧ (cycleStep i l.val = j ∨ cycleStep j l.val = i) := by
  rcases size with rfl | rfl
  · have rule : ∀ i j : Fin 6, i ≠ j → j ≠ cycleStep i 3 →
        ∃ l : Fin 6, 4 ≤ l.val ∧ (cycleStep i l.val = j ∨ cycleStep j l.val = i) := by decide
    exact rule i j ne (notAntipodal rfl)
  · have rule : ∀ i j : Fin 7, i ≠ j →
        ∃ l : Fin 7, 4 ≤ l.val ∧ (cycleStep i l.val = j ∨ cycleStep j l.val = i) := by decide
    exact rule i j ne

private theorem same_contact_on_exterior_cycle {G : Graph n} {m : Nat} (size : m = 6 ∨ m = 7)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (rimEdges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    (C : Fin m → Fin n) (hC : Function.Injective C)
    (edges : ∀ i, G.Adj (C i) (C (cycleStep i 1))) (fresh : ∀ i j, C i ≠ cycle j)
    {i j : Fin m} (ne : i ≠ j) (notAntipodal : m = 6 → j ≠ cycleStep i 3)
    {a b : Fin 10} (ha : G.Adj (C i) (cycle a)) (hb : G.Adj (C j) (cycle b)) : a = b := by
  obtain ⟨l, long, direction⟩ := long_arc_in_exterior_cycle size i j ne notAntipodal
  have arc {i j : Fin m} {a b : Fin 10} (step : cycleStep i l.val = j)
      (ha : G.Adj (C i) (cycle a)) (hb : G.Adj (C j) (cycle b)) : a = b := by
    let P := (G.path_along_cycle C hC edges i l.isLt).reframe rfl (congrArg C step)
    exact same_rim_contact_of_long_exterior_path cycle hinj rimEdges avoid P long (fun k r => fresh _ r) ha hb
  exact direction.elim (fun h => arc h ha hb) (fun h => (arc h hb ha).symm)

private theorem no_closed_exterior_cycle_of_order_six_or_seven {G : Graph n}
    (conn : G.IsTwoConnected) (degree : ∀ x, 5 ≤ G.degreeIn (List.finRange n) x)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (rimEdges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    (size : m = 6 ∨ m = 7) (C : Fin m → Fin n) (hC : Function.Injective C)
    (edges : ∀ i, G.Adj (C i) (C (cycleStep i 1))) (fresh : ∀ i j, C i ≠ cycle j)
    (closed : ∀ i w, (∀ j, w ≠ cycle j) → (∀ j, w ≠ C j) → ¬ G.Adj (C i) w) : False := by
  classical
  have count : 2 ≤ m := by rcases size with h | h <;> omega
  obtain ⟨i, j, a, b, hij, hab, ha, hb⟩ := two_disjoint_rim_attachments conn cycle hinj C hC count fresh closed
  have antipodal : ¬ (m = 6 → j ≠ cycleStep i 3) := fun h =>
    hab (same_contact_on_exterior_cycle size cycle hinj rimEdges avoid C hC edges fresh hij h ha hb)
  have six : m = 6 := Classical.byContradiction (fun h => antipodal (fun h' => False.elim (h h')))
  subst m
  have hOpp : j = cycleStep i 3 := Classical.byContradiction (fun ne => antipodal (fun _ => ne))
  have back : cycleStep j 3 = i := by
    rw [hOpp, cycleStep_add]
    exact cycleStep_period i
  have noContact (k : Fin 6) (hki : k ≠ i) (hkj : k ≠ j) (c : Fin 10) :
      ¬ G.Adj (C k) (cycle c) := by
    intro he
    have eqA := same_contact_on_exterior_cycle (Or.inl (rfl : 6 = 6)) cycle hinj rimEdges avoid
      C hC edges fresh hki.symm (fun _ h => hkj (h.trans hOpp.symm)) ha he
    have eqB := same_contact_on_exterior_cycle (Or.inl (rfl : 6 = 6)) cycle hinj rimEdges avoid
      C hC edges fresh hkj.symm (fun _ h => hki (h.trans back)) hb he
    exact hab (eqA.trans eqB.symm)
  let ring := (List.finRange 6).map C
  have memRing (k : Fin 6) : C k ∈ ring := List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have nodupRing : ring.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp fun h e => h (hC e))
  have all_from (k : Fin 6) (hki : k ≠ i) (hkj : k ≠ j) (s : Fin 6) (ne : k ≠ s) :
      G.Adj (C k) (C s) := by
    have hn : ((List.finRange n).filter fun w => decide (G.Adj (C k) w)).Nodup :=
      (List.nodup_finRange _).filter _
    have sub : (List.finRange n).filter (fun w => decide (G.Adj (C k) w)) ⊆
        ring.filter (fun w => decide (G.Adj (C k) w)) := by
      intro w hw
      have he := of_decide_eq_true (List.mem_filter.mp hw).2
      apply List.mem_filter.mpr
      refine ⟨Classical.byContradiction (fun no => ?_), (List.mem_filter.mp hw).2⟩
      have nx : ∀ k, w ≠ C k := fun k he => no (he.symm ▸ memRing k)
      have ny : ∀ c, w ≠ cycle c := fun c eq => noContact k hki hkj c (eq ▸ he)
      exact closed k w ny nx he
    have lower := degree (C k)
    have count := hn.length_le_of_subset sub
    change 5 ≤ G.degreeIn (List.finRange n) (C k) at lower
    rw [Graph.degreeIn, List.countP_eq_length_filter] at lower
    have low : 5 ≤ G.degreeIn ring (C k) := by
      rw [Graph.degreeIn, List.countP_eq_length_filter]
      omega
    exact full_degree_on_list nodupRing (by simp [ring]) (memRing k) low (C s) (memRing s)
      (fun h => ne (hC h))
  obtain ⟨inner, hin, hfree⟩ := choose_indices (n := 6) (s := 3) [i, j] (by simp)
  have ni (s : Fin 3) : inner s ≠ i := (by simpa using hfree s : inner s ≠ i ∧ inner s ≠ j).1
  have nj (s : Fin 3) : inner s ≠ j := (by simpa using hfree s : inner s ≠ i ∧ inner s ≠ j).2
  let word : List (Fin 6) := [i, inner 0, inner 1, inner 2, j]
  have d01 : inner 0 ≠ inner 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (hin e)
  have d02 : inner 0 ≠ inner 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (hin e)
  have d12 : inner 1 ≠ inner 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (hin e)
  have nodup : word.Nodup := by
    simp [word, List.nodup_cons, hij, (ni 0).symm, (ni 1).symm, (ni 2).symm,
      nj 0, nj 1, nj 2, d01, d02, d12]
  let label : Fin 5 → Fin 6 := inList word
  let P : G.SimplePath 4 (C i) (C j) :=
    ⟨C ∘ label, hC.comp (inList_injective word nodup), rfl, rfl, fun s => by
      have cases : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
      rcases cases s with rfl | rfl | rfl | rfl
      · exact G.symmetric (all_from _ (ni 0) (nj 0) i (ni 0))
      · exact all_from _ (ni 0) (nj 0) _ d01
      · exact all_from _ (ni 1) (nj 1) _ d12
      · exact all_from _ (ni 2) (nj 2) j (nj 2)⟩
  exact hab (same_rim_contact_of_long_exterior_path cycle hinj rimEdges avoid P (by decide)
    (fun s => fresh (label s)) ha hb)

private def tailRotation (j k : Fin 7) : Fin 7 :=
  if k.val ≤ j.val then k else Fin.ofNat 7 (7 + j.val - k.val)

private theorem tail_rotation_check : ∀ j : Fin 7, 1 ≤ j.val → j.val ≤ 5 →
    tailRotation j 0 = 0 ∧ (tailRotation j 6).val = j.val + 1 ∧
    (∀ i k, tailRotation j i = tailRotation j k → i = k) ∧
    (∀ i : Fin 6,
      (∃ t : Fin 6,
        (tailRotation j i.castSucc = t.castSucc ∧ tailRotation j i.succ = t.succ) ∨
        (tailRotation j i.castSucc = t.succ ∧ tailRotation j i.succ = t.castSucc)) ∨
      (tailRotation j i.castSucc = j ∧ tailRotation j i.succ = 6)) := by decide

private theorem no_pendant_exterior_six_path {G : Graph n} (conn : G.IsTwoConnected)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (rimEdges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) (outside : List (Fin n)) (nodup : outside.Nodup)
    (size : outside.length ≤ 7) (fresh : ∀ x ∈ outside, ∀ j, x ≠ cycle j)
    (covers : ∀ x, (∀ j, x ≠ cycle j) → x ∈ outside)
    {a b : Fin n} (P : G.SimplePath 6 a b) (inP : ∀ i, P.vertex i ∈ outside)
    (maxlen : ∀ d u v, (Q : G.SimplePath d u v) → (∀ i, Q.vertex i ∈ outside) → d ≤ 6)
    (pendant : G.degreeIn outside a = 1) (degree : 5 ≤ G.degreeIn outside b)
    (contacts : 4 ≤ G.neighbourCountOn cycle a) : False := by
  classical
  let w := P.vertex 1
  have eaw : G.Adj a w := by
    have h := P.consecutive (0 : Fin 6)
    change G.Adj (P.vertex 0) w at h
    have first : P.vertex 0 = a := P.first
    rwa [first] at h
  have onlyNeighbour (x : Fin n) (hx : x ∈ outside) (e : G.Adj a x) : x = w := by
    apply Classical.byContradiction
    intro neq
    have h := G.degreeIn_le_of_subset (show [x, w].Nodup by simp [neq])
      (show [x, w] ⊆ outside from fun y h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hx
        · exact inP 1) a
    have both : G.degreeIn [x, w] a = 2 := by simp [Graph.degreeIn, e, eaw]
    omega
  have first : P.vertex 0 = a := P.first
  have last : P.vertex 6 = b := P.last
  let middle := ((List.finRange 7).filter fun i => decide (1 ≤ i.val ∧ i.val ≤ 5)).map P.vertex
  have fullEnd (i : Fin 7) (lo : 1 ≤ i.val) (hi : i.val ≤ 5) : G.Adj b (P.vertex i) := by
    have all : (outside.filter fun x => decide (G.Adj b x)) ⊆
        middle.filter (fun x => decide (G.Adj b x)) := by
      intro x hx
      obtain ⟨ho, he⟩ := List.mem_filter.mp hx
      have adj : G.Adj b x := of_decide_eq_true he
      obtain ⟨j, rfl⟩ := (P.mem_vertexList x).mp
        (endpoint_neighbours_on_path P inP maxlen x ho adj)
      have jn : j ≠ 0 := by
        intro h
        subst j
        rw [first] at adj
        have hbw : b = w := onlyNeighbour b (last ▸ inP 6) (G.symmetric adj)
        have impossible := congrArg Fin.val (P.injective (last.trans hbw))
        change 6 = 1 at impossible
        omega
      have jt : j ≠ 6 := by
        intro h
        subst j
        rw [last] at adj
        exact G.loopless b adj
      have jbound : 1 ≤ j.val ∧ j.val ≤ 5 := by
        have h0 : j.val ≠ 0 := fun h => jn (Fin.ext h)
        have h6 : j.val ≠ 6 := fun h => jt (Fin.ext h)
        have := j.isLt
        omega
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,
        List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true jbound⟩, rfl⟩, he⟩
    have nd : (outside.filter fun x => decide (G.Adj b x)).Nodup := nodup.filter _
    have count := nd.length_le_of_subset all
    have len : middle.length = 5 := by
      change (((List.finRange 7).filter fun i => decide (1 ≤ i.val ∧ i.val ≤ 5)).map P.vertex).length = 5
      rw [List.length_map]
      decide
    have full : (middle.countP fun x => decide (G.Adj b x)) = middle.length := by
      apply Nat.le_antisymm List.countP_le_length
      rw [List.countP_eq_length_filter]
      have low := degree
      rw [Graph.degreeIn, List.countP_eq_length_filter] at low
      omega
    exact of_decide_eq_true (List.countP_eq_length.mp full _
      (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ⟨lo, hi⟩⟩, rfl⟩))
  have unsupported (i : Fin 7) (hi : 2 ≤ i.val) (j : Fin 10) : ¬ G.Adj (P.vertex i) (cycle j) := by
    intro adj
    let pivot : Fin 7 := ⟨i.val - 1, by have := i.isLt; omega⟩
    obtain ⟨hfirst, hlast, inject, edges⟩ := tail_rotation_check pivot
      (by change 1 ≤ i.val - 1; omega) (by change i.val - 1 ≤ 5; have := i.isLt; omega)
    have finish : tailRotation pivot 6 = i := Fin.ext (by
      rw [hlast]
      change i.val - 1 + 1 = i.val
      omega)
    have extra : G.Adj (P.vertex pivot) (P.vertex 6) := by
      rw [last]
      exact G.symmetric (fullEnd pivot (by change 1 ≤ i.val - 1; omega)
        (by change i.val - 1 ≤ 5; have := i.isLt; omega))
    let Q : G.SimplePath 6 a (P.vertex i) :=
      ⟨P.vertex ∘ tailRotation pivot, P.injective.comp inject,
        (congrArg P.vertex hfirst).trans first, congrArg P.vertex finish, fun k => by
          change G.Adj (P.vertex (tailRotation pivot k.castSucc)) (P.vertex (tailRotation pivot k.succ))
          rcases edges k with ⟨t, h⟩ | ⟨h,h'⟩
          · rcases h with ⟨h,h'⟩ | ⟨h,h'⟩
            · rw [h,h']; exact P.consecutive t
            · rw [h,h']; exact G.symmetric (P.consecutive t)
          · rw [h,h']; exact extra⟩
    have one : G.neighbourCountOn cycle a ≤ 1 := G.neighbourCountOn_le_one cycle a (fun s t hs ht =>
      (same_rim_contact_of_long_exterior_path cycle hinj rimEdges avoid Q (by decide)
        (fun k => fresh _ (inP (tailRotation pivot k))) hs adj).trans
      (same_rim_contact_of_long_exterior_path cycle hinj rimEdges avoid Q (by decide)
        (fun k => fresh _ (inP (tailRotation pivot k))) ht adj).symm)
    omega
  have spanning (x : Fin n) (hx : x ∈ outside) : ∃ i, P.vertex i = x := by
    apply Classical.byContradiction
    intro h
    have hm : x ∉ P.vertexList := fun hmem => h ((P.mem_vertexList _).mp hmem)
    have sub : x :: P.vertexList ⊆ outside := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact hx
      · obtain ⟨i, rfl⟩ := (P.mem_vertexList _).mp hm
        exact inP i
    have card := (List.nodup_cons.mpr ⟨hm, P.vertexList_nodup⟩).length_le_of_subset sub
    simp only [Graph.SimplePath.vertexList, List.length_cons, List.length_map, List.length_finRange] at card
    omega
  let S (v : Fin n) := ∃ i : Fin 7, 2 ≤ i.val ∧ P.vertex i = v
  refine no_single_exit conn S (left := P.vertex 2) (right := cycle 0) (removed := w)
    ⟨2, by decide, rfl⟩ (fun ⟨i, _, h⟩ => fresh _ (inP i) 0 h)
    (fun h => (by decide : (2 : Fin 7) ≠ 1) (P.injective h)) (fun h => fresh _ (inP 1) 0 h.symm) ?_
  rintro _ x ⟨i, hi, rfl⟩ hx e
  have out : ∀ j, x ≠ cycle j := fun j he => unsupported i hi j (he ▸ e)
  obtain ⟨j, rfl⟩ := spanning x (covers x out)
  have low : j.val < 2 := Nat.lt_of_not_ge (fun h => hx ⟨j, h, rfl⟩)
  by_cases zero : j = 0
  · subst j
    rw [first] at e
    have same := onlyNeighbour _ (inP i) (G.symmetric e)
    have eq := congrArg Fin.val (P.injective same)
    change i.val = 1 at eq
    omega
  · have one : j = 1 := Fin.ext (by
      have h0 : j.val ≠ 0 := fun h => zero (Fin.ext h)
      change j.val = 1
      omega)
    subst j
    rfl

private theorem no_maximum_exterior_five_or_six_path {G : Graph n} (conn : G.IsTwoConnected)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    (outside : List (Fin n)) (nodup : outside.Nodup) (size : outside.length ≤ 7)
    (fresh : ∀ x ∈ outside, ∀ j, x ≠ cycle j) (covers : ∀ x, (∀ j, x ≠ cycle j) → x ∈ outside)
    (degree : ∀ x, 5 ≤ G.degreeIn (List.finRange n) x)
    (split : ∀ x, 5 ≤ G.degreeIn outside x + G.neighbourCountOn cycle x)
    {u v : Fin n} (P : G.SimplePath d u v) (hP : ∀ i, P.vertex i ∈ outside) (lo : 5 ≤ d) (hi : d ≤ 6)
    (maxlen : ∀ l a b, (Q : G.SimplePath l a b) → (∀ i, Q.vertex i ∈ outside) → l ≤ d) : False := by
  classical
  have endU := endpoint_degree_on_path nodup P.reverse (fun i => hP i.rev) maxlen
  have endV := endpoint_degree_on_path nodup P hP maxlen
  by_cases large : d < G.degreeIn outside u + G.degreeIn outside v
  · have cover : P.reverse.vertexList ⊆ P.vertexList := by
      intro a ha
      obtain ⟨i, he⟩ := (P.reverse.mem_vertexList a).mp ha
      exact (P.mem_vertexList a).mpr ⟨i.rev, he⟩
    have cap := G.degreeIn_le_of_subset P.reverse.vertexList_nodup cover u
    obtain ⟨C, hC, cyc, hmem⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P (by omega)
    have inC (i : Fin (d + 1)) : C i ∈ outside := by
      obtain ⟨j, hj⟩ := hmem i
      exact hj ▸ hP j
    have hclosed := closed_exterior_cycle C hC cyc inC maxlen
    have sizes : d + 1 = 6 ∨ d + 1 = 7 := by omega
    exact no_closed_exterior_cycle_of_order_six_or_seven conn degree cycle hinj edges avoid
      sizes C hC cyc (fun i => fresh _ (inC i)) (fun i w hw => hclosed i w (covers w hw))
  have positive {a b : Fin n} (P : G.SimplePath d a b) (hP : ∀ i, P.vertex i ∈ outside) :
      1 ≤ G.degreeIn outside b := by
    let pred : Fin d := ⟨d - 1, by omega⟩
    have he := P.consecutive pred
    have last : pred.succ = Fin.last d := Fin.ext (by change d - 1 + 1 = d; omega)
    rw [last, P.last] at he
    exact List.countP_pos_iff.mpr ⟨P.vertex pred.castSucc, hP _, decide_eq_true (G.symmetric he)⟩
  have pendant {a b : Fin n} (Q : G.SimplePath d a b) (hQ : ∀ i, Q.vertex i ∈ outside)
      (hb : G.neighbourCountOn cycle b = 0) (sum : G.degreeIn outside a + G.degreeIn outside b ≤ d) :
      False := by
    have bp : 5 ≤ G.degreeIn outside b := by have := split b; omega
    have ap := positive Q.reverse (fun i => hQ i.rev)
    have eq : d = 6 := by omega
    have pa : G.degreeIn outside a = 1 := by omega
    have ca : 4 ≤ G.neighbourCountOn cycle a := by have := split a; omega
    subst d
    exact no_pendant_exterior_six_path conn cycle hinj edges avoid outside nodup size fresh covers
      Q hQ maxlen pa bp ca
  by_cases hU : G.neighbourCountOn cycle u = 0
  · exact pendant P.reverse (fun i => hP i.rev) hU (by omega)
  by_cases hV : G.neighbourCountOn cycle v = 0
  · exact pendant P hP hV (by omega)
  obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle u [] (by simp; omega)
  obtain ⟨b, hb, _⟩ := G.exists_neighbourOn_avoiding cycle v [] (by simp; omega)
  have eq (i j : Fin 10) (hi : G.Adj u (cycle i)) (hj : G.Adj v (cycle j)) : i = j :=
    same_rim_contact_of_long_exterior_path cycle hinj edges avoid P (by omega)
      (fun i => fresh _ (hP i)) hi hj
  have countU := G.neighbourCountOn_le_one cycle u
    (fun i j hi hj => (eq i b hi hb).trans (eq j b hj hb).symm)
  have countV := G.neighbourCountOn_le_one cycle v
    (fun i j hi hj => (eq a i ha hi).symm.trans (eq a j ha hj))
  have du := split u
  have dv := split v
  omega

/-- The vertices outside a 10-cycle in the dense, 2-connected core
form an independent set. -/
theorem ten_cycle_exterior_independent {G : Graph n} (lo : 15 ≤ n) (hi : n ≤ 17)
    (dense : 4 * n ≤ G.edgeCount) (minDegree : ∀ v, 5 ≤ G.degreeIn (List.finRange n) v)
    (conn : G.IsTwoConnected)
    (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11)
    {x y : Fin n} (hx : ∀ i, x ≠ cycle i) (hy : ∀ i, y ≠ cycle i) :
    ¬ G.Adj x y := by
  classical
  intro edge
  obtain ⟨outside, nodup, fresh, all, partition, hsize⟩ := Graph.partition_around cycle hinj
  let eligible (d : Nat) := ∃ u v, ∃ P : G.SimplePath d u v, ∀ i, P.vertex i ∈ outside
  have witness : eligible 1 := by
    let Q := Graph.SimplePath.one edge
    refine ⟨x, y, Q, fun i => ?_⟩
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with rfl | rfl
    · exact all x hx
    · exact all y hy
  obtain ⟨d, ⟨u, v, P, hP⟩, longest⟩ := exists_maximal_nat_of_bound eligible n ⟨1, witness⟩ (by
    rintro q ⟨a, b, Q, _⟩
    have order := (⟨q + 1, Q.vertex, Q.injective⟩ : VertexSubset n).order_le
    change q + 1 ≤ n at order
    omega)
  have positive : 0 < d := longest 1 witness
  have maxlen l a b (Q : G.SimplePath l a b) (hQ : ∀ i, Q.vertex i ∈ outside) : l ≤ d :=
    longest l ⟨a, b, Q, hQ⟩
  have split (a : Fin n) : 5 ≤ G.degreeIn outside a + G.neighbourCountOn cycle a := by
    have count := partition.countP_eq (fun x => decide (G.Adj a x))
    change G.degreeIn (List.finRange n) a =
      G.degreeIn (outside ++ (List.finRange 10).map cycle) a at count
    have lower := minDegree a
    rwa [count, G.degreeIn_append, G.cycle_degree_eq_contacts] at lower
  have dcap : d ≤ 6 := by
    have subset : P.vertexList ⊆ outside := by
      intro x hx
      obtain ⟨i, rfl⟩ := (P.mem_vertexList x).mp hx
      exact hP i
    have size := P.vertexList_nodup.length_le_of_subset subset
    simp only [Graph.SimplePath.vertexList, List.length_map, List.length_finRange] at size
    omega
  by_cases large : 5 ≤ d
  · exact no_maximum_exterior_five_or_six_path conn cycle hinj edges avoid outside nodup (by omega)
      fresh all minDegree split P hP large dcap maxlen
  by_cases four : d = 4
  · subst d
    exact False.elim (no_maximum_exterior_four_path conn cycle hinj edges avoid outside nodup
      fresh all split P hP maxlen)
  have hv := endpoint_degree_on_path nodup P hP maxlen
  have hu := endpoint_degree_on_path nodup P.reverse (fun i => hP i.rev) maxlen
  have uv : 5 - d ≤ G.neighbourCountOn cycle u := by have := split u; omega
  have vv : 5 - d ≤ G.neighbourCountOn cycle v := by have := split v; omega
  by_cases short : d ≤ 2
  · exact False.elim (two_rich_ends_of_short_path_impossible cycle hinj edges avoid P positive short
      (fun i => fresh _ (hP i)) uv vv)
  have exactly : d = 3 := by omega
  subst d
  have twoU : 2 ≤ G.neighbourCountOn cycle u := uv
  have twoV : 2 ≤ G.neighbourCountOn cycle v := vv
  obtain ⟨a, ha, _⟩ := G.exists_neighbourOn_avoiding cycle u [] (by simp; omega)
  let b := cycleStep a 5
  have coverV (j : Fin 10) (hj : G.Adj v (cycle j)) : j = a ∨ j = b :=
    opposite_of_three_path cycle hinj edges avoid P (fun i => fresh _ (hP i)) ha hj
  have profileV := exact_two_contacts cycle v a b twoV coverV
  have coverU (j : Fin 10) (hj : G.Adj u (cycle j)) : j = a ∨ j = b :=
    opposite_of_three_path cycle hinj edges avoid P.reverse
      (fun i => fresh _ (hP i.rev)) ((profileV a).mpr (Or.inl rfl)) hj
  have lowU : 3 ≤ G.degreeIn P.reverse.vertexList u := by
    have contact := two_contacts_bound cycle u a b coverU
    have := split u
    omega
  have lowV : 3 ≤ G.degreeIn P.vertexList v := by
    have contact := two_contacts_bound cycle v a b coverV
    have := split v
    omega
  let K := P.vertex
  have inK (i : Fin 4) : K i ∈ P.vertexList := (P.mem_vertexList _).mpr ⟨i, rfl⟩
  have revK (i : Fin 4) : K i ∈ P.reverse.vertexList := by
    apply (P.reverse.mem_vertexList _).mpr
    exact ⟨i.rev, by simp [Graph.SimplePath.reverse, K]⟩
  have uEq : K 0 = u := P.first
  have vEq : K 3 = v := P.last
  have firstEdges (j : Fin 4) (hj : j ≠ 0) : G.Adj (K 0) (K j) := by
    rw [uEq]
    have inside : u ∈ P.reverse.vertexList :=
      (P.reverse.mem_vertexList u).mpr ⟨Fin.last 3, P.reverse.last⟩
    exact full_degree_on_path P.reverse inside lowU _ (revK j)
      (fun e => hj (P.injective (e.symm.trans uEq.symm)))
  have lastEdges (j : Fin 4) (hj : j ≠ 3) : G.Adj (K 3) (K j) := by
    rw [vEq]
    have inside : v ∈ P.vertexList := (P.mem_vertexList v).mpr ⟨Fin.last 3, P.last⟩
    exact full_degree_on_path P inside lowV _ (inK j)
      (fun e => hj (P.injective (e.symm.trans vEq.symm)))
  have middle : G.Adj (K 1) (K 2) := P.consecutive 1
  have complete (i j : Fin 4) (hn : i ≠ j) : G.Adj (K i) (K j) := by
    have cases : ∀ i j : Fin 4, i ≠ j → i = 0 ∨ j = 0 ∨ i = 3 ∨ j = 3 ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide
    rcases cases i j hn with rfl | rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact firstEdges j (fun e => hn e.symm)
    · exact G.symmetric (firstEdges i hn)
    · exact lastEdges j (fun e => hn e.symm)
    · exact G.symmetric (lastEdges i hn)
    · exact middle
    · exact G.symmetric middle
  have pathK (i j : Fin 4) (hn : i ≠ j) :
      ∃ Q : G.SimplePath 3 (K i) (K j), ∀ s, ∃ k, Q.vertex s = K k :=
    G.clique_paths K P.injective complete i j hn (by decide) (by decide)
  have chooseStart (j : Fin 4) : ∃ i : Fin 4, i ≠ j := by
    by_cases h : j = 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, fun e => h e.symm⟩
  have outsideOfPath {i j : Fin 4} (Q : G.SimplePath 3 (K i) (K j))
      (inQ : ∀ s, ∃ k, Q.vertex s = K k) (s : Fin 4) : Q.vertex s ∈ outside := by
    obtain ⟨k, hk⟩ := inQ s
    exact hk.symm ▸ hP k
  have onlyPair (i : Fin 4) (j : Fin 10) : G.Adj (K i) (cycle j) ↔ j = a ∨ j = b := by
    by_cases zero : i = 0
    · subst i
      rw [uEq]
      exact exact_two_contacts cycle u a b twoU coverU j
    · obtain ⟨Q, hQ⟩ := pathK 0 i (fun e => zero e.symm)
      have cap := (endpoint_degree_on_path nodup Q (outsideOfPath Q hQ) maxlen).1
      have upper := (endpoint_degree_on_path nodup Q (outsideOfPath Q hQ) maxlen).2
      have low : 2 ≤ G.neighbourCountOn cycle (K i) := by have := split (K i); omega
      have cover (l : Fin 10) (hl : G.Adj (K i) (cycle l)) : l = a ∨ l = b :=
        opposite_of_three_path cycle hinj edges avoid Q
          (fun s => fresh _ (outsideOfPath Q hQ s)) (by simpa only [uEq] using ha) hl
      exact exact_two_contacts cycle (K i) a b low cover j
  let rotated (j : Fin 10) := cycle (cycleStep a j.val)
  have hinjR : Function.Injective rotated := hinj.comp (cycleRotation_injective a)
  have edgeR (j : Fin 10) : G.Adj (rotated j) (rotated (cycleStep j 1)) := by
    change G.Adj (cycle (cycleStep a j.val)) (cycle (cycleStep a (cycleStep j 1).val))
    have step : ∀ a j : Fin 10, cycleStep a (cycleStep j 1).val = cycleStep (cycleStep a j.val) 1 :=
      by decide
    rw [step a j]
    exact edges _
  have contacts (i : Fin 4) (j : Fin 10) : G.Adj (K i) (rotated j) ↔ j = 0 ∨ j = 5 := by
    have h₀ : cycleStep a 0 = a := Fin.ext (by simp [cycleStep, Nat.mod_eq_of_lt a.isLt])
    have eqZero : cycleStep a j.val = a ↔ j = 0 :=
      ⟨fun h => cycleRotation_injective a (h.trans h₀.symm),
        fun h => h.symm ▸ h₀⟩
    have eqFive : cycleStep a j.val = b ↔ j = 5 :=
      ⟨fun h => cycleRotation_injective a (show cycleStep a j.val = cycleStep a (5 : Fin 10).val from h),
        fun h => congrArg (fun j : Fin 10 => cycleStep a j.val) h⟩
    change G.Adj (K i) (cycle (cycleStep a j.val)) ↔ _
    rw [onlyPair, eqZero, eqFive]
  have hfK (w : Fin n) (hw : ∀ j, w ≠ rotated j) : ∀ j, w ≠ cycle j := by
    intro j h
    let k := cycleStep j (10 - a.val)
    have eq : cycleStep a k.val = j := by
      have all : ∀ a j : Fin 10, cycleStep a (cycleStep j (10 - a.val)).val = j := by decide
      exact all a j
    exact hw k (h.trans (congrArg cycle eq).symm)
  apply False.elim (isolated_antipodal_K4_impossible lo hi dense rotated hinjR edgeR avoid
    K P.injective complete (fun i j => fresh _ (hP i) _) contacts ?_)
  intro i w hw hne hwEdge
  obtain ⟨start, hs⟩ := chooseStart i
  obtain ⟨Q, hQ⟩ := pathK start i hs
  let lifted := Q.snoc w (fun s eq => by
    obtain ⟨k, hk⟩ := hQ s
    exact hne k (eq.symm.trans hk)) hwEdge
  have hall (s : Fin 5) : lifted.vertex s ∈ outside := by
    induction s using Fin.lastCases with
    | last => simpa only [lifted.last] using all w (hfK w hw)
    | cast s => simpa only [lifted, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using outsideOfPath Q hQ s
  exact Nat.not_le_of_gt (by decide : 3 < 4) (maxlen _ _ _ lifted hall)

private def rimModel (rim : Fin 10 → Fin 10 → Bool)
    (parity : Fin k → Bool) : Fin (10 + k) → Fin (10 + k) → Bool :=
  Fin.addCases
    (fun i => Fin.addCases (rim i) (fun x => decide (i.val % 2 = (parity x).toNat)))
    (fun x => Fin.addCases (fun i => decide (i.val % 2 = (parity x).toNat)) (fun _ => false))

private def checksRimCycle (edge : Fin m → Fin m → Bool) (word : List (Fin m)) : Bool :=
  decide (11 ≤ word.length) && decide word.Nodup &&
    (List.finRange word.length).all fun i =>
      match word[i.val]?, word[(cycleStep i 1).val]? with
      | some a, some b => edge a b
      | _, _ => false

private theorem injective_addCases {left : Fin a → α} {right : Fin b → α}
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hdisj : ∀ x i, right x ≠ left i) : Function.Injective (Fin.addCases left right) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · exact congrArg (Fin.castAdd b) (hl (by simpa using h))
  · exact False.elim (hdisj _ _ (by simpa [Fin.addCases_right] using h.symm))
  · exact False.elim (hdisj _ _ (by simpa [Fin.addCases_right] using h))
  · exact congrArg (Fin.natAdd a) (hr (by simpa [Fin.addCases_right] using h))

private theorem long_cycle_of_rim_model {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle) (outer : Fin k → Fin n) (ho : Function.Injective outer)
    (hdisj : ∀ x i, outer x ≠ cycle i) (r : Fin 10 → Fin 10 → Bool) (p : Fin k → Bool)
    (hr : ∀ i j, r i j = true → G.Adj (cycle i) (cycle j))
    (ha : ∀ x i, i.val % 2 = (p x).toNat → G.Adj (outer x) (cycle i))
    (word : List (Fin (10 + k))) (h : checksRimCycle (rimModel r p) word = true) :
    G.HasCycleAtLeast 11 := by
  let vertices : Fin (10 + k) → Fin n := Fin.addCases cycle outer
  have inject : Function.Injective vertices := injective_addCases hinj ho hdisj
  have lift (i j : Fin (10 + k)) (he : rimModel r p i j = true) :
      G.Adj (vertices i) (vertices j) := by
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simpa only [vertices, Fin.addCases_left] using hr _ _ (by simpa [rimModel] using he)
    · simpa only [vertices, Fin.addCases_left, Fin.addCases_right] using G.symmetric
        (ha _ _ (by simpa [rimModel, Fin.addCases_right] using he))
    · simpa only [vertices, Fin.addCases_left, Fin.addCases_right] using
        ha _ _ (by simpa [rimModel, Fin.addCases_right] using he)
    · simp [rimModel, Fin.addCases_right] at he
  simp only [checksRimCycle, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hw⟩, hE⟩ := h
  let idx (i : Fin word.length) := word[i.val]
  have hidx : Function.Injective idx := fun _ _ he => Fin.ext (hw.eq_of_getElem_eq _ _ he)
  refine ⟨word.length, hl, vertices ∘ idx, inject.comp hidx, fun i => lift _ _ ?_⟩
  have hp := List.all_eq_true.mp hE i (List.mem_finRange i)
  simpa only [idx, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem (cycleStep i 1).isLt] using hp

private theorem lift_rim_edge {G : Graph n} (cycle : Fin 10 → Fin n)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) {i j : Fin 10}
    (e : hasRimEdge i j) : G.Adj (cycle i) (cycle j) := by
  rcases e with e | e
  · exact e ▸ edges i
  · exact e ▸ G.symmetric (edges j)

private theorem mixed_rim_parities_make_long_cycle {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    {x y : Fin n} (ne : x ≠ y) (hx : ∀ i, x ≠ cycle i) (hy : ∀ i, y ≠ cycle i)
    (even : ∀ i, i.val % 2 = 0 → G.Adj x (cycle i))
    (odd : ∀ i, i.val % 2 = 1 → G.Adj y (cycle i)) : G.HasCycleAtLeast 11 := by
  let outside : Fin 2 → Fin n := Fin.lastCases y (fun _ : Fin 1 => x)
  let parity (i : Fin 2) := decide (i = 1)
  have injective : Function.Injective outside :=
    injective_lastCases y (fun i j _ => Subsingleton.elim i j) (fun _ => ne)
  refine long_cycle_of_rim_model cycle hinj outside injective ?_ (fun i j => decide (hasRimEdge i j))
    parity (fun _ _ e => lift_rim_edge cycle edges (of_decide_eq_true e)) ?_
    [0, 10, 2, 1, 11, 3, 4, 5, 6, 7, 8, 9] (by decide)
  · intro i j
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with rfl | rfl
    · exact hx j
    · exact hy j
  · intro i j h
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with rfl | rfl
    · exact even j h
    · exact odd j h

private def parityChordWord (a b : Fin 10) : List (Fin 11) :=
  let gap := rimGap a b
  let label (t : Nat) := (cycleStep a t).castSucc
  [a.castSucc] ++ (List.range gap).map (fun i => label (gap - i)) ++ [10] ++
    (List.range (9 - gap)).map (fun i => label (gap + 1 + i))

private def rimWithChord (a b i j : Fin 10) : Bool :=
  decide (hasRimEdge i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a))

set_option maxRecDepth 4096 in
private theorem parity_chord_check : ∀ (p : Bool) (a b : Fin 10), a ≠ b →
    a.val % 2 ≠ p.toNat → b.val % 2 ≠ p.toNat →
    checksRimCycle (rimModel (rimWithChord a b) (fun _ : Fin 1 => p)) (parityChordWord a b) = true := by
  decide

private theorem opposite_rim_parity_is_independent {G : Graph n} (cycle : Fin 10 → Fin n)
    (hinj : Function.Injective cycle) (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (avoid : ¬ G.HasCycleAtLeast 11) {x : Fin n} (fresh : ∀ i, x ≠ cycle i)
    (p : Bool) (contacts : ∀ i, i.val % 2 = p.toNat → G.Adj x (cycle i))
    (a b : Fin 10) (ha : a.val % 2 ≠ p.toNat) (hb : b.val % 2 ≠ p.toNat) :
    ¬ G.Adj (cycle a) (cycle b) := by
  intro chord
  have ne : a ≠ b := fun he => G.loopless _ (he ▸ chord)
  apply avoid
  refine long_cycle_of_rim_model cycle hinj (fun _ : Fin 1 => x)
    (fun i j _ => Subsingleton.elim i j) (fun _ => fresh) (rimWithChord a b) (fun _ => p)
    ?_ (fun _ => contacts) _ (parity_chord_check p a b ne ha hb)
  intro i j e
  rcases (of_decide_eq_true e : hasRimEdge i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)) with
    h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact lift_rim_edge cycle edges h
  · exact chord
  · exact G.symmetric chord

/-- Five of the rim vertices meet every edge of the dense core. -/
theorem dense_core_five_vertex_cover {G : Graph n} (lo : 15 ≤ n) (hi : n ≤ 17)
    (dense : 4 * n ≤ G.edgeCount) (degree : ∀ v, 5 ≤ G.degreeIn (List.finRange n) v)
    (conn : G.IsTwoConnected) (cycle : Fin 10 → Fin n) (hinj : Function.Injective cycle)
    (edges : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) (avoid : ¬ G.HasCycleAtLeast 11) :
    ∃ cover : List (Fin n), cover.Nodup ∧ cover.length = 5 ∧
      ∀ u v, u ∉ cover → v ∉ cover → ¬ G.Adj u v := by
  classical
  obtain ⟨outside, _, fresh, all, partition, hs⟩ := Graph.partition_around cycle hinj
  have independent {u v : Fin n} (hu : ∀ i, u ≠ cycle i) (hv : ∀ i, v ≠ cycle i) : ¬ G.Adj u v :=
    ten_cycle_exterior_independent lo hi dense degree conn cycle hinj edges avoid hu hv
  have five (v : Fin n) (hv : ∀ i, v ≠ cycle i) : 5 ≤ G.neighbourCountOn cycle v := by
    have hzero : G.degreeIn outside v = 0 := by
      unfold Graph.degreeIn
      exact List.countP_eq_zero.mpr (fun u hu e => independent hv (fresh u hu) (of_decide_eq_true e))
    have count := partition.countP_eq (fun x => decide (G.Adj v x))
    change G.degreeIn (List.finRange n) v =
      G.degreeIn (outside ++ (List.finRange 10).map cycle) v at count
    have lower := degree v
    rwa [count, G.degreeIn_append, hzero, Nat.zero_add, G.cycle_degree_eq_contacts] at lower
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil outside (by intro h; simp [h] at hs; omega)
  have hx' := fresh x hx
  obtain ⟨p, attached⟩ := five_rim_contacts_form_parity cycle hinj edges avoid hx' (five x hx')
  have sameParity (v : Fin n) (hv : ∀ i, v ≠ cycle i) :
      ∀ i, G.Adj v (cycle i) ↔ i.val % 2 = p.toNat := by
    by_cases e : x = v
    · simpa only [← e] using attached
    obtain ⟨q, other⟩ := five_rim_contacts_form_parity cycle hinj edges avoid hv (five v hv)
    have same : p = q := by
      cases p <;> cases q
      · rfl
      · exact False.elim (avoid (mixed_rim_parities_make_long_cycle cycle hinj edges e hx' hv
          (fun i h => (attached i).mpr h) (fun i h => (other i).mpr h)))
      · exact False.elim (avoid (mixed_rim_parities_make_long_cycle cycle hinj edges (fun h => e h.symm) hv hx'
          (fun i h => (other i).mpr h) (fun i h => (attached i).mpr h)))
      · rfl
    rw [same]
    exact other
  let labels (i : Fin 5) : Fin 10 := ⟨2 * i.val + p.toNat, by
    have hp : p.toNat ≤ 1 := by cases p <;> decide
    have := i.isLt
    omega⟩
  have pinj : Function.Injective labels := by
    intro i j h
    have h := congrArg Fin.val h
    change 2 * i.val + p.toNat = 2 * j.val + p.toNat at h
    exact Fin.ext (by omega)
  let A := (List.finRange 5).map (cycle ∘ labels)
  have notCovered (i : Fin 10) (h : cycle i ∉ A) : i.val % 2 ≠ p.toNat := by
    intro he
    let j : Fin 5 := ⟨i.val / 2, by have := i.isLt; omega⟩
    have eq : labels j = i := Fin.ext (by change 2 * (i.val / 2) + p.toNat = i.val; omega)
    exact h (List.mem_map.mpr ⟨j, List.mem_finRange j, congrArg cycle eq⟩)
  refine ⟨A, List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h e => h (pinj (hinj e))),
    by simp [A], fun u v hu hv => ?_⟩
  by_cases ru : ∃ i, cycle i = u <;> by_cases rv : ∃ i, cycle i = v
  · obtain ⟨a, rfl⟩ := ru
    obtain ⟨b, rfl⟩ := rv
    exact opposite_rim_parity_is_independent cycle hinj edges avoid hx' p
      (fun i h => (attached i).mpr h) a b (notCovered a hu) (notCovered b hv)
  · obtain ⟨a, rfl⟩ := ru
    intro h
    exact notCovered a hu ((sameParity v (fun i he => rv ⟨i, he.symm⟩) a).mp (G.symmetric h))
  · obtain ⟨b, rfl⟩ := rv
    intro h
    exact notCovered b hv ((sameParity u (fun i he => ru ⟨i, he.symm⟩) b).mp h)
  · exact independent (fun i he => ru ⟨i, he.symm⟩) (fun i he => rv ⟨i, he.symm⟩)

private theorem partition_by_cover (cover : List (Fin n)) (nd : cover.Nodup) :
    let stable := (List.finRange n).filter (fun x => !cover.contains x)
    (List.finRange n).Perm (stable ++ cover) := by
  classical
  let stable := (List.finRange n).filter (fun x => !cover.contains x)
  have mem (x : Fin n) : x ∈ stable ↔ x ∉ cover := by simp [stable]
  have nodup : (stable ++ cover).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_finRange _).filter _, nd, fun x hx y hy he => (mem x).mp hx (he.symm ▸ hy)⟩
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nodup).mpr (fun x => ?_)
  constructor
  · intro _
    by_cases hx : x ∈ cover
    · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ ((mem x).mpr hx)
  · exact fun _ => List.mem_finRange x

private theorem edge_count_le_of_five_cover (G : Graph 15) (cover : List (Fin 15))
    (nd : cover.Nodup) (five : cover.length = 5)
    (stable : ∀ x y, x ∉ cover → y ∉ cover → ¬ G.Adj x y) :
    G.edgeCount ≤ 60 := by
  classical
  let I := (List.finRange 15).filter (fun x => !cover.contains x)
  have mem (x : Fin 15) : x ∈ I ↔ x ∉ cover := by simp [I]
  have partition : (List.finRange 15).Perm (I ++ cover) := partition_by_cover cover nd
  have len := partition.length_eq
  simp only [List.length_finRange, List.length_append, five] at len
  have zero (xs : List (Fin 15)) (sub : xs ⊆ I) : G.edgeCountIn xs = 0 := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have degree : G.degreeIn rest x = 0 := by
        unfold Graph.degreeIn
        apply List.countP_eq_zero.mpr
        intro y hy h
        exact stable x y ((mem x).mp (sub (by simp)))
          ((mem y).mp (sub (List.mem_cons_of_mem _ hy))) (of_decide_eq_true h)
      simp [Graph.edgeCountIn, degree, ih (fun y hy => sub (List.mem_cons_of_mem _ hy))]
  have rest := short_list_edge_budget (G := G) cover 4 (by omega)
  have joins := sum_map_le_constant I (G.degreeIn cover) 5 (fun x _ => by
    unfold Graph.degreeIn
    rw [← five]
    exact List.countP_le_length)
  have count := G.edgeCountIn_perm partition
  rw [G.edgeCountIn_finRange, G.edgeCountIn_append I cover, zero I (fun _ h => h)] at count
  rw [five] at rest
  change G.edgeCountIn cover ≤ 10 at rest
  omega

private theorem split_edges_complete_at_60 {G : Graph 15} (cover : List (Fin 15))
    (nd : cover.Nodup) (five : cover.length = 5)
    (stable : ∀ x y, x ∉ cover → y ∉ cover → ¬ G.Adj x y)
    (dense : 60 ≤ G.edgeCount) :
    ∀ x y, x ∈ cover → y ∉ cover → G.Adj x y := by
  classical
  let J : Graph 15 :=
    { Adj := fun x y => x ≠ y ∧ (x ∈ cover ∨ y ∈ cover)
      symmetric := fun ⟨ne, h⟩ => ⟨ne.symm, h.symm⟩
      loopless := fun _ h => h.1 rfl }
  have sub : ∀ x y, G.Adj x y → J.Adj x y := by
    intro x y he
    refine ⟨fun h => G.loopless _ (h ▸ he), ?_⟩
    by_cases h : x ∈ cover
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction (fun hy => stable x y h hy he))
  have cap := edge_count_le_of_five_cover J cover nd five
    (fun x y hx hy he => he.2.elim hx hy)
  intro x y hx hy
  apply Classical.byContradiction
  intro missing
  have ne : x ≠ y := fun h => hy (h ▸ hx)
  have lt := Graph.edgeCount_lt_of_proper_edge_subset sub missing (show J.Adj x y from ⟨ne, Or.inl hx⟩)
  omega

private theorem paths_to_large_side {G : Graph n} (A : Fin 5 → Fin n) (B : Fin 10 → Fin n)
    (injA : Function.Injective A) (injB : Function.Injective B) (disj : ∀ i j, A i ≠ B j)
    (cross : ∀ i j, G.Adj (A i) (B j))
    (covers : ∀ x, (∃ i, A i = x) ∨ (∃ j, B j = x))
    (u : Fin 10) (v : Fin n) (ne : v ≠ B u) :
    ∃ d, 9 ≤ d ∧ Nonempty (G.SimplePath d v (B u)) := by
  rcases covers v with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨P, _⟩ := nine_path_of_cut A B (by decide) (by decide) injA injB disj 0
      (fun i j _ => cross i j) ⟨0, 1, by decide, cross 0 0, cross 1 0⟩ i u
    exact ⟨9, by decide, ⟨P⟩⟩
  · have diff : j ≠ u := fun h => ne (congrArg B h)
    let complete : Graph 10 :=
      { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
    obtain ⟨order, _⟩ := complete.clique_paths (length := 5) id
      (fun _ _ h => h) (fun _ _ h => h) j u diff (by decide) (by decide)
    let P := G.alternatingPath (B ∘ order.vertex) A
      (injB.comp order.injective) injA (fun i k => (disj k (order.vertex i)).symm)
      (fun i => G.symmetric (cross i (order.vertex i.castSucc)))
      (fun i => cross i (order.vertex i.succ))
    exact ⟨10, by decide, ⟨P.reframe (congrArg B order.first) (congrArg B order.last)⟩⟩

private theorem fresh_vertex_avoids_large_side {G : Graph n} (conn : G.IsTwoConnected)
    (avoid : ¬ G.HasCycleAtLeast 11) (f : Fin m → Fin n) (hf : Function.Injective f)
    {u : Fin m} (paths : ∀ v, v ≠ u →
      ∃ d, 9 ≤ d ∧ Nonempty ((G.induced f).SimplePath d v u))
    {x : Fin n} (outside : ∀ i, x ≠ f i) (large : 2 ≤ m) : ¬ G.Adj (f u) x := by
  classical
  intro he
  let S (v : Fin n) := ∃ i, f i = v
  obtain ⟨z, _, hz⟩ := choose_indices (n := m) (s := 1) [u] (by simp; omega)
  have hzu : z 0 ≠ u := by simpa using hz 0
  obtain ⟨l, _, Q, ⟨v, rfl⟩, hv, fresh⟩ :=
    G.path_to_set_avoiding conn S (outside u) (fun h => hzu (hf h)) ⟨z 0, rfl⟩
  have vu : v ≠ u := fun h => hv (Fin.last l) (Q.last.trans (congrArg f h))
  have positive : 0 < l := by
    apply Nat.pos_of_ne_zero
    intro h
    have eq : (0 : Fin (l + 1)) = Fin.last l := Fin.ext (by simp [h])
    exact outside v (Q.first.symm.trans ((congrArg Q.vertex eq).trans Q.last))
  let pred : Fin l := ⟨l - 1, by omega⟩
  let cut := (Q.segment 0 pred.castSucc (Nat.zero_le _)).reframe Q.first rfl
  have tail := Q.consecutive pred
  have last : pred.succ = Fin.last l := Fin.ext (by change l - 1 + 1 = l; omega)
  rw [last, Q.last] at tail
  have outsideCut (i : Fin (l - 1 + 1)) (j : Fin m) : cut.vertex i ≠ f j := by
    intro h
    have idx : i.val < l := by have := i.isLt; omega
    have eq : cut.vertex i = Q.vertex ⟨i.val, by omega⟩ := by
      simp [cut, Graph.SimplePath.reframe, Graph.SimplePath.segment]
    exact fresh ⟨i.val, by omega⟩ idx ⟨j, h.symm.trans eq⟩
  obtain ⟨ear, earOutside⟩ := G.attach_exterior_path f hf (fun h => vu h.symm) cut outsideCut he tail
  obtain ⟨d, long, ⟨P⟩⟩ := paths v vu
  let core := P.liftInduced f hf
  obtain ⟨C, injective, edges⟩ := G.cycle_of_two_paths ear core (by omega) (by omega) (fun i j hi hj => by
    intro eq
    by_cases zero : i.val = 0
    · have iz : i = 0 := Fin.ext zero
      have first : ear.vertex i = f u := by rw [iz]; exact ear.first
      have e := congrArg Fin.val (core.injective (eq.symm.trans (first.trans core.last.symm)))
      change j.val = d at e
      omega
    · exact earOutside i (by omega) hi (P.vertex j) eq)
  exact avoid ⟨l - 1 + 2 + d, by omega, C, injective, edges⟩

private theorem stable_of_split_order15 {G : Graph 17} (conn : G.IsTwoConnected)
    (avoid : ¬ G.HasCycleAtLeast 11) (f : Fin 15 → Fin 17) (hf : Function.Injective f)
    (cover : List (Fin 15)) (nd : cover.Nodup) (five : cover.length = 5)
    (independent : ∀ u v, u ∉ cover → v ∉ cover → ¬ (G.induced f).Adj u v)
    (dense : 60 ≤ (G.induced f).edgeCount) : G.HasIndependentSet 11 := by
  classical
  let H := G.induced f
  let I := (List.finRange 15).filter (fun x => !cover.contains x)
  have inI (x : Fin 15) : x ∈ I ↔ x ∉ cover := by simp [I]
  have nodup : I.Nodup := (List.nodup_finRange _).filter _
  have len := (partition_by_cover cover nd).length_eq
  change (List.finRange 15).length = (I ++ cover).length at len
  simp only [List.length_finRange, List.length_append, five] at len
  have ten : I.length = 10 := by omega
  let A (i : Fin 5) := cover[i.val]'(by rw [five]; exact i.isLt)
  let B (j : Fin 10) := I[j.val]'(by rw [ten]; exact j.isLt)
  have injA : Function.Injective A := fun _ _ h => Fin.ext (nd.eq_of_getElem_eq _ _ h)
  have injB : Function.Injective B := fun _ _ h => Fin.ext (nodup.eq_of_getElem_eq _ _ h)
  have memA (i : Fin 5) : A i ∈ cover := List.getElem_mem _
  have memB (j : Fin 10) : B j ∈ I := List.getElem_mem _
  have disj (i : Fin 5) (j : Fin 10) : A i ≠ B j :=
    fun e => (inI (B j)).mp (memB j) (e ▸ memA i)
  have all (x : Fin 15) : (∃ i, A i = x) ∨ (∃ j, B j = x) := by
    by_cases h : x ∈ cover
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
      exact Or.inl ⟨⟨i, five ▸ hi⟩, e⟩
    · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((inI x).mpr h)
      exact Or.inr ⟨⟨i, ten ▸ hi⟩, e⟩
  have cross (i : Fin 5) (j : Fin 10) : H.Adj (A i) (B j) :=
    split_edges_complete_at_60 cover nd five independent dense _ _ (memA i) ((inI _).mp (memB j))
  let block : VertexSubset 17 := ⟨15, f, hf⟩
  obtain ⟨x, hx⟩ := block.exists_outside (by change 15 < 17; decide)
  have no_e (y : Fin 15) (hy : y ∈ I) : ¬ G.Adj (f y) x := by
    rcases all y with ⟨i, e⟩ | ⟨j, rfl⟩
    · exact False.elim ((inI y).mp hy (e ▸ memA i))
    · exact fresh_vertex_avoids_large_side conn avoid f hf
        (paths_to_large_side A B injA injB disj cross all j) (fun i => (hx i).symm) (by decide)
  let stable := x :: I.map f
  have hnodup : stable.Nodup := List.nodup_cons.mpr ⟨by
    intro h
    obtain ⟨i, _, e⟩ := List.mem_map.mp h
    exact hx i e, List.pairwise_map.mpr (nodup.imp fun h e => h (hf e))⟩
  refine G.hasIndependentSet_of_list stable hnodup (by simp [stable, ten]) (fun u hu v hv => ?_)
  change u ∈ x :: I.map f at hu
  change v ∈ x :: I.map f at hv
  rcases List.mem_cons.mp hu with hu | hu <;> rcases List.mem_cons.mp hv with hv | hv
  · rw [hu, hv]
    exact G.loopless x
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    rw [hu]
    exact fun h => no_e j hj (G.symmetric h)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    rw [hv]
    exact no_e j hj
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact independent i j ((inI i).mp hi) ((inI j).mp hj)

/-- The five-vertex cover of the dense core yields an eleven-vertex
independent set in the order-17 graph. An order-15 core has a complete
cross cut by its edge budget, which allows one extra vertex. -/
theorem independentSet11_of_dense_ten_cycle_core {G : Graph 17} (conn : G.IsTwoConnected)
    (avoid : ¬ G.HasCycleAtLeast 11) (b : VertexSubset 17) (lo : 15 ≤ b.order)
    (dense : 4 * b.order ≤ (G.induced b.vertex).edgeCount)
    (coreConn : (G.induced b.vertex).IsTwoConnected)
    (degree : ∀ x, 5 ≤ (G.induced b.vertex).degreeIn (List.finRange b.order) x)
    (cycle : Fin 10 → Fin b.order) (hinj : Function.Injective cycle)
    (edges : ∀ i, (G.induced b.vertex).Adj (cycle i) (cycle (cycleStep i 1))) :
    G.HasIndependentSet 11 := by
  classical
  let H := G.induced b.vertex
  have noCoreLong : ¬ H.HasCycleAtLeast 11 := by
    rintro ⟨d, hd, c, hc, he⟩
    exact avoid ⟨d, hd, b.vertex ∘ c, b.injective.comp hc, he⟩
  obtain ⟨A, hA, sizeA, no⟩ :=
    dense_core_five_vertex_cover lo b.order_le dense degree coreConn cycle hinj edges noCoreLong
  by_cases large : 16 ≤ b.order
  · let I := (List.finRange b.order).filter (fun x => !A.contains x)
    have inI (x : Fin b.order) : x ∈ I ↔ x ∉ A := by simp [I]
    have nodup : I.Nodup := (List.nodup_finRange _).filter _
    have len := (partition_by_cover A hA).length_eq
    change (List.finRange b.order).length = (I ++ A).length at len
    simp only [List.length_finRange, List.length_append, sizeA] at len
    refine G.hasIndependentSet_of_list (I.map b.vertex)
      (List.pairwise_map.mpr (nodup.imp fun h e => h (b.injective e)))
      (by rw [List.length_map]; omega) ?_
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact no i j ((inI i).mp hi) ((inI j).mp hj)
  · have order15 : b.order = 15 := by omega
    have finish (m : Nat) (f : Fin m → Fin 17) (hm : m = 15) (hf : Function.Injective f)
        (cover : List (Fin m)) (nodup : cover.Nodup) (five : cover.length = 5)
        (hs : ∀ u v, u ∉ cover → v ∉ cover → ¬ (G.induced f).Adj u v)
        (edges : 4 * m ≤ (G.induced f).edgeCount) : G.HasIndependentSet 11 := by
      subst m
      exact stable_of_split_order15 conn avoid f hf cover nodup five hs edges
    exact finish _ b.vertex order15 b.injective A hA sizeA no dense

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9 (Graph VertexSubset TwoColouring edgePairs edgePairs_lt_of_mem
  cycleStep cycleStep_add cycleStep_period cycleRotation_injective)

/-- Detour around the complementary arc of a monochromatic cycle and
close it with a chord of the same colour. -/
private theorem cycle_of_chord (paint : TwoColouring n)
    (vertices : Fin length → Fin n) (hinj : Function.Injective vertices)
    (hcycle : ∀ i, paint (vertices i) (vertices (cycleStep i 1)) = c)
    (a : Fin length) (jump small : Nat) (hjump : 0 < jump)
    (hsize : jump + small = length + 1)
    (hchord : paint (vertices a) (vertices (cycleStep a jump)) = c) :
    paint.MonochromaticCycle small := by
  let index (i : Fin small) := cycleStep (cycleStep a jump) i.val
  have hsmall : small ≤ length := by omega
  refine ⟨vertices ∘ index, ?_, c, ?_⟩
  · intro i j h
    have he : (Fin.castLE hsmall i : Fin length) = Fin.castLE hsmall j :=
      cycleRotation_injective (cycleStep a jump) (hinj h)
    exact Fin.ext (congrArg (fun x : Fin length => x.val) he)
  · intro i
    change paint (vertices (index i)) (vertices (index (cycleStep i 1))) = c
    by_cases hi : i.val + 1 < small
    · have hn : (cycleStep i 1).val = i.val + 1 := Nat.mod_eq_of_lt hi
      have hs : index (cycleStep i 1) = cycleStep (index i) 1 := by
        simp only [index, cycleStep_add, hn, Nat.add_assoc]
      rw [hs]
      exact hcycle _
    · have hlast : i.val + 1 = small := by omega
      have hn : (cycleStep i 1).val = 0 := by
        change (i.val + 1) % small = 0
        rw [hlast, Nat.mod_self]
      have hsum : jump + i.val = length := by omega
      have hfinish : index i = a := by
        simp only [index, cycleStep_add, hsum, cycleStep_period]
      have hstart : index (cycleStep i 1) = cycleStep a jump := by
        simp only [index, hn, cycleStep_add, Nat.add_zero]
      rw [hfinish, hstart]
      exact hchord

private theorem opposite_chord (paint : TwoColouring n)
    (vertices : Fin length → Fin n) (hinj : Function.Injective vertices)
    (hcycle : ∀ i, paint (vertices i) (vertices (cycleStep i 1)) = c)
    (a : Fin length) (jump small : Nat) (hjump : 0 < jump)
    (hsize : jump + small = length + 1) (havoid : ¬ paint.MonochromaticCycle small) :
    paint (vertices a) (vertices (cycleStep a jump)) = !c := by
  have hne : paint (vertices a) (vertices (cycleStep a jump)) ≠ c :=
    fun h => havoid (cycle_of_chord paint vertices hinj hcycle a jump small hjump hsize h)
  cases c <;> cases h : paint (vertices a) (vertices (cycleStep a jump)) <;> simp_all

private theorem no_cycle_of_chord_pattern (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h11 : ¬ paint.MonochromaticCycle 11) (h12 : ¬ paint.MonochromaticCycle 12)
    (jump11 jump12 : Nat) (hj11 : 0 < jump11) (hj12 : 0 < jump12)
    (hsize11 : jump11 + 11 = length + 1) (hsize12 : jump12 + 12 = length + 1)
    (word : Fin 11 → Fin length) (hword : Function.Injective word)
    (pattern : ∀ i, let a := word i; let b := word (cycleStep i 1);
      cycleStep a jump11 = b ∨ cycleStep b jump11 = a ∨
      cycleStep a jump12 = b ∨ cycleStep b jump12 = a) :
    ¬ paint.MonochromaticCycle length := by
  rintro ⟨vertices, hv, c, hcycle⟩
  have chord11 (a : Fin length) :=
    opposite_chord paint vertices hv hcycle a jump11 11 hj11 hsize11 h11
  have chord12 (a : Fin length) :=
    opposite_chord paint vertices hv hcycle a jump12 12 hj12 hsize12 h12
  apply h11
  refine ⟨vertices ∘ word, hv.comp hword, !c, fun i => ?_⟩
  change paint (vertices (word i)) (vertices (word (cycleStep i 1))) = !c
  rcases pattern i with h | h | h | h
  · rw [← h]; exact chord11 _
  · rw [hsym, ← h]; exact chord11 _
  · rw [← h]; exact chord12 _
  · rw [hsym, ← h]; exact chord12 _

private def word13 (i : Fin 11) : Fin 13 :=
  ([0, 2, 4, 6, 8, 10, 12, 9, 11, 1, 3] : List (Fin 13))[i.val]'i.isLt

private def word14 (i : Fin 11) : Fin 14 :=
  ([0, 3, 6, 9, 12, 1, 4, 8, 11, 7, 10] : List (Fin 14))[i.val]'i.isLt

private def word15 (i : Fin 11) : Fin 15 :=
  ([0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10] : List (Fin 15))[i.val]'i.isLt

private def word16 (i : Fin 11) : Fin 16 :=
  ([0, 5, 10, 15, 4, 9, 14, 8, 2, 12, 6] : List (Fin 16))[i.val]'i.isLt

private def word17 (i : Fin 11) : Fin 17 :=
  ([0, 6, 12, 1, 7, 13, 2, 8, 14, 3, 10] : List (Fin 17))[i.val]'i.isLt

/-- When both colours avoid lengths 11 and 12, five explicit cycles of
forced opposite-colour chords exclude lengths 13 through 17. -/
theorem no_cycle_thirteen_through_seventeen (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h11 : ¬ paint.MonochromaticCycle 11) (h12 : ¬ paint.MonochromaticCycle 12)
    (hlo : 13 ≤ length) (hhi : length ≤ 17) : ¬ paint.MonochromaticCycle length := by
  have hcases : length = 13 ∨ length = 14 ∨ length = 15 ∨ length = 16 ∨ length = 17 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact no_cycle_of_chord_pattern paint hsym h11 h12 3 2 (by decide) (by decide) rfl rfl
      word13 (show ∀ i j, word13 i = word13 j → i = j by decide) (by decide)
  · exact no_cycle_of_chord_pattern paint hsym h11 h12 4 3 (by decide) (by decide) rfl rfl
      word14 (show ∀ i j, word14 i = word14 j → i = j by decide) (by decide)
  · exact no_cycle_of_chord_pattern paint hsym h11 h12 5 4 (by decide) (by decide) rfl rfl
      word15 (show ∀ i j, word15 i = word15 j → i = j by decide) (by decide)
  · exact no_cycle_of_chord_pattern paint hsym h11 h12 6 5 (by decide) (by decide) rfl rfl
      word16 (show ∀ i j, word16 i = word16 j → i = j by decide) (by decide)
  · exact no_cycle_of_chord_pattern paint hsym h11 h12 7 6 (by decide) (by decide) rfl rfl
      word17 (show ∀ i j, word17 i = word17 j → i = j by decide) (by decide)

def Cycle12Ramsey17 : Prop :=
  ∀ paint : TwoColouring 17, (∀ u v, paint u v = paint v u) →
    ¬ paint.MonochromaticCycle 11 → paint.MonochromaticCycle 12

def LongCycleRamsey17 : Prop :=
  ∀ paint : TwoColouring 17, (∀ u v, paint u v = paint v u) →
    ∃ length, 11 ≤ length ∧ length ≤ 17 ∧ paint.MonochromaticCycle length

/-- The C₁₂ route only needs the existence of a monochromatic cycle of
length at least eleven on seventeen vertices. -/
theorem cycle12_ramsey17_of_long_cycles (hlong : LongCycleRamsey17) : Cycle12Ramsey17 := by
  intro paint hsym h11
  apply Classical.byContradiction
  intro h12
  obtain ⟨length, hlo, hhi, hcycle⟩ := hlong paint hsym
  by_cases he : length = 11
  · exact h11 (he ▸ hcycle)
  · by_cases ht : length = 12
    · exact h12 (ht ▸ hcycle)
    · exact no_cycle_thirteen_through_seventeen paint hsym h11 h12 (by omega) hhi hcycle

private theorem opposite_neighbour_counts (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool)
    (side : Fin m → Fin n) (x : Fin n) (hfresh : ∀ j, x ≠ side j) :
    (paint.graph hsym c).neighbourCountOn side x +
      (paint.graph hsym (!c)).neighbourCountOn side x = m := by
  classical
  rw [RamseyC9.Graph.neighbourCountOn_eq_countP, RamseyC9.Graph.neighbourCountOn_eq_countP]
  have hp : (paint.graph hsym (!c)).neighbourProfile side x =
      fun j => !(paint.graph hsym c).neighbourProfile side x j := by
    funext j
    cases h : paint x (side j) <;> cases c <;>
      simp [RamseyC9.Graph.neighbourProfile, TwoColouring.graph, hfresh j, h]
  rw [hp]
  simpa using (List.length_eq_countP_add_countP
    ((paint.graph hsym c).neighbourProfile side x) (l := List.finRange m)).symm

private def pairIndex (i : Fin 12) : Fin 6 := ⟨i.val / 2, by omega⟩

private theorem even_step : ∀ i : Fin 12, i.val % 2 = 0 →
    (cycleStep i 1).val % 2 ≠ 0 ∧ pairIndex (cycleStep i 1) = pairIndex i := by decide

private theorem odd_step : ∀ i : Fin 12, i.val % 2 ≠ 0 →
    (cycleStep i 1).val % 2 = 0 ∧ pairIndex (cycleStep i 1) = cycleStep (pairIndex i) 1 := by decide

/-- A block of order nine or ten supplies a 12-cycle of the opposite colour. -/
theorem cycle12_of_small_block (paint : TwoColouring 17)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool)
    (D : (paint.graph hsym c).BlockDecomposition) (b : VertexSubset 17)
    (hb : b ∈ D.blocks) (hlo : 9 ≤ b.order) (hhi : b.order ≤ 10) :
    paint.MonochromaticCycle 12 := by
  obtain ⟨outside, hinj, hfresh⟩ := b.choose_outside (k := 6) (by omega)
  let blue := paint.graph hsym (!c)
  have hdeg (i : Fin 6) : b.order ≤ blue.neighbourCountOn b.vertex (outside i) + 1 := by
    have red := (paint.graph hsym c).neighbourCountOn_le_one b.vertex (outside i)
      (D.outside_attachment b hb (outside i) (fun j => hfresh j i))
    have hsum := opposite_neighbour_counts paint hsym c b.vertex (outside i) (fun j => (hfresh j i).symm)
    change _ + blue.neighbourCountOn _ _ = _ at hsum
    omega
  obtain ⟨chosen, hchosen, adj⟩ := blue.commonNeighbour_representatives b.vertex outside
    (fun i => outside (cycleStep i 1)) (by
      intro i
      have h := blue.commonNeighbourCountOn_lower b.vertex (outside i) (outside (cycleStep i 1))
      have h₁ := hdeg i
      have h₂ := hdeg (cycleStep i 1)
      omega)
  let cycle (i : Fin 12) :=
    if i.val % 2 = 0 then outside (pairIndex i) else b.vertex (chosen (pairIndex i))
  refine ⟨cycle, ?_, !c, ?_⟩
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · have he := congrArg Fin.val (hinj (by simpa [cycle, hi, hj] using h))
      change i.val / 2 = j.val / 2 at he
      omega
    · exact False.elim (hfresh (chosen (pairIndex j)) (pairIndex i)
        (by simpa [cycle, hi, hj] using h.symm))
    · exact False.elim (hfresh (chosen (pairIndex i)) (pairIndex j)
        (by simpa [cycle, hi, hj] using h))
    · have he := congrArg Fin.val (hchosen (b.injective (by simpa [cycle, hi, hj] using h)))
      change i.val / 2 = j.val / 2 at he
      omega
  · intro i
    by_cases hi : i.val % 2 = 0
    · obtain ⟨hj, hidx⟩ := even_step i hi
      simpa [cycle, hi, hj, hidx] using (adj (pairIndex i)).1.2
    · obtain ⟨hj, hidx⟩ := odd_step i hi
      simpa [cycle, hi, hj, hidx] using (blue.symmetric (adj (pairIndex i)).2).2

set_option maxRecDepth 4096 in
private theorem two_colour_edge_sum17 (paint : TwoColouring 17)
    (hsym : ∀ u v, paint u v = paint v u) :
    (paint.graph hsym false).edgeCount + (paint.graph hsym true).edgeCount = 136 := by
  classical
  let p := fun e : Fin 17 × Fin 17 => decide ((paint.graph hsym false).Adj e.1 e.2)
  have hlen : (edgePairs 17).length = 136 := by decide
  have hcount := List.length_eq_countP_add_countP p (l := edgePairs 17)
  rw [hlen] at hcount
  unfold Graph.edgeCount
  rw [hcount]
  congr 1
  apply List.countP_congr
  intro e he
  have hne := Fin.ne_of_lt (edgePairs_lt_of_mem he)
  cases h : paint e.1 e.2 <;> simp [p, TwoColouring.graph, hne, h]

/-- The exact edge caps for a block satisfying the circumference-ten
bound plus the remaining blocks at orders eleven through sixteen. -/
theorem long_cycle_block_caps17 :
    (List.range 6).map (fun i => 5 * (11 + i) - 15 + cycleFreeEdgeBound (18 - (11 + i))) =
      [61, 60, 60, 61, 63, 66] := by decide

/-- An exception to the two-colour cycle statement has a spanning
monochromatic block with 68–70 edges and circumference at most ten. -/
theorem spanning_dense_block_of_avoiding_cycles (paint : TwoColouring 17)
    (hsym : ∀ u v, paint u v = paint v u)
    (avoid11 : ¬ paint.MonochromaticCycle 11) (avoid12 : ¬ paint.MonochromaticCycle 12) :
    ∃ (c : Bool) (b : VertexSubset 17), b.order = 17 ∧
      let G := (paint.graph hsym c).induced b.vertex
      G.IsTwoConnected ∧ ¬ G.HasCycleAtLeast 11 ∧ 68 ≤ G.edgeCount ∧ G.edgeCount ≤ 70 := by
  have total := two_colour_edge_sum17 paint hsym
  obtain ⟨c, dense⟩ : ∃ c : Bool, 68 ≤ (paint.graph hsym c).edgeCount := by
    by_cases h : 68 ≤ (paint.graph hsym false).edgeCount
    · exact ⟨false, h⟩
    · exact ⟨true, by omega⟩
  let G := paint.graph hsym c
  obtain ⟨D⟩ := G.exists_blockDecomposition
  obtain ⟨b, hb, lo⟩ := exists_block_at_least_nine D dense
  have hi := b.order_le
  by_cases small : b.order ≤ 10
  · exact False.elim (avoid12 (cycle12_of_small_block paint hsym c D b hb lo small))
  let H := G.induced b.vertex
  have hc : H.IsTwoConnected := by
    rcases D.connected b hb with he | ht
    · omega
    · exact ht
  have avoid : ¬ H.HasCycleAtLeast 11 := by
    rintro ⟨length, hl, vertices, hinj, hedges⟩
    have size : length ≤ 17 := (⟨length, b.vertex ∘ vertices, b.injective.comp hinj⟩ :
      VertexSubset 17).order_le
    have mono : paint.MonochromaticCycle length :=
      ⟨b.vertex ∘ vertices, b.injective.comp hinj, c, fun i => (hedges i).2⟩
    by_cases h : length = 11
    · exact avoid11 (h ▸ mono)
    · by_cases ht : length = 12
      · exact avoid12 (ht ▸ mono)
      · exact no_cycle_thirteen_through_seventeen paint hsym avoid11 avoid12 (by omega) size mono
  have cap := kopylov_eleven (by omega : 11 ≤ b.order) hc avoid
  have rest := remaining_edge_cap17 D b hb (by omega)
  change G.edgeCount ≤ H.edgeCount + cycleFreeEdgeBound (18 - b.order) at rest
  have full : b.order = 17 := by
    have table : ∀ s : Fin 18, 11 ≤ s.val → s.val ≤ 16 →
        5 * s.val - 15 + cycleFreeEdgeBound (18 - s.val) < 68 := by decide
    by_cases greater : 16 < b.order
    · omega
    · have lower : 11 ≤ b.order := by omega
      have upper : b.order ≤ 16 := by omega
      have hg := table ⟨b.order, by omega⟩ lower upper
      change 5 * b.order - 15 + cycleFreeEdgeBound (18 - b.order) < 68 at hg
      change 68 ≤ G.edgeCount at dense
      omega
  have empty : cycleFreeEdgeBound (18 - b.order) = 0 := by rw [full]; decide
  change 68 ≤ G.edgeCount at dense
  have lower : 68 ≤ H.edgeCount := by omega
  have upper : H.edgeCount ≤ 70 := by omega
  exact ⟨c, b, full, hc, avoid, lower, upper⟩

/-- An eleven-vertex stable in the saturated, degree-five-degenerate
case completes the remaining order in the two-colour reduction. -/
theorem cycle12_ramsey17_of_empty_core_stability
    (stable : ∀ (G : Graph 17) (b : VertexSubset 17), G.IsTwoConnected → ¬ G.HasCycleAtLeast 11 →
      68 ≤ G.edgeCount → G.edgeCount ≤ 70 → SaturatedAtEleven G →
      (∃ core : G.DegreeCore 5 (List.finRange 17), core.vertices = []) →
      15 ≤ b.order → (let H := G.induced b.vertex
        4 * b.order ≤ H.edgeCount ∧ H.IsTwoConnected ∧
          (∀ x, 5 ≤ H.degreeIn (List.finRange b.order) x) ∧ H.HasCycleAtLeast 10) →
      G.HasIndependentSet 11) : Cycle12Ramsey17 := by
  intro paint hsym avoid11
  apply Classical.byContradiction
  intro avoid12
  obtain ⟨c, b, full, hc, avoid, dense, _⟩ :=
    spanning_dense_block_of_avoiding_cycles paint hsym avoid11 avoid12
  have stable' (m : Nat) (G : Graph m) (hm : m = 17) (conn : G.IsTwoConnected)
      (no : ¬ G.HasCycleAtLeast 11) (hd : 68 ≤ G.edgeCount) : G.HasIndependentSet 11 := by
    subst m
    obtain ⟨H, sub, hconn, havoid, hlow, hcap, sat, core⟩ :=
      dense_order17_saturated_empty_five_core G conn no hd
    obtain ⟨peeling, empty⟩ := core
    obtain ⟨B, hlo, hdense, htwo, hmin⟩ := dense_four_core17 H hlow peeling empty
    have noCoreCycle : ¬ (H.induced B.vertex).HasCycleAtLeast 11 := by
      rintro ⟨length, hlen, cycle, hinj, hcycle⟩
      exact havoid ⟨length, hlen, B.vertex ∘ cycle, B.injective.comp hinj, hcycle⟩
    obtain ⟨rim, hrim, hedges⟩ := ten_cycle_of_minimum_degree_five (by omega : 11 ≤ B.order)
      htwo hmin noCoreCycle
    obtain ⟨vertices, hinj, hstable⟩ := stable H B hconn havoid hlow hcap sat ⟨peeling, empty⟩ hlo
      ⟨hdense, htwo, hmin, 10, by decide, rim, hrim, hedges⟩
    exact ⟨vertices, hinj, fun i j h => hstable i j (sub _ _ h)⟩
  obtain ⟨vertices, hinj, hstable⟩ := stable' _ _ full hc avoid dense
  apply avoid11
  refine ⟨b.vertex ∘ vertices, b.injective.comp hinj, !c, fun i => ?_⟩
  have hne : b.vertex (vertices i) ≠ b.vertex (vertices (cycleStep i 1)) := by
    intro h
    exact ne_next i (hinj (b.injective h))
  have hop : paint (b.vertex (vertices i)) (b.vertex (vertices (cycleStep i 1))) ≠ c :=
    fun h => hstable _ _ ⟨hne, h⟩
  cases c <;> cases h : paint (b.vertex (vertices i)) (b.vertex (vertices (cycleStep i 1))) <;>
    simp_all

/-- Every symmetric two-colouring of K₁₇ contains a monochromatic C₁₁ or C₁₂. -/
theorem cycle12_ramsey17 : Cycle12Ramsey17 :=
  cycle12_ramsey17_of_empty_core_stability (by
    intro G b conn avoid _ _ _ _ low core
    obtain ⟨dense, coreConn, degree, length, hlen, cycle, hinj, edges⟩ := core
    have eq : length = 10 := by
      apply Classical.byContradiction
      intro ne
      exact avoid ⟨length, by omega, b.vertex ∘ cycle, b.injective.comp hinj, edges⟩
    subst length
    exact independentSet11_of_dense_ten_cycle_core conn avoid b low dense coreConn degree cycle hinj edges)

theorem long_cycle_ramsey17 : LongCycleRamsey17 := by
  intro paint hsym
  by_cases mono : paint.MonochromaticCycle 11
  · exact ⟨11, by decide, by decide, mono⟩
  · exact ⟨12, by decide, by decide, cycle12_ramsey17 paint hsym mono⟩

#print axioms no_cycle_thirteen_through_seventeen
#print axioms cycle12_ramsey17_of_long_cycles
#print axioms spanning_dense_block_of_avoiding_cycles
#print axioms cycle12_ramsey17_of_empty_core_stability
#print axioms cycle12_ramsey17
#print axioms long_cycle_ramsey17

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private def along (d : Nat) (u v : Fin 12) : Prop :=
  cycleStep u d = v ∨ cycleStep v d = u

private instance (d : Nat) (u v : Fin 12) : Decidable (along d u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def chord (a b u v : Fin 12) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

private instance (a b u v : Fin 12) : Decidable (chord a b u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def rotate (r i : Fin 12) : Fin 12 := cycleStep r i.val

private theorem rotate_zero (r : Fin 12) : rotate r 0 = r :=
  Fin.ext (Nat.mod_eq_of_lt (by simp))

private theorem rotate_step (r i : Fin 12) (d : Nat) :
    rotate r (cycleStep i d) = cycleStep (rotate r i) d := by
  simp only [rotate, cycleStep_add]
  apply Fin.ext
  change (r.val + (i.val + d) % 12) % 12 = (r.val + (i.val + d)) % 12
  exact (Nat.add_mod_mod _ _ _)

-- Each word gives the vertices of an 11-cycle in order. The force
-- words close a rim detour with the proposed chord, and the last word
-- of each group uses the two forced chords in the opposite colour.
private def skipTwo (i : Fin 11) : Fin 12 :=
  ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12))[i.val]'i.isLt
private def forceOneSix (i : Fin 11) : Fin 12 :=
  ([1, 2, 3, 4, 0, 11, 10, 9, 8, 7, 6] : List (Fin 12))[i.val]'i.isLt
private def forceTwoEleven (i : Fin 11) : Fin 12 :=
  ([2, 1, 0, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12))[i.val]'i.isLt
private def againstFour (i : Fin 11) : Fin 12 :=
  ([0, 10, 8, 6, 1, 3, 5, 7, 9, 11, 2] : List (Fin 12))[i.val]'i.isLt
private def forceTwoSeven (i : Fin 11) : Fin 12 :=
  ([2, 3, 4, 5, 6, 0, 11, 10, 9, 8, 7] : List (Fin 12))[i.val]'i.isLt
private def forceFourEleven (i : Fin 11) : Fin 12 :=
  ([4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11] : List (Fin 12))[i.val]'i.isLt
private def againstSix (i : Fin 11) : Fin 12 :=
  ([0, 10, 8, 6, 4, 11, 1, 3, 5, 7, 2] : List (Fin 12))[i.val]'i.isLt

private theorem opposite_colour : ∀ a b : Bool, a ≠ b → a = !b := by decide

/-- In a two-colouring without a monochromatic 11-cycle, both parity
classes of a monochromatic 12-cycle are cliques of the opposite colour. -/
theorem cycle12_parity_cliques (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11)
    (vertices : Fin 12 → Fin n) (hinj : Function.Injective vertices) (rim : Bool)
    (hcycle : ∀ i, paint (vertices i) (vertices (cycleStep i 1)) = rim)
    (u v : Fin 12) (hne : u ≠ v) (hpar : u.val % 2 = v.val % 2) :
    paint (vertices u) (vertices v) = !rim := by
  have lift (r : Fin 12) (w : Fin 11 → Fin 12)
      (hw : ∀ i j, w i = w j → i = j) (c : Bool)
      (he : ∀ i, paint (vertices (rotate r (w i))) (vertices (rotate r (w (next i)))) = c) :
      False :=
    havoid ⟨vertices ∘ rotate r ∘ w, fun _ _ eq =>
      hw _ _ (cycleRotation_injective r (hinj eq)), c, he⟩
  have chordColour (r a b x y : Fin 12) (c : Bool)
      (he : paint (vertices (rotate r a)) (vertices (rotate r b)) = c)
      (h : chord a b x y) : paint (vertices (rotate r x)) (vertices (rotate r y)) = c := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · rw [hsym]
      exact he
  have alongColour (d : Nat) (c : Bool)
      (step : ∀ i, paint (vertices i) (vertices (cycleStep i d)) = c)
      (r x y : Fin 12) (h : along d x y) :
      paint (vertices (rotate r x)) (vertices (rotate r y)) = c := by
    rcases h with h | h
    · rw [← h, rotate_step]
      exact step _
    · rw [hsym, ← h, rotate_step]
      exact step _
  have force (r a b x y) (w : Fin 11 → Fin 12)
      (hw : ∀ i j, w i = w j → i = j)
      (check : ∀ i, along 1 (w i) (w (next i)) ∨
        chord a b (w i) (w (next i)) ∨ chord x y (w i) (w (next i)))
      (h : paint (vertices (rotate r a)) (vertices (rotate r b)) = rim) :
      paint (vertices (rotate r x)) (vertices (rotate r y)) = !rim := by
    apply opposite_colour _ rim
    intro he
    apply lift r w hw rim
    intro i
    rcases check i with hr | hc | hf
    · exact alongColour 1 rim hcycle _ _ _ hr
    · exact chordColour _ _ _ _ _ _ h hc
    · exact chordColour _ _ _ _ _ _ he hf
  have stepTwo (r : Fin 12) : paint (vertices r) (vertices (cycleStep r 2)) = !rim := by
    apply opposite_colour _ rim
    intro he
    have edge : paint (vertices (rotate r 0)) (vertices (rotate r 2)) = rim := by
      rw [rotate_zero]
      exact he
    apply lift r skipTwo (by decide) rim
    intro i
    have check : ∀ j, along 1 (skipTwo j) (skipTwo (next j)) ∨
      chord 0 2 (skipTwo j) (skipTwo (next j)) := by decide
    rcases check i with hr | hc
    · exact alongColour 1 rim hcycle _ _ _ hr
    · exact chordColour _ _ _ _ _ _ edge hc
  have exclude (r a b x y : Fin 12) (w : Fin 11 → Fin 12)
      (hw : ∀ i j, w i = w j → i = j)
      (check : ∀ i, along 2 (w i) (w (next i)) ∨
        chord a b (w i) (w (next i)) ∨ chord x y (w i) (w (next i)))
      (h₁ : paint (vertices (rotate r a)) (vertices (rotate r b)) = !rim)
      (h₂ : paint (vertices (rotate r x)) (vertices (rotate r y)) = !rim) : False := by
    apply lift r w hw (!rim)
    intro i
    rcases check i with hs | h | h
    · exact alongColour 2 (!rim) stepTwo _ _ _ hs
    · exact chordColour _ _ _ _ _ _ h₁ h
    · exact chordColour _ _ _ _ _ _ h₂ h
  have stepFour (r : Fin 12) : paint (vertices r) (vertices (cycleStep r 4)) = !rim := by
    apply opposite_colour _ rim
    intro he
    have assumeFour : paint (vertices (rotate r 0)) (vertices (rotate r 4)) = rim := by
      rw [rotate_zero]
      exact he
    exact exclude r 1 6 2 11 againstFour (by decide) (by decide)
      (force r 0 4 1 6 forceOneSix (by decide) (by decide) assumeFour)
      (force r 0 4 2 11 forceTwoEleven (by decide) (by decide) assumeFour)
  have stepSix (r : Fin 12) : paint (vertices r) (vertices (cycleStep r 6)) = !rim := by
    apply opposite_colour _ rim
    intro he
    have assumeSix : paint (vertices (rotate r 0)) (vertices (rotate r 6)) = rim := by
      rw [rotate_zero]
      exact he
    exact exclude r 2 7 4 11 againstSix (by decide) (by decide)
      (force r 0 6 2 7 forceTwoSeven (by decide) (by decide) assumeSix)
      (force r 0 6 4 11 forceFourEleven (by decide) (by decide) assumeSix)
  have cover : ∀ a b : Fin 12, a ≠ b → a.val % 2 = b.val % 2 →
      along 2 a b ∨ along 4 a b ∨ along 6 a b := by decide
  have h0 (i : Fin 12) : rotate 0 i = i := by
    apply Fin.ext
    change (0 + i.val) % 12 = i.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  rcases cover u v hne hpar with h | h | h
  · simpa only [h0] using alongColour 2 (!rim) stepTwo 0 u v h
  · simpa only [h0] using alongColour 4 (!rim) stepFour 0 u v h
  · simpa only [h0] using alongColour 6 (!rim) stepSix 0 u v h

theorem monochromatic_of_containsC11 (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool)
    (h : ContainsC11 (paint.graph hsym c)) : paint.MonochromaticCycle 11 := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, c, fun i => (he i).2⟩

/-- Join disjoint paths of lengths four and five with two cross edges. -/
theorem containsC11_of_cross_paths {G : Graph n} {a a' b b' : Fin n}
    (left : G.SimplePath 4 a a') (right : G.SimplePath 5 b' b)
    (hdisj : ∀ i j, left.vertex i ≠ right.vertex j)
    (ab : G.Adj a b) (a'b' : G.Adj a' b') : ContainsC11 G := by
  let l := left.snoc b' (fun i => by rw [← right.first]; exact hdisj i _) a'b'
  let r := right.snoc a (fun j => by rw [← left.first]; exact (hdisj _ j).symm) (G.symmetric ab)
  apply G.cycle_of_two_paths l r (by decide) (by decide)
  intro i j hi hj
  induction i using Fin.lastCases with
  | last => exact False.elim ((by decide : ¬ (Fin.last 5).val < 5) hi)
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact False.elim ((by decide : ¬ (Fin.last 6).val < 6) hj)
    | cast j => simpa only [l, r, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using hdisj i j

private def evenLabel (i : Fin 6) : Fin 12 := ⟨2 * i.val, by omega⟩
private def oddLabel (i : Fin 6) : Fin 12 := ⟨2 * i.val + 1, by omega⟩

/-- A monochromatic 12-cycle gives two opposite-colour six-cliques.
Deleting the centre of the possible cross star gives a complete cut. -/
theorem cycle12_gives_complete_cut (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11)
    (hcycle : paint.MonochromaticCycle 12) :
    ∃ S : TwoCliqueSplit paint 5 6, ∀ i, paint S.outside (S.left i) = S.colour := by
  obtain ⟨vertices, hv, rim, hpath⟩ := hcycle
  let blue := !rim
  let B := paint.graph hsym blue
  let even := vertices ∘ evenLabel
  let odd := vertices ∘ oddLabel
  have heven : Function.Injective even := hv.comp
    (show ∀ i j, evenLabel i = evenLabel j → i = j by decide)
  have hodd : Function.Injective odd := hv.comp
    (show ∀ i j, oddLabel i = oddLabel j → i = j by decide)
  have disjoint (i j) : even i ≠ odd j := fun h =>
    (show ∀ i j, evenLabel i ≠ oddLabel j by decide) i j (hv h)
  have evenBlue (i j) (h : i ≠ j) : paint (even i) (even j) = blue := by
    exact cycle12_parity_cliques paint hsym havoid vertices hv rim hpath _ _
      (fun he => h (heven (congrArg vertices he)))
      ((by decide : ∀ i j, (evenLabel i).val % 2 = (evenLabel j).val % 2) i j)
  have oddBlue (i j) (h : i ≠ j) : paint (odd i) (odd j) = blue := by
    exact cycle12_parity_cliques paint hsym havoid vertices hv rim hpath _ _
      (fun he => h (hodd (congrArg vertices he)))
      ((by decide : ∀ i j, (oddLabel i).val % 2 = (oddLabel j).val % 2) i j)
  have build (A D : Fin 6 → Fin n) (hA : Function.Injective A) (hD : Function.Injective D)
      (hdisj : ∀ i j, A i ≠ D j) (clA : ∀ i j, i ≠ j → paint (A i) (A j) = blue)
      (clD : ∀ i j, i ≠ j → paint (D i) (D j) = blue)
      (centre : Fin 6) (hstar : ∀ i j, B.Adj (A i) (D j) → i = centre) :
      ∃ S : TwoCliqueSplit paint 5 6, ∀ i, paint S.outside (S.left i) = S.colour := by
    obtain ⟨keep, hk, hr⟩ := choose_indices (s := 5) [centre] (by simp)
    have fresh (i : Fin 5) : keep i ≠ centre := fun he => hr i (List.mem_singleton.mpr he)
    refine ⟨⟨blue, A ∘ keep, D, hA.comp hk, hD, fun i j => hdisj (keep i) j,
      A centre, fun i he => fresh i (hA he), fun j => (hdisj centre j).symm, ?_, clD, ?_⟩, ?_⟩
    · exact fun i j he => clA (keep i) (keep j) (fun h => he (hk h))
    · exact fun i j => opposite_colour _ blue (fun h => fresh i (hstar _ _ ⟨hdisj _ _, h⟩))
    · exact fun i => clA centre (keep i) (fun h => fresh i h.symm)
  have incident (i j k l) (e : B.Adj (even i) (odd j)) (e' : B.Adj (even k) (odd l)) :
      i = k ∨ j = l := by
    by_cases hik : i = k
    · exact Or.inl hik
    by_cases hjl : j = l
    · exact Or.inr hjl
    exfalso
    obtain ⟨p, hp⟩ := B.clique_paths even heven
      (fun i j h => ⟨fun e => h (heven e), evenBlue i j h⟩) i k hik (show 0 < 4 by decide) (by decide)
    obtain ⟨q, hq⟩ := B.clique_paths odd hodd
      (fun i j h => ⟨fun e => h (hodd e), oddBlue i j h⟩) l j (Ne.symm hjl) (show 0 < 5 by decide) (by decide)
    apply havoid (monochromatic_of_containsC11 paint hsym blue
      (containsC11_of_cross_paths p q (fun s t he => ?_) e e'))
    obtain ⟨u, hu⟩ := hp s
    obtain ⟨v, hv⟩ := hq t
    exact disjoint u v (hu.symm.trans (he.trans hv))
  rcases star_of_incident (0 : Fin 6) incident with ⟨centre, h⟩ | ⟨centre, h⟩
  · exact build even odd heven hodd disjoint evenBlue oddBlue centre h
  · exact build odd even hodd heven (fun i j => (disjoint j i).symm) oddBlue evenBlue centre
      (fun i j he => h j i (B.symmetric he))

/-- Restrict to seventeen vertices to obtain the 12-cycle used for stability. -/
theorem complete_cut_of_cycle12_ramsey17 (hn : 17 ≤ n) (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11) :
    ∃ S : TwoCliqueSplit paint 5 6, ∀ i, paint S.outside (S.left i) = S.colour := by
  let embed (i : Fin 17) : Fin n := Fin.castLE hn i
  have hinj : Function.Injective embed :=
    fun _ _ e => Fin.ext (congrArg (fun v : Fin n => v.val) e)
  let small : TwoColouring 17 := fun u v => paint (embed u) (embed v)
  have hs : ¬ small.MonochromaticCycle 11 := by
    rintro ⟨vertices, hv, c, hc⟩
    exact havoid ⟨embed ∘ vertices, hinj.comp hv, c, hc⟩
  obtain ⟨vertices, hv, c, hc⟩ := cycle12_ramsey17 small (fun _ _ => hsym _ _) hs
  exact cycle12_gives_complete_cut paint hsym havoid ⟨embed ∘ vertices, hinj.comp hv, c, hc⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private theorem opposite_bool : ∀ a b : Bool, a ≠ b → a = !b := by decide
private theorem equal_bool_of_no_opposite : ∀ a b : Bool, a ≠ !b → a = b := by decide

/-- A vertex outside a complete opposite-colour cut joins one full clique
side in the clique colour. -/
theorem joins_one_side_of_complete_cut {paint : TwoColouring n} (S : TwoCliqueSplit paint a b)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11)
    (ha : 5 ≤ a) (hb : 6 ≤ b) (v : Fin n)
    (hL : ∀ i, S.left i ≠ v) (hR : ∀ j, S.right j ≠ v) :
    (∀ i, paint v (S.left i) = S.colour) ∨ (∀ j, paint v (S.right j) = S.colour) := by
  classical
  by_cases h : ∀ i, paint v (S.left i) = S.colour
  · exact Or.inl h
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  refine Or.inr fun j => Classical.byContradiction fun hj => ?_
  let G := paint.graph hsym (!S.colour)
  have cross (i j) : G.Adj (S.left i) (S.right j) := ⟨S.disjoint i j, S.cross i j⟩
  let zero : Fin b := ⟨0, by omega⟩
  have both := not_both_sides_of_cut (G := G)
    (fun e => havoid (monochromatic_of_containsC11 paint hsym (!S.colour) e))
    S.left S.right ha hb S.left_injective S.right_injective S.disjoint zero
    (fun i j _ => cross i j)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, cross _ _, cross _ _⟩ v hL hR i j
  exact both ⟨⟨(hL i).symm, opposite_bool _ _ hi⟩, ⟨(hR j).symm, opposite_bool _ _ hj⟩⟩

theorem containsC11_of_clique_list {G : Graph n} (xs : List (Fin n)) (hn : xs.Nodup)
    (hlen : 11 ≤ xs.length) (he : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    ContainsC11 G := by
  let k (i : Fin 11) : Fin xs.length := ⟨i.val, by omega⟩
  have hk : Function.Injective k :=
    fun _ _ h => Fin.ext (congrArg (fun t : Fin xs.length => t.val) h)
  let order := inList xs ∘ k
  have ho : Function.Injective order := (inList_injective xs hn).comp hk
  exact ⟨order, ho, fun i => he _ (inList_mem xs (k i)) _ (inList_mem xs (k (next i)))
    (fun h => ne_next i (ho h))⟩

/-- Joined endpoints can use internal vertices of a clique even if
there is no edge between the endpoints themselves. -/
private theorem path_through_clique {G : Graph n} (core : List (Fin n))
    (hn : core.Nodup) {u v : Fin n} (hne : u ≠ v) (hd : 2 ≤ d) (hm : d < core.length)
    (hlinks : ∀ a ∈ core, ∀ b, b = u ∨ b = v ∨ b ∈ core → a ≠ b → G.Adj a b) :
    ∃ path : G.SimplePath d u v, ∀ i, path.vertex i = u ∨ path.vertex i = v ∨ path.vertex i ∈ core := by
  let pool := core.filter fun x => decide (x ≠ u ∧ x ≠ v)
  have hpool {x} (hx : x ∈ pool) : x ≠ u ∧ x ≠ v := of_decide_eq_true (List.mem_filter.mp hx).2
  have enough : core.length ≤ pool.length + 2 := by
    have sub : core ⊆ u :: v :: pool := by
      intro x h
      by_cases hu : x = u
      · simp [hu]
      by_cases hv : x = v
      · simp [hv]
      · simp [pool, hu, hv, h]
    simpa using hn.length_le_of_subset sub
  let mid := pool.take (d - 1)
  have hmidSize : mid.length = d - 1 := (List.length_take ..).trans (Nat.min_eq_left (by omega))
  let word := u :: (mid ++ [v])
  have hsize : word.length = d + 1 := by simp [word, hmidSize]; omega
  have hword : word.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨(List.Pairwise.filter _ hn).take, by simp, ?_⟩⟩
    · intro hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hpool (List.mem_of_mem_take hu)).1 rfl
      · exact hne (List.mem_singleton.mp hu)
    · intro a ha b hb e
      exact (hpool (List.mem_of_mem_take ha)).2 (e.trans (List.mem_singleton.mp hb))
  let vertex (i : Fin (d + 1)) := word[i.val]'(by omega)
  have inj : Function.Injective vertex := fun i j e => Fin.ext (hword.eq_of_getElem_eq _ _ e)
  have mem (i) : vertex i = u ∨ vertex i = v ∨ vertex i ∈ core := by
    have h : vertex i ∈ word := List.getElem_mem (by omega)
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inr (List.mem_filter.mp (List.mem_of_mem_take h)).1)
      · exact Or.inr (Or.inl (List.mem_singleton.mp h))
  have interior (i : Fin (d + 1)) (hzero : 0 < i.val) (hlast : i.val < d) : vertex i ∈ core := by
    have hi : i.val - 1 < mid.length := by omega
    have hval : vertex i = mid[i.val - 1]'hi := by
      calc
        vertex i = inList word ⟨(i.val - 1) + 1, by omega⟩ := by
          change inList word (⟨i.val, by omega⟩ : Fin word.length) = _
          apply congrArg (inList word)
          apply Fin.ext
          change i.val = (i.val - 1) + 1
          omega
        _ = _ := ?_
      change word[(i.val - 1) + 1]'(by omega) = _
      simp only [word, List.getElem_cons_succ]
      exact List.getElem_append_left hi
    rw [hval]
    exact (List.mem_filter.mp (List.mem_of_mem_take (List.getElem_mem hi))).1
  refine ⟨⟨vertex, inj, rfl, ?_, ?_⟩, mem⟩
  · calc
      vertex (Fin.last d) = inList word ⟨mid.length + 1, by omega⟩ := by
        change inList word (⟨d, by omega⟩ : Fin word.length) = _
        apply congrArg (inList word)
        apply Fin.ext
        change d = mid.length + 1
        omega
      _ = _ := ?_
    change word[mid.length + 1]'(by omega) = v
    simp only [word, List.getElem_cons_succ]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  · intro i
    have ne : vertex i.castSucc ≠ vertex i.succ := by
      intro h
      have he := congrArg Fin.val (inj h)
      simp at he
    by_cases hi : i.val = 0
    · exact G.symmetric (hlinks _ (interior i.succ (by simp) (by change i.val + 1 < d; omega))
        _ (mem i.castSucc) ne.symm)
    · exact hlinks _ (interior i.castSucc (Nat.pos_of_ne_zero hi) i.isLt) _ (mem i.succ) ne

/-- A complete bipartite cut with six vertices on one side and five
on the other forbids an internal edge on the six-vertex side. -/
private theorem no_internal_edge_of_complete_cut {G : Graph n} (hG : ¬ ContainsC11 G)
    (L R : List (Fin n)) (hL : L.Nodup) (hR : R.Nodup)
    (lSize : 6 ≤ L.length) (rSize : 5 ≤ R.length)
    (cross : ∀ u ∈ L, ∀ v ∈ R, G.Adj u v)
    (u v : Fin n) (hu : u ∈ L) (hv : v ∈ L) : ¬ G.Adj u v := by
  intro edge
  obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hv
  let a : Fin L.length := ⟨i, hi⟩
  let b : Fin L.length := ⟨j, hj⟩
  have ea : inList L a = u := hui
  have eb : inList L b = v := hvj
  have hne : a ≠ b := fun e => G.loopless v
    ((ea.symm.trans ((congrArg (inList L) e).trans eb)) ▸ edge)
  let complete : Graph L.length := ⟨(· ≠ ·), Ne.symm, fun _ he => he rfl⟩
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ e => e) (fun _ _ e => e) a b hne
    (show 0 < 5 by decide) (by omega)
  let left := inList L ∘ order.vertex
  let rIndex (i : Fin 5) : Fin R.length := ⟨i.val, by omega⟩
  let right := inList R ∘ rIndex
  have hleft (i : Fin 6) : left i ∈ L := inList_mem L _
  have hright (i : Fin 5) : right i ∈ R := inList_mem R _
  let path := G.alternatingPath left right
    (fun _ _ h => order.injective (inList_injective L hL h))
    (fun _ _ h => Fin.ext (congrArg (fun x : Fin R.length => x.val) (inList_injective R hR h)))
    (fun i j e => G.loopless _ (e ▸ cross _ (hleft i) _ (hright j)))
    (fun i => cross _ (hleft i.castSucc) _ (hright i))
    (fun i => G.symmetric (cross _ (hleft i.succ) _ (hright i)))
  have first : left 0 = u := (congrArg (inList L) order.first).trans hui
  have last : left (Fin.last 5) = v := (congrArg (inList L) order.last).trans hvj
  apply hG (containsC11_of_ten_path path ?_)
  rw [first, last]
  exact G.symmetric edge

/-- The colours of the original cut determine the assignment of every
vertex. Each side sees its original core in the clique colour. Any
cross edges in that colour are incident with a single vertex. -/
private theorem has_partition_with_star {paint : TwoColouring n}
    (S : TwoCliqueSplit paint 5 6) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticCycle 11) (hq : ∀ i, paint S.outside (S.left i) = S.colour) :
    ∃ (side : Fin n → Bool) (centre : Fin n),
      (∀ i, side (S.left i) = true) ∧ side S.outside = true ∧
      (∀ j, side (S.right j) = false) ∧
      ∀ u v, side u = true → side v = false → u ≠ centre → v ≠ centre →
        paint u v = !S.colour := by
  classical
  let B := paint.graph hsym S.colour
  have hB : ¬ ContainsC11 B := fun he => havoid (monochromatic_of_containsC11 paint hsym S.colour he)
  let side (v : Fin n) := decide (∀ i, v = S.left i ∨ paint v (S.left i) = S.colour)
  have leftCore (i : Fin 5) : side (S.left i) = true := by
    apply decide_eq_true
    intro j
    by_cases h : i = j
    · exact Or.inl (congrArg S.left h)
    · exact Or.inr (S.left_clique i j h)
  have leftQ : side S.outside = true := decide_eq_true (fun i => Or.inr (hq i))
  have rightCore (j : Fin 6) : side (S.right j) = false := by
    apply decide_eq_false
    intro he
    rcases he 0 with e | e
    · exact S.disjoint 0 j e.symm
    · have hn : ∀ c : Bool, (!c) ≠ c := by decide
      exact hn S.colour ((S.cross 0 j).symm.trans ((hsym _ _).trans e))
  have leftLink {v} (hv : side v = true) (i) (hne : v ≠ S.left i) : paint v (S.left i) = S.colour :=
    ((of_decide_eq_true hv : ∀ i, v = S.left i ∨ paint v (S.left i) = S.colour) i).resolve_left hne
  have rightLink {v} (hv : side v = false) (j) (hne : v ≠ S.right j) : paint v (S.right j) = S.colour := by
    by_cases h : ∃ k, S.right k = v
    · obtain ⟨k, rfl⟩ := h
      exact S.right_clique k j (fun he => hne (congrArg S.right he))
    have fresh (i) : S.left i ≠ v := fun he => by rw [← he, leftCore i] at hv; contradiction
    rcases joins_one_side_of_complete_cut S hsym havoid (by decide) (by decide) v fresh (fun k he => h ⟨k, he⟩) with hl | hr
    · have he : side v = true := decide_eq_true (fun i => Or.inr (hl i))
      rw [he] at hv
      contradiction
    · exact hr j
  let left := (List.finRange 5).map S.left
  let right := (List.finRange 6).map S.right
  have leftInj : left.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 5).imp (fun h he => h (S.left_injective he)))
  have rightInj : right.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 6).imp (fun h he => h (S.right_injective he)))
  have leftSize : left.length = 5 := by simp [left]
  have rightSize : right.length = 6 := by simp [right]
  have leftPath {u v} (hu : side u = true) (hv : side v = true) (hne : u ≠ v) :
      ∃ path : B.SimplePath 4 u v, ∀ i, side (path.vertex i) = true := by
    obtain ⟨path, hmem⟩ := path_through_clique (G := B) left leftInj hne (by decide : 2 ≤ 4) (by omega)
      (fun a ha b hb he => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        apply B.symmetric
        refine ⟨he.symm, leftLink ?_ i he.symm⟩
        rcases hb with rfl | rfl | hb
        · exact hu
        · exact hv
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
          exact leftCore j)
    refine ⟨path, fun i => ?_⟩
    rcases hmem i with h | h | h
    · rw [h]; exact hu
    · rw [h]; exact hv
    · obtain ⟨j, _, he⟩ := List.mem_map.mp h
      rw [← he]; exact leftCore j
  have rightPath {u v} (hu : side u = false) (hv : side v = false) (hne : u ≠ v) :
      ∃ path : B.SimplePath 5 u v, ∀ i, side (path.vertex i) = false := by
    obtain ⟨path, hmem⟩ := path_through_clique (G := B) right rightInj hne (by decide : 2 ≤ 5) (by omega)
      (fun a ha b hb he => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        apply B.symmetric
        refine ⟨he.symm, rightLink ?_ i he.symm⟩
        rcases hb with rfl | rfl | hb
        · exact hu
        · exact hv
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
          exact rightCore j)
    refine ⟨path, fun i => ?_⟩
    rcases hmem i with h | h | h
    · rw [h]; exact hu
    · rw [h]; exact hv
    · obtain ⟨j, _, he⟩ := List.mem_map.mp h
      rw [← he]; exact rightCore j
  let cross (u v : Fin n) := side u = true ∧ side v = false ∧ B.Adj u v
  have incident (i j k l) (e : cross i j) (e' : cross k l) : i = k ∨ j = l := by
    by_cases hi : i = k
    · exact Or.inl hi
    by_cases hj : j = l
    · exact Or.inr hj
    obtain ⟨p, hp⟩ := leftPath e.1 e'.1 hi
    obtain ⟨q, hq⟩ := rightPath e'.2.1 e.2.1 (Ne.symm hj)
    have noOverlap (s t) (he : p.vertex s = q.vertex t) : False := by
      have heq := hp s
      rw [he, hq t] at heq
      contradiction
    exact False.elim (hB (containsC11_of_cross_paths p q (fun s t he => noOverlap s t he) e.2.2 e'.2.2))
  rcases star_of_incident S.outside incident with ⟨centre, hstar⟩ | ⟨centre, hstar⟩
  · refine ⟨side, centre, leftCore, leftQ, rightCore, fun u v hu hv huc _ => ?_⟩
    exact opposite_bool _ _ (fun hc =>
      huc (hstar u v ⟨hu, hv, fun he => by rw [he, hv] at hu; contradiction, hc⟩))
  · refine ⟨side, centre, leftCore, leftQ, rightCore, fun u v hu hv _ hvc => ?_⟩
    exact opposite_bool _ _ (fun hc =>
      hvc (hstar u v ⟨hu, hv, fun he => by rw [he, hv] at hu; contradiction, hc⟩))

private theorem size_of_side {core part : List (Fin n)} (centre : Fin n)
    (hn : core.Nodup) (hs : core.length = 6) (hpart : part.Nodup)
    (hcover : core ⊆ centre :: part) :
    5 ≤ part.length ∧ (part.length < 6 → part ⊆ core) := by
  have hlen := hn.length_le_of_subset hcover
  simp only [List.length_cons] at hlen
  refine ⟨by omega, ?_⟩
  intro hsmall u hu
  apply Classical.byContradiction
  intro he
  have cover' : core ⊆ centre :: part.erase u := by
    intro v hv
    rcases List.mem_cons.mp (hcover hv) with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (hpart.mem_erase_iff.mpr ⟨fun hvu => he (hvu ▸ hv), h⟩))
  have bound := hn.length_le_of_subset cover'
  simp only [List.length_cons] at bound
  rw [List.length_erase, ite_eq_left hu] at bound
  omega

/-- Stability in the form used by the finite-order reductions. One
vertex may be deleted and the remaining sides are complete in the
same colour, with a complete cut in the opposite colour. -/
def HasCleanSplit (paint : TwoColouring n) : Prop :=
  ∃ (a b : Nat), 5 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ a + b + 1 = n ∧ Nonempty (TwoCliqueSplit paint a b)

theorem two_colour_clean_split_of_core (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11)
    (S : TwoCliqueSplit paint 5 6) (hq : ∀ i, paint S.outside (S.left i) = S.colour) :
    HasCleanSplit paint := by
  classical
  obtain ⟨side, centre, leftCore, leftQ, rightCore, cross⟩ := has_partition_with_star S hsym havoid hq
  let B := paint.graph hsym S.colour
  let G := paint.graph hsym (!S.colour)
  have hB : ¬ ContainsC11 B := fun he => havoid (monochromatic_of_containsC11 paint hsym S.colour he)
  have hG : ¬ ContainsC11 G := fun he => havoid (monochromatic_of_containsC11 paint hsym (!S.colour) he)
  let remaining := (List.finRange n).erase centre
  let L := remaining.filter side
  let R := remaining.filter fun v => !side v
  have remNodup : remaining.Nodup := (List.nodup_finRange n).erase _
  have leftNodup : L.Nodup := List.Pairwise.filter _ remNodup
  have rightNodup : R.Nodup := List.Pairwise.filter _ remNodup
  have leftMem (u : Fin n) : u ∈ L ↔ u ≠ centre ∧ side u = true := by
    simp [L, remaining, (List.nodup_finRange n).mem_erase_iff]
  have rightMem (u : Fin n) : u ∈ R ↔ u ≠ centre ∧ side u = false := by
    simp [R, remaining, (List.nodup_finRange n).mem_erase_iff]
  have total : L.length + R.length + 1 = n := by
    have split := List.length_eq_countP_add_countP side (l := remaining)
    have nrem : remaining.length = n - 1 := by
      simp [remaining]
    simp only [List.countP_eq_length_filter, decide_not, Bool.decide_coe] at split
    change remaining.length = L.length + R.length at split
    have hn : 0 < n := Nat.zero_lt_of_lt centre.isLt
    omega
  have disj {u v} (hu : u ∈ L) (hv : v ∈ R) : u ≠ v := by
    intro he
    have h := (leftMem u).mp hu
    rw [he, ((rightMem v).mp hv).2] at h
    exact Bool.noConfusion h.2
  have greenCut (u) (hu : u ∈ L) (v) (hv : v ∈ R) : G.Adj u v :=
    ⟨disj hu hv, cross u v ((leftMem u).mp hu).2 ((rightMem v).mp hv).2
      ((leftMem u).mp hu).1 ((rightMem v).mp hv).1⟩
  let A := S.outside :: (List.finRange 5).map S.left
  let D := (List.finRange 6).map S.right
  have A_nodup : A.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.pairwise_map.mpr
      ((List.nodup_finRange 5).imp (fun h he => h (S.left_injective he)))⟩
    intro h
    obtain ⟨i, _, he⟩ := List.mem_map.mp h
    exact S.left_fresh i he
  have D_nodup : D.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 6).imp (fun h he => h (S.right_injective he)))
  have A_cover : A ⊆ centre :: L := by
    intro u hu
    by_cases hc : u = centre
    · exact List.mem_cons.mpr (Or.inl hc)
    apply List.mem_cons.mpr (Or.inr ((leftMem u).mpr ⟨hc, ?_⟩))
    rcases List.mem_cons.mp hu with h | h
    · rwa [h]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact leftCore i
  have D_cover : D ⊆ centre :: R := by
    intro u hu
    by_cases hc : u = centre
    · exact List.mem_cons.mpr (Or.inl hc)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact List.mem_cons.mpr (Or.inr ((rightMem _).mpr ⟨hc, rightCore j⟩))
  have leftSize := size_of_side centre A_nodup (by simp [A]) leftNodup A_cover
  have rightSize := size_of_side centre D_nodup (by simp [D]) rightNodup D_cover
  have A_clique (u) (hu : u ∈ A) (v) (hv : v ∈ A) (hne : u ≠ v) : B.Adj u v := by
    refine ⟨hne, ?_⟩
    rcases List.mem_cons.mp hu with he | hu <;> rcases List.mem_cons.mp hv with he' | hv
    · exact False.elim (hne (he.trans he'.symm))
    · obtain ⟨j, _, h⟩ := List.mem_map.mp hv
      rw [he, ← h]
      exact hq j
    · obtain ⟨i, _, h⟩ := List.mem_map.mp hu
      rw [← h, he', hsym]
      exact hq i
    · obtain ⟨i, _, h⟩ := List.mem_map.mp hu
      obtain ⟨j, _, h'⟩ := List.mem_map.mp hv
      rw [← h, ← h']
      exact S.left_clique i j (fun e => hne (h.symm.trans ((congrArg S.left e).trans h')))
  have D_clique (u) (hu : u ∈ D) (v) (hv : v ∈ D) (hne : u ≠ v) : B.Adj u v := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨hne, S.right_clique i j (fun e => hne (congrArg S.right e))⟩
  have cliqueSide (part other core : List (Fin n))
      (hp : part.Nodup) (ho : other.Nodup) (hsize : 5 ≤ other.length)
      (hsmall : part.length < 6 → part ⊆ core)
      (hcore : ∀ u ∈ core, ∀ v ∈ core, u ≠ v → B.Adj u v)
      (htogether : ∀ u ∈ part, ∀ v ∈ other, G.Adj u v) :
      ∀ u ∈ part, ∀ v ∈ part, u ≠ v → B.Adj u v := by
    intro u hu v hv hne
    by_cases h : 6 ≤ part.length
    · exact ⟨hne, equal_bool_of_no_opposite _ _ (fun he =>
        no_internal_edge_of_complete_cut hG part other hp ho h hsize htogether u v hu hv ⟨hne, he⟩)⟩
    · exact hcore u (hsmall (by omega) hu) v (hsmall (by omega) hv) hne
  have blueL := cliqueSide L R A leftNodup rightNodup rightSize.1 leftSize.2 A_clique greenCut
  have blueR := cliqueSide R L D rightNodup leftNodup leftSize.1 rightSize.2 D_clique
    (fun u hu v hv => G.symmetric (greenCut v hv u hu))
  have l10 : L.length ≤ 10 := by
    by_cases h : 11 ≤ L.length
    · exact False.elim (hB (containsC11_of_clique_list L leftNodup h blueL))
    · omega
  have r10 : R.length ≤ 10 := by
    by_cases h : 11 ≤ R.length
    · exact False.elim (hB (containsC11_of_clique_list R rightNodup h blueR))
    · omega
  have witnesses : TwoCliqueSplit paint L.length R.length :=
    ⟨S.colour, inList L, inList R, inList_injective L leftNodup, inList_injective R rightNodup,
      fun i j => disj (inList_mem L i) (inList_mem R j), centre,
      fun i => ((leftMem _).mp (inList_mem L i)).1, fun j => ((rightMem _).mp (inList_mem R j)).1,
      fun i j he => (blueL _ (inList_mem L i) _ (inList_mem L j)
        (fun h => he (inList_injective L leftNodup h))).2,
      fun i j he => (blueR _ (inList_mem R i) _ (inList_mem R j)
        (fun h => he (inList_injective R rightNodup h))).2,
      fun i j => (greenCut _ (inList_mem L i) _ (inList_mem R j)).2⟩
  by_cases h : L.length ≤ R.length
  · exact ⟨_, _, leftSize.1, h, r10, total, ⟨witnesses⟩⟩
  · refine ⟨_, _, rightSize.1, by omega, l10, by omega, ⟨?_⟩⟩
    exact ⟨witnesses.colour, witnesses.right, witnesses.left, witnesses.right_injective,
      witnesses.left_injective, fun i j => (witnesses.disjoint j i).symm, witnesses.outside,
      witnesses.right_fresh, witnesses.left_fresh, witnesses.right_clique, witnesses.left_clique,
      fun i j => (hsym _ _).trans (witnesses.cross j i)⟩

/-- Every avoiding colouring of order at least seventeen has a clean split. -/
theorem two_colour_clean_split (hn : 17 ≤ n) (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11) :
    HasCleanSplit paint := by
  obtain ⟨S, hq⟩ := complete_cut_of_cycle12_ramsey17 hn paint hsym havoid
  exact two_colour_clean_split_of_core paint hsym havoid S hq

/-- The complete cut can be chosen so that its exceptional vertex
joins a full clique side in the clique colour. -/
theorem two_colour_stability (hn : 17 ≤ n) (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11) :
    ∃ (a b : Nat) (S : TwoCliqueSplit paint a b),
      5 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ a + b + 1 = n ∧
      ((∀ i, paint S.outside (S.left i) = S.colour) ∨
       (∀ j, paint S.outside (S.right j) = S.colour)) := by
  obtain ⟨a, b, ha, hab, hb, total, ⟨S⟩⟩ := two_colour_clean_split hn paint hsym havoid
  have hb6 : 6 ≤ b := by omega
  exact ⟨a, b, S, ha, hab, hb, total,
    joins_one_side_of_complete_cut S hsym havoid ha hb6 S.outside S.left_fresh S.right_fresh⟩

private theorem clique_size_with_attachment {paint : TwoColouring n}
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticCycle 11)
    (f : Fin a → Fin n) (hf : Function.Injective f) (v : Fin n) (hv : ∀ i, f i ≠ v)
    (c : Bool) (hclique : ∀ i j, i ≠ j → paint (f i) (f j) = c)
    (hjoin : ∀ i, paint v (f i) = c) : a ≤ 9 := by
  apply Classical.byContradiction
  intro h
  let xs := v :: (List.finRange a).map f
  have hnodup : xs.Nodup := List.nodup_cons.mpr ⟨(by
    intro mem
    obtain ⟨i, _, e⟩ := List.mem_map.mp mem
    exact hv i e), List.pairwise_map.mpr
      ((List.nodup_finRange a).imp (fun h he => h (hf he)))⟩
  have hsize : 11 ≤ xs.length := by simp only [xs, List.length_cons,
    List.length_map, List.length_finRange]; omega
  apply havoid (monochromatic_of_containsC11 paint hsym c
    (containsC11_of_clique_list xs hnodup hsize ?_))
  intro x hx y hy hne
  refine ⟨hne, ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · rcases List.mem_cons.mp hy with rfl | hy'
    · exact False.elim (hne rfl)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy'
      exact hjoin j
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx'
    rcases List.mem_cons.mp hy with rfl | hy'
    · rw [hsym]
      exact hjoin i
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy'
      exact hclique _ _ (fun he => hne (congrArg f he))

/-- The bicolour Ramsey bound follows at order 21 because one of the
two ten-cliques must absorb the exceptional vertex. -/
theorem two_colour_ramsey21 : TwoColourRamsey21 := by
  intro paint hsym
  apply Classical.byContradiction
  intro havoid
  obtain ⟨a, b, S, _, hab, hb, total, hj⟩ :=
    two_colour_stability (by decide) paint hsym havoid
  rcases hj with left | right
  · have h := clique_size_with_attachment hsym havoid S.left S.left_injective
      S.outside S.left_fresh S.colour S.left_clique left
    omega
  · have h := clique_size_with_attachment hsym havoid S.right S.right_injective
      S.outside S.right_fresh S.colour S.right_clique right
    omega

/-- The stable-set reduction retains the original vertex labels and
the correspondence between the two colours and the three-colouring. -/
theorem stable_has_two_colour_split (horder : 17 ≤ order) (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour)
    (red : Fin 3) (stable : Fin order → Fin n) (hinj : Function.Injective stable)
    (hind : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    ∃ (T : StableTwoColouring colour red order) (a b : Nat) (S : TwoCliqueSplit T.paint a b),
      T.vertices = stable ∧ 5 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧ a + b + 1 = order ∧
      ((∀ i, T.paint S.outside (S.left i) = S.colour) ∨
       (∀ j, T.paint S.outside (S.right j) = S.colour)) := by
  obtain ⟨T, ht⟩ := stable_two_colouring_on colour hsym havoid red stable hinj hind
  obtain ⟨a, b, S, ha, hab, hb, total, joins⟩ :=
    two_colour_stability horder T.paint T.symmetric T.no_cycle
  exact ⟨T, a, b, S, ht, ha, hab, hb, total, joins⟩

/-- The cut orders used before analysing the exterior of a 17- or
18-vertex stable. A ten-clique cannot absorb the exceptional vertex. -/
theorem two_colour_stability_seventeen_eighteen (hlo : 17 ≤ n) (hhi : n ≤ 18)
    (paint : TwoColouring n) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticCycle 11) :
    ∃ (a b : Nat) (S : TwoCliqueSplit paint a b),
      ((n = 17 ∧ ((a = 6 ∧ b = 10) ∨ (a = 7 ∧ b = 9) ∨ (a = 8 ∧ b = 8))) ∨
       (n = 18 ∧ ((a = 7 ∧ b = 10) ∨ (a = 8 ∧ b = 9)))) ∧
      ((a ≤ 9 ∧ ∀ i, paint S.outside (S.left i) = S.colour) ∨
       (b ≤ 9 ∧ ∀ j, paint S.outside (S.right j) = S.colour)) := by
  obtain ⟨a, b, S, _, hab, hb, total, joins⟩ := two_colour_stability hlo paint hsym havoid
  refine ⟨a, b, S, by omega, ?_⟩
  rcases joins with left | right
  · exact Or.inl ⟨clique_size_with_attachment hsym havoid S.left S.left_injective
      S.outside S.left_fresh S.colour S.left_clique left, left⟩
  · exact Or.inr ⟨clique_size_with_attachment hsym havoid S.right S.right_injective
      S.outside S.right_fresh S.colour S.right_clique right, right⟩

/-- In each colour class, a stable of size 21 would restrict the other
two colours to a counterexample to the order-21 Ramsey theorem. -/
theorem no_independent_twenty_one (colour : EdgeColouring n) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3) :
    ¬ (colourGraph colour hsym red).HasIndependentSet 21 :=
  no_independent_twenty_one_of_two_colour_ramsey two_colour_ramsey21 colour hsym havoid red

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private def edgeOnMasks (k : Nat) (masks : List Nat) (u v : Fin 11) : Bool :=
  if u.val < k then
    if v.val < k then u != v else (masks[u.val]?.getD 0).testBit (v.val - k)
  else if v.val < k then (masks[v.val]?.getD 0).testBit (u.val - k)
  else false

-- The gap chosen for an exterior vertex joins the endpoints of two
-- existing paths. The remaining clique edges can complete their cyclic order.
private def joinGap (paths : List (List (Fin 11))) (u x v : Fin 11) :
    Option (List (List (Fin 11))) := do
  let p ← paths.find? (fun p => p.head? == some u || p.getLast? == some u)
  let q ← paths.find? (fun p => p.head? == some v || p.getLast? == some v)
  if p == q then none else
    let p' := if p.getLast? == some u then p else p.reverse
    let q' := if q.head? == some v then q else q.reverse
    some ((p' ++ [x] ++ q') :: paths.erase p |>.erase q)

private def insertGaps (choices : List (Fin 11 × List (Fin 11 × Fin 11)))
    (paths : List (List (Fin 11))) : Option (List (Fin 11)) :=
  match choices with
  | [] => some paths.flatten
  | (x, pairs) :: rest =>
    pairs.findSome? fun (u, v) => (joinGap paths u x v).bind (insertGaps rest)

private def attachmentWord (k : Nat) (masks : List Nat) : List (Fin 11) :=
  let core := (List.finRange 11).filter (fun i => i.val < k)
  let outer := (List.finRange 11).drop k
  let choices := outer.map fun x =>
    let adj := core.filter (edgeOnMasks k masks x)
    (x, adj.flatMap fun u => (adj.filter (u < ·)).map (u, ·))
  (insertGaps choices (core.map fun i => [i])).getD []

def attachmentCycle11Checked (k : Nat) (masks : List Nat) : Bool :=
  let word := attachmentWord k masks
  decide (word.length = 11) && decide word.Nodup &&
    (List.finRange 11).all fun i =>
      edgeOnMasks k masks (word[i.val]?.getD 0) (word[(next i).val]?.getD 0)

private theorem attachmentCycle11Checked_sound {G : Graph n} (k : Nat) (masks : List Nat)
    (vertices : Fin 11 → Fin n) (hinj : Function.Injective vertices)
    (hedge : ∀ u v, edgeOnMasks k masks u v = true → G.Adj (vertices u) (vertices v))
    (hc : attachmentCycle11Checked k masks = true) : ContainsC11 G := by
  simp only [attachmentCycle11Checked, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen, hn⟩, hadj⟩ := hc
  let word := attachmentWord k masks
  change word.length = 11 at hlen
  let labels (i : Fin 11) := word[i.val]'(by change i.val < word.length; omega)
  refine ⟨vertices ∘ labels, fun _ _ h => Fin.ext (hn.eq_of_getElem_eq _ _ (hinj h)), ?_⟩
  intro i
  apply hedge
  have h := List.all_eq_true.mp hadj i (List.mem_finRange i)
  change edgeOnMasks k masks (word[i.val]?.getD 0) (word[(next i).val]?.getD 0) = true at h
  have hi : i.val < word.length := by omega
  have hj : (next i).val < word.length := by omega
  simpa only [labels, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using h

/-- Sort the attachment columns by their bit masks. The chosen flags may
discard edges, which lets the same check handle a distinguished vertex
with a specified omitted attachment. -/
theorem sorted_attachment_profiles {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin k → Fin n) (outer : Fin s → Fin n) (hks : k + s = 11)
    (hA : Function.Injective A) (houter : Function.Injective outer)
    (hfresh : ∀ i j, A i ≠ outer j)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (flags : Fin k → Fin s → Bool)
    (hflags : ∀ i j, flags i j = true → G.Adj (outer j) (A i)) :
    ∃ masks : List Nat, masks.length = k ∧ masks.Pairwise (· ≤ ·) ∧
      (∀ m ∈ masks, m < 2 ^ s) ∧
      (∀ p : (Fin s → Bool) → Bool,
        masks.countP (fun m => p (fun j => m.testBit j.val)) =
          (List.finRange k).countP (fun i => p (flags i))) ∧
      (∀ p : (Fin s → Bool) → Prop,
        (∀ m ∈ masks, p (fun j => m.testBit j.val)) →
          ∀ i, p (flags i)) ∧
      attachmentCycle11Checked k masks ≠ true := by
  classical
  let mask (i : Fin k) := packMask (flags i)
  have bits (i : Fin k) (j : Fin s) : (mask i).testBit j.val = flags i j :=
    packMask_bits _ _
  have bound (i : Fin k) : mask i < 2 ^ s := packMask_bound _
  let cmp (i j : Fin k) := decide (mask i ≤ mask j)
  let order := (List.finRange k).mergeSort cmp
  let masks := order.map mask
  have hp := List.mergeSort_perm (List.finRange k) cmp
  have len : order.length = k := hp.length_eq.trans List.length_finRange
  have hmasks : masks.length = k := by simp [masks, len]
  have hn : order.Nodup := hp.nodup_iff.mpr (List.nodup_finRange k)
  let index (i : Fin k) := order[i.val]'(by rw [len]; exact i.isLt)
  have hinj : Function.Injective index := fun _ _ he => Fin.ext (hn.eq_of_getElem_eq _ _ he)
  have hsorted : masks.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := cmp)
      (fun i j l hij hjl => decide_eq_true (Nat.le_trans (of_decide_eq_true hij) (of_decide_eq_true hjl)))
      (fun i j => by simpa [cmp] using Nat.le_total (mask i) (mask j)) (List.finRange k)).map mask
      (fun _ _ h => of_decide_eq_true h)
  have hm (m : Nat) (h : m ∈ masks) : m < 2 ^ s := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact bound i
  refine ⟨masks, hmasks, hsorted, hm, ?_, ?_, ?_⟩
  · intro p
    rw [show masks = order.map mask from rfl, List.countP_map, hp.countP_eq]
    apply congrArg (fun p => (List.finRange k).countP p)
    funext i
    change p (fun j => (mask i).testBit j.val) = _
    simp only [bits]
  · intro p h i
    simpa only [bits] using h (mask i) (List.mem_map.mpr ⟨i, hp.mem_iff.mpr (List.mem_finRange _), rfl⟩)
  · intro hc
    apply havoid
    let vertices (v : Fin 11) := if hv : v.val < k then A (index ⟨v.val, hv⟩)
      else outer ⟨v.val - k, by omega⟩
    have hleft (v : Fin 11) (h : v.val < k) : vertices v = A (index ⟨v.val, h⟩) := dite_eq_left h
    have hright (v : Fin 11) (h : ¬ v.val < k) : vertices v = outer ⟨v.val - k, by omega⟩ := dite_eq_right h
    have hmask (i : Fin k) : masks[i.val]?.getD 0 = mask (index i) := by
      rw [List.getElem?_eq_getElem (by rw [hmasks]; exact i.isLt), Option.getD_some]
      exact List.getElem_map mask
    apply attachmentCycle11Checked_sound k masks vertices ?_ ?_ hc
    · intro u v he
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · rw [hleft u hu, hleft v hv] at he
        exact Fin.ext (congrArg (fun i : Fin k => i.val) (hinj (hA he)))
      · rw [hleft u hu, hright v hv] at he
        exact False.elim (hfresh _ _ he)
      · rw [hright u hu, hleft v hv] at he
        exact False.elim (hfresh _ _ he.symm)
      · rw [hright u hu, hright v hv] at he
        have heq := congrArg (fun i : Fin s => i.val) (houter he)
        exact Fin.ext (by change u.val - k = v.val - k at heq; omega)
    · intro u v he
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · simp [edgeOnMasks, hu, hv] at he
        rw [hleft u hu, hleft v hv]
        apply hclique
        intro h
        exact he (Fin.ext (congrArg (fun i : Fin k => i.val) (hinj h)))
      · simp only [edgeOnMasks, ite_eq_left hu, ite_eq_right hv] at he
        rw [hleft u hu, hright v hv]
        rw [hmask ⟨u.val, hu⟩] at he
        have h := bits (index ⟨u.val, hu⟩) ⟨v.val - k, by omega⟩
        rw [h] at he
        exact G.symmetric (hflags _ _ he)
      · simp only [edgeOnMasks, ite_eq_right hu, ite_eq_left hv] at he
        rw [hright u hu, hleft v hv]
        rw [hmask ⟨v.val, hv⟩] at he
        have h := bits (index ⟨v.val, hv⟩) ⟨u.val - k, by omega⟩
        rw [h] at he
        exact hflags _ _ he
      · simp [edgeOnMasks, hu, hv] at he

private theorem sorted_profiles {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin k → Fin n) (outer : Fin s → Fin n) (hks : k + s = 11)
    (hA : Function.Injective A) (houter : Function.Injective outer)
    (hfresh : ∀ i j, A i ≠ outer j)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) :
    ∃ masks ∈ sortedMasks (2 ^ s) k 0,
      (∀ p : (Fin s → Bool) → Bool,
        masks.countP (fun m => p (fun j => m.testBit j.val)) =
          (List.finRange k).countP (fun i => p (fun j => G.neighbourProfile A (outer j) i))) ∧
      (∀ p : (Fin s → Bool) → Prop,
        (∀ m ∈ masks, p (fun j => m.testBit j.val)) →
          ∀ i, p (fun j => G.neighbourProfile A (outer j) i)) ∧
      attachmentCycle11Checked k masks ≠ true := by
  obtain ⟨m, size, sorted, bounded, count, prop, avoid⟩ :=
    sorted_attachment_profiles havoid A outer hks hA houter hfresh hclique
      (fun i j => G.neighbourProfile A (outer j) i) (fun i j h => by
        simpa [Graph.neighbourProfile] using h)
  have hm := mem_sortedMasks m 0 (2 ^ s) sorted (fun x h => ⟨Nat.zero_le _, bounded x h⟩)
  rw [size] at hm
  exact ⟨m, hm, count, prop, avoid⟩

private def degree (masks : List Nat) (j : Nat) : Nat :=
  masks.countP (fun m => m.testBit j)

private def unionDegree (masks : List Nat) (i j : Nat) : Nat :=
  masks.countP (fun m => m.testBit i || m.testBit j)

private def sameProfile (masks : List Nat) (i j : Nat) : Bool :=
  masks.all (fun m => m.testBit i == m.testBit j)

private def subsetProfile (masks : List Nat) (i j : Nat) : Bool :=
  masks.all (fun m => !m.testBit i || m.testBit j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem nine_checks :
    (sortedMasks 4 9 0).all (fun m =>
      if 2 ≤ degree m 0 ∧ 2 ≤ degree m 1 then
        (degree m 0 == 2 && sameProfile m 0 1) || attachmentCycle11Checked 9 m
      else true) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 80000000 in
private theorem eight_checks :
    (sortedMasks 8 8 0).all (fun m =>
      if 3 ≤ degree m 0 ∧ 3 ≤ degree m 1 ∧ 3 ≤ degree m 2 then
        (degree m 0 == 3 && sameProfile m 0 1 && sameProfile m 0 2) || attachmentCycle11Checked 8 m
      else if 3 ≤ degree m 0 ∧ sameProfile m 0 1 = true ∧ 2 ≤ degree m 2 then
        subsetProfile m 2 0 || attachmentCycle11Checked 8 m
      else if degree m 0 ≤ 2 ∧ degree m 1 ≤ 2 ∧ degree m 2 ≤ 2 ∧
          4 ≤ unionDegree m 0 1 ∧ 4 ≤ unionDegree m 0 2 ∧ 4 ≤ unionDegree m 1 2 then
        attachmentCycle11Checked 8 m
      else true) = true := by decide

noncomputable def attachmentUnion (G : Graph n) (A : Fin k → Fin n) (u v : Fin n) : Nat :=
  (List.finRange k).countP (fun i => G.neighbourProfile A u i || G.neighbourProfile A v i)

private theorem union_le_add (G : Graph n) (A : Fin k → Fin n) (u v : Fin n) :
    attachmentUnion G A u v ≤ G.neighbourCountOn A u + G.neighbourCountOn A v := by
  rw [Graph.neighbourCountOn_eq_countP, Graph.neighbourCountOn_eq_countP]
  unfold attachmentUnion
  generalize G.neighbourProfile A u = p
  generalize G.neighbourProfile A v = q
  induction List.finRange k with
  | nil => simp
  | cons a l ih => cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem union_of_subset {G : Graph n} {A : Fin k → Fin n} {u v : Fin n}
    (h : ∀ i, G.Adj v (A i) → G.Adj u (A i)) :
    attachmentUnion G A u v = G.neighbourCountOn A u := by
  rw [Graph.neighbourCountOn_eq_countP]
  unfold attachmentUnion
  congr 1
  funext i
  have himp : G.neighbourProfile A v i = true → G.neighbourProfile A u i = true := by
    simpa [Graph.neighbourProfile] using h i
  cases hp : G.neighbourProfile A u i <;> cases hq : G.neighbourProfile A v i <;> simp_all

private theorem union_symm (G : Graph n) (A : Fin k → Fin n) (u v : Fin n) :
    attachmentUnion G A u v = attachmentUnion G A v u := by
  simp only [attachmentUnion, Bool.or_comm]

private theorem few_large {l : List α} (hl : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ l, z = x ∨ z = y) : l.length ≤ 2 := by
  cases l with
  | nil => simp
  | cons x l =>
    cases l with
    | nil => simp
    | cons y l =>
      have hn := List.nodup_cons.mp hl
      have hxy : x ≠ y := fun e => hn.1 (by simp [e])
      have sub : x :: y :: l ⊆ [x,y] := fun z hz => by
        simpa only [List.mem_cons, List.mem_nil_iff, or_false] using h x (by simp) y (by simp) hxy z hz
      simpa using hl.length_le_of_subset sub

private theorem nine_pair {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin 9 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (u v : Fin n) (hne : u ≠ v) (hu : ∀ i, u ≠ A i) (hv : ∀ i, v ≠ A i)
    (hdu : 2 ≤ G.neighbourCountOn A u) (hdv : 2 ≤ G.neighbourCountOn A v) :
    G.neighbourCountOn A u = 2 ∧ ∀ i, G.Adj u (A i) ↔ G.Adj v (A i) := by
  let xs := [u,v]
  let f : Fin 2 → Fin n := inList xs
  have hxs : xs.Nodup := by simp [xs, hne]
  have hf : Function.Injective f := inList_injective xs hxs
  obtain ⟨m, hm, count, prop, no⟩ := sorted_profiles havoid A f (by decide)
    hA hf (fun i j h => by
      have hj := inList_mem xs j
      change f j ∈ xs at hj
      rw [← h] at hj
      rcases (show A i = u ∨ A i = v by simpa [xs] using hj) with h' | h'
      · exact hu i h'.symm
      · exact hv i h'.symm) hclique
  have d₀ : degree m 0 = G.neighbourCountOn A u := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 0)
  have d₁ : degree m 1 = G.neighbourCountOn A v := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 1)
  have h := List.all_eq_true.mp nine_checks m hm
  rw [ite_eq_left ⟨d₀.symm ▸ hdu, d₁.symm ▸ hdv⟩] at h
  have q := (Bool.or_eq_true_iff.mp h).resolve_right no
  obtain ⟨hsize, heq⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨d₀.symm.trans (beq_iff_eq.mp hsize), fun i => ?_⟩
  have z := prop (fun x => x 0 = x 1)
    (fun v hv => beq_iff_eq.mp (List.all_eq_true.mp heq v hv)) i
  change G.neighbourProfile A u i = G.neighbourProfile A v i at z
  simpa [Graph.neighbourProfile] using Iff.of_eq (congrArg (· = true) z)

private theorem eight_triple {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin 8 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : ∀ i, u ≠ A i) (hv : ∀ i, v ≠ A i) (hw : ∀ i, w ≠ A i) :
    let du := G.neighbourCountOn A u
    let dv := G.neighbourCountOn A v
    let dw := G.neighbourCountOn A w
    (3 ≤ du → 3 ≤ dv → 3 ≤ dw →
      du = 3 ∧ (∀ i, G.Adj u (A i) ↔ G.Adj v (A i)) ∧
        (∀ i, G.Adj u (A i) ↔ G.Adj w (A i))) ∧
    (3 ≤ du → (∀ i, G.Adj u (A i) ↔ G.Adj v (A i)) → 2 ≤ dw →
      ∀ i, G.Adj w (A i) → G.Adj u (A i)) ∧
    (du ≤ 2 → dv ≤ 2 → dw ≤ 2 →
      attachmentUnion G A u v ≤ 3 ∨ attachmentUnion G A u w ≤ 3 ∨ attachmentUnion G A v w ≤ 3) := by
  let xs := [u,v,w]
  let f : Fin 3 → Fin n := inList xs
  have hxs : xs.Nodup := by simp [xs, huv, huw, hvw]
  have hf : Function.Injective f := inList_injective xs hxs
  obtain ⟨m, hm, count, prop, no⟩ := sorted_profiles havoid A f (by decide)
    hA hf (fun i j h => by
      have hj := inList_mem xs j
      change f j ∈ xs at hj
      rw [← h] at hj
      rcases (show A i = u ∨ A i = v ∨ A i = w by simpa [xs] using hj) with he | he | he
      · exact hu i he.symm
      · exact hv i he.symm
      · exact hw i he.symm) hclique
  have d₀ : degree m 0 = G.neighbourCountOn A u := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 0)
  have d₁ : degree m 1 = G.neighbourCountOn A v := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 1)
  have d₂ : degree m 2 = G.neighbourCountOn A w := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 2)
  have u01 : unionDegree m 0 1 = attachmentUnion G A u v := count (fun x => x 0 || x 1)
  have u02 : unionDegree m 0 2 = attachmentUnion G A u w := count (fun x => x 0 || x 2)
  have u12 : unionDegree m 1 2 = attachmentUnion G A v w := count (fun x => x 1 || x 2)
  have hsame (i j : Fin 3) (h : sameProfile m i.val j.val = true) (t : Fin 8) :
      G.Adj (f i) (A t) ↔ G.Adj (f j) (A t) := by
    have z := prop (fun x => x i = x j) (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h a ha)) t
    simpa [Graph.neighbourProfile] using Iff.of_eq (congrArg (· = true) z)
  have issue := List.all_eq_true.mp eight_checks m hm
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hdu hdv hdw
    have h : 3 ≤ degree m 0 ∧ 3 ≤ degree m 1 ∧ 3 ≤ degree m 2 := by omega
    rw [ite_eq_left h] at issue
    have hchecks := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp issue).resolve_right no)
    have q := Bool.and_eq_true_iff.mp hchecks.1
    exact ⟨d₀.symm.trans (beq_iff_eq.mp q.1), hsame 0 1 q.2, hsame 0 2 hchecks.2⟩
  · intro hdu heq hdw
    by_cases hlarge : 3 ≤ G.neighbourCountOn A w
    · have hvd : G.neighbourCountOn A u = G.neighbourCountOn A v := by
        rw [Graph.neighbourCountOn_eq_countP, Graph.neighbourCountOn_eq_countP]
        congr 1
        funext t
        have he : G.neighbourProfile A u t = true ↔ G.neighbourProfile A v t = true := by
          simpa [Graph.neighbourProfile] using heq t
        cases h₁ : G.neighbourProfile A u t <;> cases h₂ : G.neighbourProfile A v t <;> simp_all
      have h : 3 ≤ degree m 0 ∧ 3 ≤ degree m 1 ∧ 3 ≤ degree m 2 := by omega
      rw [ite_eq_left h] at issue
      exact fun t h => (hsame 0 2 (Bool.and_eq_true_iff.mp
        ((Bool.or_eq_true_iff.mp issue).resolve_right no)).2 t).mpr h
    · have h : ¬ (3 ≤ degree m 0 ∧ 3 ≤ degree m 1 ∧ 3 ≤ degree m 2) := by omega
      rw [ite_eq_right h] at issue
      -- The agreement test on the sorted columns is equivalent to agreement on the clique.
      have same : sameProfile m 0 1 = true := by
        have hlen := count (fun _ => true)
        have hc := count (fun x => x 0 == x 1)
        have hf : (List.finRange 8).countP (fun t =>
            G.neighbourProfile A u t == G.neighbourProfile A v t) = (List.finRange 8).length := by
          apply List.countP_eq_length.mpr
          intro t _
          have he : G.neighbourProfile A u t = true ↔ G.neighbourProfile A v t = true := by
            simpa [Graph.neighbourProfile] using heq t
          cases h₁ : G.neighbourProfile A u t <;> cases h₂ : G.neighbourProfile A v t <;> simp_all
        have get : ∀ (m : List Nat) (p : Nat → Bool), m.all p = true ↔ m.countP p = m.length := by
          intro m p
          rw [List.all_eq_true, List.countP_eq_length]
        apply (get _ _).mpr
        change m.countP (fun a => a.testBit 0 == a.testBit 1) = m.length
        exact hc.trans (hf.trans (by simpa using hlen.symm))
      rw [ite_eq_left (show 3 ≤ degree m 0 ∧ sameProfile m 0 1 = true ∧ 2 ≤ degree m 2
        from ⟨by omega, same, by omega⟩)] at issue
      have sub := (Bool.or_eq_true_iff.mp issue).resolve_right no
      intro t ht
      have e := prop (fun x => (!x 2 || x 0) = true)
        (fun a ha => List.all_eq_true.mp sub a ha) t
      change (!G.neighbourProfile A w t || G.neighbourProfile A u t) = true at e
      have hb : G.neighbourProfile A w t = true := by simpa [Graph.neighbourProfile] using ht
      simpa [Graph.neighbourProfile, hb] using (show G.neighbourProfile A u t = true by simpa [hb] using e)
  · intro hdu hdv hdw
    apply Classical.byContradiction
    intro h
    have ha : ¬ (3 ≤ degree m 0 ∧ 3 ≤ degree m 1 ∧ 3 ≤ degree m 2) := by omega
    have hb : ¬ (3 ≤ degree m 0 ∧ sameProfile m 0 1 = true ∧ 2 ≤ degree m 2) := by omega
    have hc : degree m 0 ≤ 2 ∧ degree m 1 ≤ 2 ∧ degree m 2 ≤ 2 ∧
        4 ≤ unionDegree m 0 1 ∧ 4 ≤ unionDegree m 0 2 ∧ 4 ≤ unionDegree m 1 2 := by
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
      · apply Classical.byContradiction
        intro hn
        have hh : unionDegree m 0 1 ≤ 3 := by omega
        exact h (Or.inl (u01 ▸ hh))
      · apply Classical.byContradiction
        intro hn
        have hh : unionDegree m 0 2 ≤ 3 := by omega
        exact h (Or.inr (Or.inl (u02 ▸ hh)))
      · apply Classical.byContradiction
        intro hn
        have hh : unionDegree m 1 2 ≤ 3 := by omega
        exact h (Or.inr (Or.inr (u12 ▸ hh)))
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hc] at issue
    exact no issue

/-- Both endpoints of a pair miss at most four clique vertices jointly.
Among every three distinct exterior vertices, some pair misses at most three. -/
def BoundedAttachments (G : Graph n) (A : Fin k → Fin n) (xs : List (Fin n)) : Prop :=
  (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → attachmentUnion G A u v ≤ 4) ∧
  (∀ u ∈ xs, ∀ v ∈ xs, ∀ w ∈ xs, u ≠ v → u ≠ w → v ≠ w →
    attachmentUnion G A u v ≤ 3 ∨ attachmentUnion G A u w ≤ 3 ∨ attachmentUnion G A v w ≤ 3)

private theorem union_le_common_support {G : Graph n} {A : Fin k → Fin n} {u v w : Fin n}
    (hu : ∀ i, G.Adj u (A i) → G.Adj w (A i))
    (hv : ∀ i, G.Adj v (A i) → G.Adj w (A i)) :
    attachmentUnion G A u v ≤ G.neighbourCountOn A w := by
  rw [Graph.neighbourCountOn_eq_countP]
  apply List.countP_mono_left
  intro i _
  simpa [Graph.neighbourProfile, Bool.or_eq_true_iff] using (Or.elim · (hu i) (hv i))

private theorem split_by_degree (G : Graph n) (A : Fin k → Fin n) (xs : List (Fin n)) :
    let high := xs.filter fun u => decide (3 ≤ G.neighbourCountOn A u)
    let low := xs.filter fun u => decide (G.neighbourCountOn A u ≤ 2)
    xs.length = high.length + low.length := by
  have h := List.length_eq_countP_add_countP (fun u => decide (3 ≤ G.neighbourCountOn A u)) (l := xs)
  have eq : (fun u => !decide (3 ≤ G.neighbourCountOn A u)) =
      (fun u => decide (G.neighbourCountOn A u ≤ 2)) := by
    funext u
    by_cases h : 3 ≤ G.neighbourCountOn A u
    · simp [h, show ¬ G.neighbourCountOn A u ≤ 2 by omega]
    · simp [h, show G.neighbourCountOn A u ≤ 2 by omega]
  simpa only [List.countP_eq_length_filter, decide_not, Bool.decide_coe, eq] using h

private theorem trim_nine {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin 9 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i) :
    ∃ kept, kept ⊆ xs ∧ kept.Nodup ∧ xs.length ≤ kept.length + 1 ∧ BoundedAttachments G A kept := by
  classical
  let high := xs.filter fun u => decide (3 ≤ G.neighbourCountOn A u)
  let low := xs.filter fun u => decide (G.neighbourCountOn A u ≤ 2)
  have hh (u) (hu : u ∈ high) : u ∈ xs ∧ 3 ≤ G.neighbourCountOn A u := by simpa [high] using hu
  have hl (u) (hu : u ∈ low) : u ∈ xs ∧ G.neighbourCountOn A u ≤ 2 := by simpa [low] using hu
  have one : high.length ≤ 1 := by
    cases he : high with
    | nil => simp
    | cons u tail =>
      have hsub : high ⊆ [u] := by
        intro v hv
        apply List.mem_singleton.mpr
        apply Classical.byContradiction
        intro hne
        have hu : u ∈ high := by simp [he]
        have impossible := (nine_pair havoid A hA hclique v u hne
          (hfresh v (hh v hv).1) (hfresh u (hh u hu).1) (by have := (hh v hv).2; omega)
          (by have := (hh u hu).2; omega)).1
        have := (hh v hv).2
        omega
      have hn : high.Nodup := List.Pairwise.filter _ hxs
      simpa only [he, List.length_singleton] using hn.length_le_of_subset hsub
  have pair (u) (hu : u ∈ low) (v) (hv : v ∈ low) (hne : u ≠ v) :
      attachmentUnion G A u v ≤ 3 := by
    have ulim := (hl u hu).2
    have vlim := (hl v hv).2
    by_cases h : 2 ≤ G.neighbourCountOn A u ∧ 2 ≤ G.neighbourCountOn A v
    · obtain ⟨e, q⟩ := nine_pair havoid A hA hclique u v hne
        (hfresh u (hl u hu).1) (hfresh v (hl v hv).1) h.1 h.2
      rw [union_of_subset (fun i => (q i).mpr), e]
      decide
    · have := union_le_add G A u v
      omega
  have budget := split_by_degree G A xs
  change xs.length = high.length + low.length at budget
  exact ⟨low, fun u h => (hl u h).1, List.Pairwise.filter _ hxs, by omega,
    fun u hu v hv h => Nat.le_trans (pair u hu v hv h) (by decide),
    fun u hu v hv _ _ h _ _ => Or.inl (pair u hu v hv h)⟩

private theorem trim_eight {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin 8 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i) :
    ∃ kept, kept ⊆ xs ∧ kept.Nodup ∧ xs.length ≤ kept.length + 2 ∧ BoundedAttachments G A kept := by
  classical
  let high := xs.filter fun u => decide (3 ≤ G.neighbourCountOn A u)
  let low := xs.filter fun u => decide (G.neighbourCountOn A u ≤ 2)
  have hh (u) (hu : u ∈ high) : u ∈ xs ∧ 3 ≤ G.neighbourCountOn A u := by simpa [high] using hu
  have hl (u) (hu : u ∈ low) : u ∈ xs ∧ G.neighbourCountOn A u ≤ 2 := by simpa [low] using hu
  have cert (u) (hu : u ∈ xs) (v) (hv : v ∈ xs) (w) (hw : w ∈ xs)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :=
    eight_triple havoid A hA hclique u v w huv huw hvw
      (hfresh u hu) (hfresh v hv) (hfresh w hw)
  by_cases many : ∃ u ∈ high, ∃ v ∈ high, ∃ w ∈ high, u ≠ v ∧ u ≠ w ∧ v ≠ w
  · obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := many
    obtain ⟨size, same, _⟩ := (cert u (hh u hu).1 v (hh v hv).1 w (hh w hw).1 huv huw hvw).1
      (hh u hu).2 (hh v hv).2 (hh w hw).2
    have sub (x) (hx : x ∈ xs) (hd : 2 ≤ G.neighbourCountOn A x) (i) :
        G.Adj x (A i) → G.Adj u (A i) := by
      by_cases hxu : x = u
      · subst x; exact id
      by_cases hxv : x = v
      · subst x; exact (same i).mpr
      exact (cert u (hh u hu).1 v (hh v hv).1 x hx huv (Ne.symm hxu) (Ne.symm hxv)).2.1 (hh u hu).2 same hd i
    have deg (x) (hx : x ∈ xs) : G.neighbourCountOn A x ≤ 3 := by
      by_cases h : 2 ≤ G.neighbourCountOn A x
      · have m := union_le_common_support (sub x hx h) (sub x hx h)
        rwa [union_of_subset (fun _ => id), size] at m
      · omega
    have pair (x) (hx : x ∈ xs) (y) (hy : y ∈ xs) :
        attachmentUnion G A x y ≤ 4 := by
      by_cases h : 2 ≤ G.neighbourCountOn A x ∧ 2 ≤ G.neighbourCountOn A y
      · have z := union_le_common_support (sub x hx h.1) (sub y hy h.2)
        omega
      · have := union_le_add G A x y
        have := deg x hx
        have := deg y hy
        omega
    have sameClass (x) (hx : x ∈ xs) (y) (hy : y ∈ xs)
        (h : (2 ≤ G.neighbourCountOn A x) ↔ (2 ≤ G.neighbourCountOn A y)) :
        attachmentUnion G A x y ≤ 3 := by
      by_cases he : 2 ≤ G.neighbourCountOn A x
      · exact size ▸ union_le_common_support (sub x hx he) (sub y hy (h.mp he))
      · have := union_le_add G A x y
        have hy' : ¬ 2 ≤ G.neighbourCountOn A y := fun hh => he (h.mpr hh)
        omega
    refine ⟨xs, fun _ h => h, hxs, by omega, fun x hx y hy _ => pair x hx y hy, ?_⟩
    intro x hx y hy z hz _ _ _
    by_cases eq : (2 ≤ G.neighbourCountOn A x) ↔ (2 ≤ G.neighbourCountOn A y)
    · exact Or.inl (sameClass x hx y hy eq)
    by_cases eq' : (2 ≤ G.neighbourCountOn A x) ↔ (2 ≤ G.neighbourCountOn A z)
    · exact Or.inr (Or.inl (sameClass x hx z hz eq'))
    · have eq'' : (2 ≤ G.neighbourCountOn A y) ↔ (2 ≤ G.neighbourCountOn A z) := by
        by_cases h : 2 ≤ G.neighbourCountOn A x
        · have ey : ¬ 2 ≤ G.neighbourCountOn A y := fun hy => eq ⟨fun _ => hy, fun _ => h⟩
          have ez : ¬ 2 ≤ G.neighbourCountOn A z := fun hz => eq' ⟨fun _ => hz, fun _ => h⟩
          simp [ey, ez]
        · have ey : 2 ≤ G.neighbourCountOn A y := Classical.byContradiction fun hy =>
            eq ⟨fun q => False.elim (h q), fun q => False.elim (hy q)⟩
          have ez : 2 ≤ G.neighbourCountOn A z := Classical.byContradiction fun hz =>
            eq' ⟨fun q => False.elim (h q), fun q => False.elim (hz q)⟩
          simp [ey, ez]
      exact Or.inr (Or.inr (sameClass y hy z hz eq''))
  · have few : high.length ≤ 2 := few_large (List.Pairwise.filter _ hxs) (by
      intro u hu v hv huv w hw
      apply Classical.byContradiction
      intro h
      exact many ⟨u, hu, v, hv, w, hw, huv, fun e => h (Or.inl e.symm), fun e => h (Or.inr e.symm)⟩)
    have budget := split_by_degree G A xs
    change xs.length = high.length + low.length at budget
    refine ⟨low, fun _ h => (hl _ h).1, List.Pairwise.filter _ hxs, by omega, ?_, ?_⟩
    · intro u hu v hv _
      have := union_le_add G A u v
      have := (hl u hu).2
      have := (hl v hv).2
      omega
    · intro u hu v hv w hw huv huw hvw
      exact (cert u (hl u hu).1 v (hl v hv).1 w (hl w hw).1 huv huw hvw).2.2
        (hl u hu).2 (hl v hv).2 (hl w hw).2

/-- Port of the clique insertion profiles from the archived attachment
certificate. Trimming loses at most the deficit from a ten-clique. -/
theorem trim_exterior_of_clique {G : Graph n} (havoid : ¬ ContainsC11 G)
    (A : Fin k → Fin n) (hk : 8 ≤ k) (hk' : k ≤ 10) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i) :
    ∃ kept, kept ⊆ xs ∧ kept.Nodup ∧ xs.length + k ≤ kept.length + 10 ∧
      BoundedAttachments G A kept := by
  have cases : k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨kept, sub, hn, size, h⟩ := trim_eight havoid A hA hclique xs hxs hfresh
    exact ⟨kept, sub, hn, by omega, h⟩
  · obtain ⟨kept, sub, hn, size, h⟩ := trim_nine havoid A hA hclique xs hxs hfresh
    exact ⟨kept, sub, hn, by omega, h⟩
  · have small (u : Fin n) (hu : u ∈ xs) := clique10_attachment_at_most_one havoid A hA hclique u (hfresh u hu)
    have pair (u) (hu : u ∈ xs) (v) (hv : v ∈ xs) : attachmentUnion G A u v ≤ 2 := by
      have := union_le_add G A u v
      have := small u hu
      have := small v hv
      omega
    exact ⟨xs, fun _ h => h, hxs, by omega, fun u hu v hv _ => by have := pair u hu v hv; omega,
      fun u hu v hv _ _ _ _ _ => Or.inl (by have := pair u hu v hv; omega)⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- Two disjoint blue cliques in a three-colouring with named colours. -/
structure BlueCliquePair (colour : EdgeColouring n) (red : Fin 3) (a b : Nat) where
  blue : Fin 3
  green : Fin 3
  red_ne_blue : red ≠ blue
  red_ne_green : red ≠ green
  blue_ne_green : blue ≠ green
  left : Fin a → Fin n
  right : Fin b → Fin n
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  left_clique : ∀ i j, i ≠ j → colour (left i) (left j) = blue
  right_clique : ∀ i j, i ≠ j → colour (right i) (right j) = blue


/-- The green cut in the order-eighteen reduction misses at most one edge. -/
structure Stable18Core (colour : EdgeColouring n) (red : Fin 3) (a b : Nat)
    extends BlueCliquePair colour red a b where
  defectLeft : Fin a
  defectRight : Fin b
  cross : ∀ i j, i ≠ defectLeft ∨ j ≠ defectRight → colour (left i) (right j) = green

/-- The 7+10 split absorbs the exceptional vertex on the seven side.
The 8+9 split supplies its two cliques directly. -/
theorem stable18_core (colour : EdgeColouring n) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3) (stable : Fin 18 → Fin n)
    (hinj : Function.Injective stable)
    (hind : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    Nonempty (Stable18Core colour red 8 10) ∨ Nonempty (Stable18Core colour red 8 9) := by
  classical
  obtain ⟨T, _⟩ := stable_two_colouring_on colour hsym havoid red stable hinj hind
  obtain ⟨a, b, S, orders, joins⟩ :=
    two_colour_stability_seventeen_eighteen (by decide) (by decide) T.paint T.symmetric T.no_cycle
  obtain ⟨_, shapes⟩ := orders.resolve_left (fun h => (by decide : (18 : Nat) ≠ 17) h.1)
  let blue := T.colours S.colour
  let green := T.colours (!S.colour)
  have hrb : red ≠ blue := (T.not_red _).symm
  have hrg : red ≠ green := (T.not_red _).symm
  have dif : S.colour ≠ !S.colour := by cases S.colour <;> decide
  have hbg : blue ≠ green := fun h => dif (T.colours_injective h)
  have lift {i j : Fin 18} {c : Bool} (hne : i ≠ j) (he : T.paint i j = c) :
      colour (T.vertices i) (T.vertices j) = T.colours c :=
    (T.edge i j hne).trans (congrArg _ he)
  have cross (i j) : colour (T.vertices (S.left i)) (T.vertices (S.right j)) = green :=
    lift (S.disjoint i j) (S.cross i j)
  have clL (i j) (hne : i ≠ j) : colour (T.vertices (S.left i)) (T.vertices (S.left j)) = blue :=
    lift (fun he => hne (S.left_injective he)) (S.left_clique i j hne)
  have clR (i j) (hne : i ≠ j) : colour (T.vertices (S.right i)) (T.vertices (S.right j)) = blue :=
    lift (fun he => hne (S.right_injective he)) (S.right_clique i j hne)
  rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    let B : Fin 10 → Fin n := T.vertices ∘ S.right
    let q := T.vertices S.outside
    let A : Fin 8 → Fin n := Fin.lastCases q (T.vertices ∘ S.left)
    have fresh (i : Fin 7) : (T.vertices ∘ S.left) i ≠ q :=
      fun h => S.left_fresh i (T.injective h)
    have hA : Function.Injective A := injective_lastCases q (T.injective.comp S.left_injective) fresh
    have hB : Function.Injective B := T.injective.comp S.right_injective
    have hq (j : Fin 10) : q ≠ B j := fun h => S.right_fresh j (T.injective h.symm)
    have disj (i : Fin 8) (j : Fin 10) : A i ≠ B j := by
      induction i using Fin.lastCases
      · exact hq j
      · rename_i i
        simp only [A, Fin.lastCases_castSucc, B, Function.comp_apply]
        exact fun he => S.disjoint i j (T.injective he)
    have attach := (joins.resolve_right (by omega)).2
    have clA (i j : Fin 8) (hne : i ≠ j) : colour (A i) (A j) = blue := by
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · exact False.elim (hne rfl)
      · rename_i j
        simpa only [A, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply, q] using
          lift (Ne.symm (S.left_fresh j)) (attach j)
      · rename_i i
        rw [hsym]
        simpa only [A, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply, q] using
          lift (Ne.symm (S.left_fresh i)) (attach i)
      · simpa only [A, Fin.lastCases_castSucc, Function.comp_apply] using
          clL _ _ (fun h => hne (congrArg Fin.castSucc h))
    let G := colourGraph colour hsym blue
    have unique := clique10_attachment_unique
      (fun he => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨blue, he⟩))
      B hB (fun i j h => ⟨fun e => h (hB e), clR i j h⟩) q hq
    obtain ⟨bad, only⟩ : ∃ bad : Fin 10, ∀ j, j ≠ bad → ¬ G.Adj q (B j) := by
      by_cases existsBlue : ∃ j, G.Adj q (B j)
      · obtain ⟨j, hj⟩ := existsBlue
        exact ⟨j, fun k hk he => hk (unique k j he hj)⟩
      · exact ⟨0, fun j _ he => existsBlue ⟨j, he⟩⟩
    refine ⟨⟨⟨blue, green, hrb, hrg, hbg, A, B, hA, hB, disj, clA, clR⟩,
      Fin.last 7, bad, fun i j he => ?_⟩⟩
    induction i using Fin.lastCases with
    | last =>
      have hdiff : T.paint S.outside (S.right j) ≠ S.colour := fun hb =>
        only j (he.resolve_left (fun hn => hn rfl)) ⟨hq j, lift (Ne.symm (S.right_fresh j)) hb⟩
      have hgreen : ∀ c d : Bool, c ≠ d → c = !d := by decide
      exact lift (Ne.symm (S.right_fresh j)) (hgreen _ _ hdiff)
    | cast i => simpa only [A, Fin.lastCases_castSucc, Function.comp_apply, B] using cross i j
  · right
    exact ⟨⟨⟨blue, green, hrb, hrg, hbg, T.vertices ∘ S.left, T.vertices ∘ S.right,
      T.injective.comp S.left_injective, T.injective.comp S.right_injective,
      fun i j he => S.disjoint i j (T.injective he), clL, clR⟩, 0, 0, fun i j _ => cross i j⟩⟩


theorem eight_path_avoiding_opposite {G : Graph n}
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (excluded : Fin b) (cut : ∀ i j, j ≠ excluded → G.Adj (A i) (B j))
    (u v : Fin a) (huv : u ≠ v) :
    ∃ path : G.SimplePath 8 (A u) (A v),
      ∀ i, (∃ j, path.vertex i = A j) ∨ (∃ j, path.vertex i = B j) := by
  let complete : Graph a := ⟨(· ≠ ·), Ne.symm, fun _ h => h rfl⟩
  obtain ⟨left, _⟩ := complete.clique_paths (length := 4) id (fun _ _ h => h) (fun _ _ h => h)
    u v huv (by decide) (by omega)
  obtain ⟨right, hinj, hf⟩ := choose_indices (s := 4) [excluded] (by simp; omega)
  have hf' (i) : right i ≠ excluded := fun h => hf i (List.mem_singleton.mpr h)
  obtain ⟨path, hmem⟩ := G.alternatingPath_of_representatives B (A ∘ left.vertex)
    hB (hA.comp left.injective) (fun _ _ => hdisj _ _) right hinj (by
      intro i
      simpa [Graph.commonProfile, Graph.neighbourProfile] using
        And.intro (cut (left.vertex i.castSucc) (right i) (hf' i))
          (cut (left.vertex i.succ) (right i) (hf' i)))
  have first : left.vertex 0 = u := left.first
  have last : left.vertex (Fin.last 4) = v := left.last
  rw [← congrArg A first, ← congrArg A last]
  exact ⟨path, fun i => (hmem i).imp (fun ⟨j, h⟩ => ⟨left.vertex j, h⟩) id⟩

theorem no_edge_across_eight_path {G : Graph n} (hG : ¬ ContainsC11 G)
    {a b u v : Fin n} (p : G.SimplePath 8 a b)
    (hu : ∀ i, p.vertex i ≠ u) (hv : ∀ i, p.vertex i ≠ v)
    (hau : G.Adj a u) (hbv : G.Adj b v) : ¬ G.Adj u v := by
  intro huv
  let q := p.snoc v hv hbv
  have hf (i : Fin 10) : q.vertex i ≠ u := by
    induction i using Fin.lastCases with
    | last => simpa only [q.last] using (fun e : v = u => G.loopless u (e ▸ huv))
    | cast i => simpa only [q, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using hu i
  exact hG (containsC11_of_ten_path (q.snoc u hf (G.symmetric huv)) (G.symmetric hau))

private theorem countP_cover_four (l : List α) (p q r s : α → Bool)
    (cover : ∀ i ∈ l, p i = true ∨ q i = true ∨ r i = true ∨ s i = true) :
    l.length ≤ l.countP p + l.countP q + l.countP r + l.countP s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := cover a (by simp)
    have t := ih (fun i hi => cover i (List.mem_cons_of_mem _ hi))
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> cases hs : s a <;> simp_all <;> omega

private theorem red_common_of_blue_union {colour : EdgeColouring n}
    (hsym : ∀ u v, colour u v = colour v u) (red blue green : Fin 3)
    (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (A : Fin k → Fin n) (u v : Fin n) (hu : ∀ i, u ≠ A i) (hv : ∀ i, v ≠ A i) :
    let R := colourGraph colour hsym red
    let B := colourGraph colour hsym blue
    let G := colourGraph colour hsym green
    k ≤ R.commonNeighbourCountOn A u v + attachmentUnion B A u v +
      G.neighbourCountOn A u + G.neighbourCountOn A v := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym blue
  let G := colourGraph colour hsym green
  have different : ∀ c : Fin 3, c = red ∨ c = blue ∨ c = green :=
    (by decide : ∀ r b g : Fin 3, r ≠ b → r ≠ g → b ≠ g → ∀ c, c = r ∨ c = b ∨ c = g)
      red blue green hrb hrg hbg
  have cover (i : Fin k) :
      (R.Adj u (A i) ∧ R.Adj v (A i)) ∨ (B.Adj u (A i) ∨ B.Adj v (A i)) ∨
        G.Adj u (A i) ∨ G.Adj v (A i) := by
    rcases different (colour u (A i)) with h₁ | h₁ | h₁
    · rcases different (colour v (A i)) with h₂ | h₂ | h₂
      · exact Or.inl ⟨⟨hu i, h₁⟩, ⟨hv i, h₂⟩⟩
      · exact Or.inr (Or.inl (Or.inr ⟨hv i, h₂⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hv i, h₂⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hu i, h₁⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hu i, h₁⟩))
  have h := countP_cover_four (List.finRange k) (R.commonProfile A u v)
    (fun i => B.neighbourProfile A u i || B.neighbourProfile A v i)
    (G.neighbourProfile A u) (G.neighbourProfile A v) (by
      intro i _
      simpa only [Graph.commonProfile, Graph.neighbourProfile, Bool.and_eq_true_iff,
        Bool.or_eq_true_iff, decide_eq_true_eq] using cover i)
  change k ≤ (List.finRange k).countP (R.commonProfile A u v) +
    (List.finRange k).countP (fun i => B.neighbourProfile A u i || B.neighbourProfile A v i) +
    (List.finRange k).countP (G.neighbourProfile A u) +
    (List.finRange k).countP (G.neighbourProfile A v)
  simpa only [List.length_finRange] using h

private def swapLabel (a b i : Fin k) : Fin k := if i = a then b else if i = b then a else i

private theorem swapLabel_inv (a b i : Fin k) : swapLabel a b (swapLabel a b i) = i := by
  by_cases h : a = b
  · subst b
    by_cases hi : i = a <;> simp [swapLabel, hi]
  · by_cases hi : i = a
    · subst i; simp [swapLabel, Ne.symm h]
    · by_cases hj : i = b
      · subst i; simp [swapLabel, hi]
      · simp [swapLabel, hi, hj]

private theorem swapLabel_inj (a b : Fin k) : Function.Injective (swapLabel a b) :=
  fun i j h => (swapLabel_inv a b i).symm.trans ((congrArg (swapLabel a b) h).trans (swapLabel_inv a b j))

/-- One gap supplies five representatives, the other ordinary gaps four,
and the first gap may have just three. Choose the largest gap last. -/
private theorem five_representatives (G : Graph n) (A : Fin a → Fin n) (f : Fin 6 → Fin n)
    (fallback : ∀ i : Fin 5, i ≠ 0 → 4 ≤ G.commonNeighbourCountOn A (f i.castSucc) (f i.succ))
    (first : 3 ≤ G.commonNeighbourCountOn A (f 0) (f 1))
    (good : ∃ i : Fin 5, i ≠ 0 ∧ 5 ≤ G.commonNeighbourCountOn A (f i.castSucc) (f i.succ)) :
    ∃ chosen : Fin 5 → Fin a, Function.Injective chosen ∧
      ∀ i, G.commonProfile A (f i.castSucc) (f i.succ) (chosen i) = true := by
  classical
  obtain ⟨i, hi, h5⟩ := good
  let σ := swapLabel i (4 : Fin 5)
  let a' (j : Fin 5) := f (σ j).castSucc
  let b' (j : Fin 5) := f (σ j).succ
  have hzero : σ 0 = 0 := by simp [σ, swapLabel, Ne.symm hi]
  have hlast : σ 4 = i := by
    by_cases h : (4 : Fin 5) = i <;> simp [σ, swapLabel, h]
  obtain ⟨pick, inj, use⟩ := G.commonNeighbour_representatives A a' b' (by
    intro j
    change j.val < G.commonNeighbourCountOn A (f (σ j).castSucc) (f (σ j).succ)
    by_cases j0 : j = 0
    · subst j
      rw [hzero]
      exact Nat.lt_of_lt_of_le (by decide) first
    by_cases j4 : j = 4
    · subst j
      rw [hlast]
      exact Nat.lt_of_lt_of_le (by decide) h5
    · have nd : σ j ≠ 0 := fun h => j0 (swapLabel_inj i 4 (h.trans hzero.symm))
      have h := fallback (σ j) nd
      have hj := j.isLt
      have ne : j.val ≠ 4 := fun h => j4 (Fin.ext h)
      omega)
  refine ⟨pick ∘ σ, inj.comp (swapLabel_inj i 4), fun j => ?_⟩
  have h := use (σ j)
  have e : σ (σ j) = j := swapLabel_inv i 4 j
  simpa [a', b', e, Graph.commonProfile, Graph.neighbourProfile] using h

private def sixOrder (swap : Bool) (i : Fin 6) : Fin 6 :=
  if swap then swapLabel 2 3 i else i

private theorem sixOrder_injective (swap : Bool) : Function.Injective (sixOrder swap) := by
  cases swap
  · exact fun _ _ h => h
  · exact swapLabel_inj 2 3

private theorem sixOrder_ends : ∀ flag, sixOrder flag 0 = 0 ∧ sixOrder flag 1 = 1 ∧
    sixOrder flag 5 = 5 := by decide

/-- Order four distinct interior vertices so that a pair with a large
intersection is consecutive, then choose the five red representatives. -/
private theorem ten_path_in_group (R : Graph n) (A : Fin a → Fin n) (hA : Function.Injective A)
    (xs : List (Fin n)) (hxs : xs.Nodup) (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i)
    (common : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → 4 ≤ R.commonNeighbourCountOn A u v)
    (triple : ∀ u ∈ xs, ∀ v ∈ xs, ∀ w ∈ xs, u ≠ v → u ≠ w → v ≠ w →
      5 ≤ R.commonNeighbourCountOn A u v ∨ 5 ≤ R.commonNeighbourCountOn A u w ∨
        5 ≤ R.commonNeighbourCountOn A v w)
    (u v : Fin n) (hv : v ∈ xs) (huv : u ≠ v) (huf : ∀ i, u ≠ A i)
    (size : 6 ≤ xs.length ∨ (u ∉ xs ∧ 5 ≤ xs.length))
    (start : ∀ x ∈ xs, u ≠ x → 3 ≤ R.commonNeighbourCountOn A u x) :
    ∃ path : R.SimplePath 10 u v, ∀ i, path.vertex i = u ∨ path.vertex i ∈ xs ∨ ∃ j, path.vertex i = A j := by
  classical
  let rest := (xs.erase v).erase u
  have len : 4 ≤ rest.length := by
    have hv' : (xs.erase v).length = xs.length - 1 := by simp [hv]
    rcases size with h | ⟨h, hs⟩
    · simp only [rest, List.length_erase, hv']
      split <;> omega
    · have hn : u ∉ xs.erase v := fun h' => h (List.mem_of_mem_erase h')
      simp [rest, List.length_erase, hn, hv']; omega
  have nd : rest.Nodup := (hxs.erase _).erase _
  let interior (i : Fin 4) := inList rest ⟨i.val, by omega⟩
  have intInj : Function.Injective interior := fun _ _ e =>
    Fin.ext (congrArg (fun j : Fin rest.length => j.val) (inList_injective rest nd e))
  have intMem (i : Fin 4) : interior i ∈ rest := inList_mem _ _
  have intCore (i : Fin 4) : interior i ∈ xs := List.mem_of_mem_erase (List.mem_of_mem_erase (intMem i))
  have intU (i : Fin 4) : interior i ≠ u := ((hxs.erase v).mem_erase_iff.mp (intMem i)).1
  have intV (i : Fin 4) : interior i ≠ v := (hxs.mem_erase_iff.mp (List.mem_of_mem_erase (intMem i))).1
  let tail : Fin 5 → Fin n := Fin.lastCases v interior
  let f : Fin 6 → Fin n := Fin.cases u tail
  have head_fresh (i : Fin 5) : tail i ≠ u := by
    induction i using Fin.lastCases with
    | last => exact Ne.symm huv
    | cast i => simpa [tail] using intU i
  have hf : Function.Injective f := by
    intro i j e
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (head_fresh j e.symm)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact False.elim (head_fresh i e)
      | succ j =>
        exact congrArg Fin.succ (injective_lastCases v intInj intV (show tail i = tail j from e))
  have fm (i : Fin 6) (hi : i ≠ 0) : f i ∈ xs := by
    induction i using Fin.cases with
    | zero => contradiction
    | succ j =>
      induction j using Fin.lastCases with
      | last => exact hv
      | cast j => simpa [f, tail] using intCore j
  obtain ⟨flag, gap, hgap, good⟩ :
      ∃ (flag : Bool) (gap : Fin 5), gap ≠ 0 ∧
        5 ≤ R.commonNeighbourCountOn A (f (sixOrder flag gap.castSucc)) (f (sixOrder flag gap.succ)) := by
    rcases triple (interior 0) (intCore 0) (interior 1) (intCore 1) (interior 2) (intCore 2)
      (fun h => (by decide : (0 : Fin 4) ≠ 1) (intInj h))
      (fun h => (by decide : (0 : Fin 4) ≠ 2) (intInj h))
      (fun h => (by decide : (1 : Fin 4) ≠ 2) (intInj h)) with h | h | h
    · exact ⟨false, 1, by decide, h⟩
    · exact ⟨true, 1, by decide, h⟩
    · exact ⟨false, 2, by decide, h⟩
  let f' := f ∘ sixOrder flag
  have fn : Function.Injective f' := hf.comp (sixOrder_injective flag)
  have f'0 : f' 0 = u := by simp [f', f, (sixOrder_ends flag).1]
  have f'5 : f' (Fin.last 5) = v := by
    change f (sixOrder flag 5) = v
    rw [(sixOrder_ends flag).2.2]
    rfl
  have fm' (i : Fin 6) (hi : i ≠ 0) :=
    fm (sixOrder flag i) (fun e => hi (sixOrder_injective flag (e.trans (sixOrder_ends flag).1.symm)))
  have ff (i) (j) : f' i ≠ A j := by
    by_cases h : i = 0
    · rw [h, f'0]; exact huf j
    · exact hfresh _ (fm' i h) j
  obtain ⟨chosen, inj, use⟩ := five_representatives R A f' (by
    intro i hi
    have hn : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
    exact common _ (fm' _ (fun e => hi (Fin.ext (congrArg (fun j : Fin 6 => j.val) e)))) _
      (fm' _ (fun e => by have h := congrArg (fun j : Fin 6 => j.val) e; simp at h)) (fun e => hn (fn e))) (by
    rw [f'0]
    exact start _ (fm' 1 (by decide)) (fun e => (by decide : (0 : Fin 6) ≠ 1) (fn (f'0.trans e))))
    ⟨gap, hgap, good⟩
  obtain ⟨path, mem⟩ := R.alternatingPath_of_representatives A f' hA fn ff chosen inj use
  rw [← f'0, ← f'5]
  refine ⟨path, fun i => ?_⟩
  rcases mem i with ⟨j, hj⟩ | h
  · by_cases eq : j = 0
    · exact Or.inl (hj.trans (congrArg f' eq))
    · exact Or.inr (Or.inl (hj ▸ fm' j eq))
  · exact Or.inr (Or.inr h)


theorem append_two_edges {G : Graph n} {a b u v : Fin n}
    (p : G.SimplePath d a b) (hu : ∀ i, p.vertex i ≠ u) (hv : ∀ i, p.vertex i ≠ v)
    (uv : G.Adj u v) (bu : G.Adj b u) :
    ∃ q : G.SimplePath (d + 2) a v,
      ∀ i, q.vertex i = u ∨ q.vertex i = v ∨ ∃ j, q.vertex i = p.vertex j := by
  let p' := p.snoc u hu bu
  have h' (i : Fin (d + 2)) : p'.vertex i ≠ v := by
    induction i using Fin.lastCases with
    | last => rw [p'.last]; exact fun h => G.loopless v (h ▸ uv)
    | cast i => simpa only [p', Graph.SimplePath.snoc, Fin.lastCases_castSucc] using hv i
  let q := p'.snoc v h' uv
  refine ⟨q, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => exact Or.inr (Or.inl q.last)
  | cast i =>
    simp only [q, Graph.SimplePath.snoc, Fin.lastCases_castSucc]
    induction i using Fin.lastCases with
    | last => exact Or.inl p'.last
    | cast i => exact Or.inr (Or.inr ⟨i, by simp only [p', Graph.SimplePath.snoc, Fin.lastCases_castSucc]⟩)

/-- Once 21 eligible vertices are assigned to sides, red paths through the
two cliques force a red stable of size 21. -/
private theorem exterior_groups_contradiction
    {colour : EdgeColouring 41} (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) {red blue green : Fin 3}
    (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (A : Fin a → Fin 41) (B : Fin b → Fin 41) (ha : 8 ≤ a) (hb : 8 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hAB : ∀ i j, A i ≠ B j)
    (X Y : List (Fin 41)) (hnX : X.Nodup) (hnY : Y.Nodup)
    (hXY : ∀ u ∈ X, u ∉ Y) (total : X.length + Y.length = 21)
    (majority : 11 ≤ X.length)
    (hXA : ∀ u ∈ X, ∀ i, u ≠ A i) (hXB : ∀ u ∈ X, ∀ i, u ≠ B i)
    (hYA : ∀ u ∈ Y, ∀ i, u ≠ A i) (hYB : ∀ u ∈ Y, ∀ i, u ≠ B i)
    (attA : BoundedAttachments (colourGraph colour hsym blue) A X)
    (attB : BoundedAttachments (colourGraph colour hsym blue) B (X ++ Y))
    (greenX : ∀ u ∈ X, ∀ i, ¬ (colourGraph colour hsym green).Adj u (A i))
    (greenY : ∀ u ∈ Y, ∀ i, ¬ (colourGraph colour hsym green).Adj u (B i))
    (gPath : ∀ i j, i ≠ j → ∃ p : (colourGraph colour hsym green).SimplePath 8 (B i) (B j),
      ∀ k, (∃ l, p.vertex k = A l) ∨ ∃ l, p.vertex k = B l) : False := by
  classical
  let R := colourGraph colour hsym red
  let C := colourGraph colour hsym blue
  let G := colourGraph colour hsym green
  have noCycle (c : Fin 3) : ¬ ContainsC11 (colourGraph colour hsym c) :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  have g0X (u) (hu : u ∈ X) : G.neighbourCountOn A u = 0 :=
    (G.neighbourCountOn_eq_zero A u).mpr (greenX u hu)
  have g0Y (u) (hu : u ∈ Y) : G.neighbourCountOn B u = 0 :=
    (G.neighbourCountOn_eq_zero B u).mpr (greenY u hu)
  have commonX (u) (hu : u ∈ X) (v) (hv : v ∈ X) (hne : u ≠ v) :
      4 ≤ R.commonNeighbourCountOn A u v := by
    have h := red_common_of_blue_union hsym red blue green hrb hrg hbg A u v (hXA u hu) (hXA v hv)
    change a ≤ R.commonNeighbourCountOn A u v + attachmentUnion C A u v +
      G.neighbourCountOn A u + G.neighbourCountOn A v at h
    have bound : attachmentUnion C A u v ≤ 4 := attA.1 u hu v hv hne
    rw [g0X u hu, g0X v hv] at h
    omega
  have goodX (u) (hu : u ∈ X) (v) (hv : v ∈ X) (w) (hw : w ∈ X)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
      5 ≤ R.commonNeighbourCountOn A u v ∨ 5 ≤ R.commonNeighbourCountOn A u w ∨
        5 ≤ R.commonNeighbourCountOn A v w := by
    have one (x) (hx : x ∈ X) (y) (hy : y ∈ X) (h5 : attachmentUnion C A x y ≤ 3) :
        5 ≤ R.commonNeighbourCountOn A x y := by
      have h := red_common_of_blue_union hsym red blue green hrb hrg hbg A x y (hXA x hx) (hXA y hy)
      change a ≤ R.commonNeighbourCountOn A x y + attachmentUnion C A x y +
        G.neighbourCountOn A x + G.neighbourCountOn A y at h
      rw [g0X x hx, g0X y hy] at h
      omega
    rcases attA.2 u hu v hv w hw huv huw hvw with h | h | h
    · exact Or.inl (one u hu v hv h)
    · exact Or.inr (Or.inl (one u hu w hw h))
    · exact Or.inr (Or.inr (one v hv w hw h))
  have extraX (u) (hu : u ∈ X) (v) (hv : v ∈ X) (hne : u ≠ v) :
      3 ≤ R.commonNeighbourCountOn A u v := Nat.le_trans (by decide) (commonX u hu v hv hne)
  have redX (u) (hu : u ∈ X) (v) (hv : v ∈ X) : ¬ R.Adj u v := by
    intro he
    obtain ⟨p, _⟩ := ten_path_in_group R A hA X hnX hXA commonX goodX u v hv
      (fun e => R.loopless v (e ▸ he)) (hXA u hu) (Or.inl (by omega)) (extraX u hu)
    exact noCycle red (containsC11_of_ten_path p (R.symmetric he))
  let W := X.filter fun u => decide (G.neighbourCountOn B u ≤ 1)
  let Z := X.filter fun u => decide (2 ≤ G.neighbourCountOn B u)
  have inW (u) (hu : u ∈ W) : u ∈ X ∧ G.neighbourCountOn B u ≤ 1 := by simpa [W] using hu
  have inZ (u) (hu : u ∈ Z) : u ∈ X ∧ 2 ≤ G.neighbourCountOn B u := by simpa [Z] using hu
  have Znd : Z.Nodup := List.Pairwise.filter _ hnX
  have Wnd : W.Nodup := List.Pairwise.filter _ hnX
  have eqSize : X.length = W.length + Z.length := by
    have eq : (fun u => !decide (G.neighbourCountOn B u ≤ 1)) =
        (fun u => decide (2 ≤ G.neighbourCountOn B u)) := by
      funext u
      by_cases h : G.neighbourCountOn B u ≤ 1
      · simp [h, show ¬ 2 ≤ G.neighbourCountOn B u by omega]
      · simp [h, show 2 ≤ G.neighbourCountOn B u by omega]
    simpa only [W, Z, List.countP_eq_length_filter, decide_not, Bool.decide_coe, eq] using
      List.length_eq_countP_add_countP (fun u => decide (G.neighbourCountOn B u ≤ 1)) (l := X)
  have Zmax : Z.length ≤ 10 := by
    apply Classical.byContradiction
    intro tooBig
    apply noCycle blue (containsC11_of_clique_list Z Znd (by omega) ?_)
    intro u hu v hv hne
    apply adj_blue_of_no_red_green hrb hrg hbg hne (redX u (inZ u hu).1 v (inZ v hv).1)
    obtain ⟨i, hui, _⟩ := G.exists_neighbourOn_avoiding B u [] (by simp; have := (inZ u hu).2; omega)
    obtain ⟨j, hvj, different⟩ := G.exists_neighbourOn_avoiding B v [i] (by simp; exact (inZ v hv).2)
    obtain ⟨p, pin⟩ := gPath i j (fun e => different (List.mem_singleton.mpr e.symm))
    exact no_edge_across_eight_path (noCycle green) p (fun k e => by
      rcases pin k with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact hXA u (inZ u hu).1 l (e.symm.trans hl)
      · exact hXB u (inZ u hu).1 l (e.symm.trans hl)) (fun k e => by
      rcases pin k with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact hXA v (inZ v hv).1 l (e.symm.trans hl)
      · exact hXB v (inZ v hv).1 l (e.symm.trans hl)) (G.symmetric hui) (G.symmetric hvj)
  have bridge (w) (hw : w ∈ W) (y) (hy : y ∈ Y) :
      3 ≤ R.commonNeighbourCountOn B w y := by
    have h := red_common_of_blue_union hsym red blue green hrb hrg hbg B w y
      (hXB w (inW w hw).1) (hYB y hy)
    change b ≤ R.commonNeighbourCountOn B w y + attachmentUnion C B w y +
      G.neighbourCountOn B w + G.neighbourCountOn B y at h
    rw [g0Y y hy] at h
    have e : attachmentUnion C B w y ≤ 4 := attB.1 w (List.mem_append_left _ (inW w hw).1) y (List.mem_append_right _ hy)
      (fun he => hXY w (inW w hw).1 (he ▸ hy))
    have := (inW w hw).2
    omega
  have bridge' (w) (hw : w ∈ W) (y) (hy : y ∈ Y) :
      3 ≤ R.commonNeighbourCountOn B y w := by
    have h : R.commonNeighbourCountOn B y w = R.commonNeighbourCountOn B w y := by
      unfold Graph.commonNeighbourCountOn
      congr 1
      funext i
      exact Bool.and_comm _ _
    rw [h]
    exact bridge w hw y hy
  have noCross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (w) (hw : w ∈ W) (hxw : x ≠ w) :
      ¬ R.Adj x y := by
    intro he
    obtain ⟨i, hwi, hyi, _⟩ := R.exists_commonNeighbourOn_avoiding B w y [] (by
      simp; have := bridge w hw y hy; omega)
    obtain ⟨p, mp⟩ := R.alternating_path_in_list A hA X hnX hXA (by omega)
      commonX x w hx (inW w hw).1 hxw (show 0 < 4 by decide)
    obtain ⟨q, _⟩ := append_two_edges p (u := B i) (v := y) (fun j e => by
      rcases mp j with m | ⟨k, hk⟩
      · exact hXB _ m i e
      · exact hAB k i (hk.symm.trans e)) (fun j e => by
      rcases mp j with m | ⟨k, hk⟩
      · exact hXY _ m (e ▸ hy)
      · exact hYA y hy k (e.symm.trans hk)) (R.symmetric hyi) hwi
    exact noCycle red (containsC11_of_ten_path q (R.symmetric he))
  have manyOrOne : (∃ w₁ ∈ W, ∃ w₂ ∈ W, w₁ ≠ w₂) ∨ ∃ w, W = [w] := by
    have positive : 0 < W.length := by omega
    cases hw : W with
    | nil => simp [hw] at positive
    | cons w tail =>
      cases tail with
      | nil => exact Or.inr ⟨w, rfl⟩
      | cons z tail =>
        exact Or.inl ⟨w, by simp, z, by simp,
          fun e => (List.nodup_cons.mp (hw ▸ Wnd)).1 (by simp [e])⟩
  have firstPart (u) (hu : u ∈ X) (v) (hv : v ∈ X) : ¬ R.Adj u v := redX u hu v hv
  have joinIndependent :
      (∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ R.Adj u v) := by
    rcases manyOrOne with ⟨w₁, h₁, w₂, h₂, nw⟩ | ⟨w, only⟩
    · constructor
      · intro x hx y hy
        by_cases h : x = w₁
        · exact noCross x hx y hy w₂ h₂ (fun he => nw (h.symm.trans he))
        · exact noCross x hx y hy w₁ h₁ h
      · intro y₁ hy₁ y₂ hy₂ edge
        have ny : y₁ ≠ y₂ := fun h => R.loopless y₂ (h ▸ edge)
        obtain ⟨j₂, wj₂, yj₂, _⟩ := R.exists_commonNeighbourOn_avoiding B w₂ y₂ [] (by
          simp; have := bridge w₂ h₂ y₂ hy₂; omega)
        obtain ⟨j₁, wj₁, yj₁, fresh⟩ := R.exists_commonNeighbourOn_avoiding B w₁ y₁ [j₂] (by
          simp; have := bridge w₁ h₁ y₁ hy₁; omega)
        have nj : j₂ ≠ j₁ := fun e => fresh (List.mem_singleton.mpr e.symm)
        obtain ⟨p, pm⟩ := R.alternating_path_in_list A hA X hnX hXA (by omega)
          (fun x hx y hy h => Nat.le_trans (by decide : 3 ≤ 4) (commonX x hx y hy h))
          w₁ w₂ (inW w₁ h₁).1 (inW w₂ h₂).1 nw (show 0 < 3 by decide)
        have noB (j : Fin b) (i) : p.vertex i ≠ B j := fun e => by
          rcases pm i with h | ⟨k, hk⟩
          · exact hXB _ h j e
          · exact hAB k j (hk.symm.trans e)
        have noY (y) (hy : y ∈ Y) (i) : p.vertex i ≠ y := fun e => by
          rcases pm i with h | ⟨k, hk⟩
          · exact hXY _ h (e ▸ hy)
          · exact hYA _ hy k (e.symm.trans hk)
        obtain ⟨q, qm⟩ := append_two_edges p (noB j₂) (noY y₂ hy₂) (R.symmetric yj₂) wj₂
        obtain ⟨r, _⟩ := append_two_edges q.reverse (u := B j₁) (v := y₁) (fun i he => by
          rcases qm i.rev with e | e | ⟨k, e⟩
          · exact nj (hB (e.symm.trans he))
          · exact hYB y₂ hy₂ j₁ (e.symm.trans he)
          · exact noB j₁ k (e.symm.trans he)) (fun i he => by
          rcases qm i.rev with e | e | ⟨k, e⟩
          · exact hYB y₁ hy₁ j₂ (he.symm.trans e)
          · exact ny (he.symm.trans e)
          · exact noY y₁ hy₁ k (e.symm.trans he)) (R.symmetric yj₁) wj₁
        exact noCycle red (containsC11_of_ten_path r edge)
    · have hw : w ∈ W := by simp [only]
      have sizeY : Y.length = 10 := by
        have h : W.length = 1 := by simp [only]
        omega
      have commonY (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) (hne : u ≠ v) :
          4 ≤ R.commonNeighbourCountOn B u v := by
        have h := red_common_of_blue_union hsym red blue green hrb hrg hbg B u v (hYB u hu) (hYB v hv)
        change b ≤ R.commonNeighbourCountOn B u v + attachmentUnion C B u v +
          G.neighbourCountOn B u + G.neighbourCountOn B v at h
        have bound : attachmentUnion C B u v ≤ 4 := attB.1 u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) hne
        rw [g0Y u hu, g0Y v hv] at h
        omega
      have goodY (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) (z) (hz : z ∈ Y)
          (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
          5 ≤ R.commonNeighbourCountOn B u v ∨ 5 ≤ R.commonNeighbourCountOn B u z ∨
            5 ≤ R.commonNeighbourCountOn B v z := by
        have one (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) (hu : attachmentUnion C B x y ≤ 3) :
            5 ≤ R.commonNeighbourCountOn B x y := by
          have h := red_common_of_blue_union hsym red blue green hrb hrg hbg B x y (hYB x hx) (hYB y hy)
          change b ≤ R.commonNeighbourCountOn B x y + attachmentUnion C B x y +
            G.neighbourCountOn B x + G.neighbourCountOn B y at h
          rw [g0Y x hx, g0Y y hy] at h
          omega
        rcases attB.2 u (List.mem_append_right _ hu) v (List.mem_append_right _ hv)
          z (List.mem_append_right _ hz) huv huz hvz with h | h | h
        · exact Or.inl (one u hu v hv h)
        · exact Or.inr (Or.inl (one u hu z hz h))
        · exact Or.inr (Or.inr (one v hv z hz h))
      constructor
      · intro x hx y hy
        by_cases h : x = w
        · subst x
          intro e
          have nw : w ∉ Y := hXY w (inW w hw).1
          obtain ⟨p, _⟩ := ten_path_in_group R B hB Y hnY hYB commonY goodY
            w y hy (fun e => nw (e ▸ hy)) (hXB _ (inW w hw).1) (Or.inr ⟨nw, by omega⟩)
            (fun y hy _ => bridge w hw y hy)
          exact noCycle red (containsC11_of_ten_path p (R.symmetric e))
        · exact noCross x hx y hy w hw h
      · intro u hu v hv edge
        obtain ⟨p, _⟩ := ten_path_in_group R B hB Y hnY hYB commonY goodY u v hv
          (fun e => R.loopless v (e ▸ edge)) (hYB u hu) (Or.inl (by omega))
          (fun z hz e => Nat.le_trans (by decide) (commonY u hu z hz e))
        exact noCycle red (containsC11_of_ten_path p (R.symmetric edge))
  apply no_independent_twenty_one colour hsym havoid red
  let L := X ++ Y
  have len : L.length = 21 := by simp [L, total]
  have nd : L.Nodup := List.nodup_append.mpr ⟨hnX, hnY, fun a ha b hb e => hXY a ha (e ▸ hb)⟩
  let f (i : Fin 21) := inList L (Fin.cast len.symm i)
  refine ⟨f, (inList_injective L nd).comp (fun _ _ e => Fin.ext (congrArg (fun q : Fin L.length => q.val) e)), ?_⟩
  intro i j
  have hi := List.mem_append.mp (inList_mem L (Fin.cast len.symm i))
  have hj := List.mem_append.mp (inList_mem L (Fin.cast len.symm j))
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact firstPart _ hi _ hj
  · exact joinIndependent.1 _ hi _ hj
  · exact fun h => joinIndependent.1 _ hj _ hi (R.symmetric h)
  · exact joinIndependent.2 _ hi _ hj


private theorem BoundedAttachments.restrict {G : Graph n} {A : Fin k → Fin n}
    {xs ys : List (Fin n)} (h : BoundedAttachments G A xs) (sub : ys ⊆ xs) :
    BoundedAttachments G A ys :=
  ⟨fun u hu v hv he => h.1 u (sub hu) v (sub hv) he,
   fun u hu v hv w hw => h.2 u (sub hu) v (sub hv) w (sub hw)⟩

theorem BlueCliquePair.no_core_of_paths (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3)
    (S : BlueCliquePair colour red a b) (ha : 8 ≤ a) (ha' : a ≤ 10) (hb : 8 ≤ b) (hb' : b ≤ 10)
    (hg : ∀ v, (∀ i, v ≠ S.left i) → (∀ j, v ≠ S.right j) →
      (∀ i, ¬ (colourGraph colour hsym S.green).Adj v (S.left i)) ∨
        (∀ j, ¬ (colourGraph colour hsym S.green).Adj v (S.right j)))
    (gLeft : ∀ i j, i ≠ j →
      ∃ p : (colourGraph colour hsym S.green).SimplePath 8 (S.left i) (S.left j),
        ∀ k, (∃ l, p.vertex k = S.right l) ∨ ∃ l, p.vertex k = S.left l)
    (gRight : ∀ i j, i ≠ j →
      ∃ p : (colourGraph colour hsym S.green).SimplePath 8 (S.right i) (S.right j),
        ∀ k, (∃ l, p.vertex k = S.left l) ∨ ∃ l, p.vertex k = S.right l) :
    False := by
  classical
  let A := S.left
  let B := S.right
  let C := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  have noCycle (c : Fin 3) : ¬ ContainsC11 (colourGraph colour hsym c) :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  let outside := (List.finRange 41).filter fun v => decide ((∀ i, v ≠ A i) ∧ (∀ j, v ≠ B j))
  have fresh (v) (hv : v ∈ outside) : (∀ i, v ≠ A i) ∧ (∀ j, v ≠ B j) := by
    simpa [outside] using hv
  have outsideSize : 41 ≤ a + b + outside.length := by
    let images := (List.finRange a).map A ++ (List.finRange b).map B ++ outside
    have h : (List.finRange 41) ⊆ images := by
      intro v _
      by_cases hA : ∃ i, v = A i
      · obtain ⟨i, e⟩ := hA
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, e.symm⟩))
      by_cases hB : ∃ j, v = B j
      · obtain ⟨j, e⟩ := hB
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, e.symm⟩))
      · apply List.mem_append_right
        have noA (i : Fin a) : v ≠ A i := fun e => hA ⟨i,e⟩
        have noB (j : Fin b) : v ≠ B j := fun e => hB ⟨j,e⟩
        simp [outside, noA, noB]
    simpa [images, Nat.add_assoc] using (List.nodup_finRange 41).length_le_of_subset h
  obtain ⟨left, subL, ndL, budgetL, attL⟩ := trim_exterior_of_clique (G := C) (noCycle S.blue)
    A ha ha' S.left_injective (fun i j he => ⟨fun h => he (S.left_injective h), S.left_clique i j he⟩)
    outside (List.Pairwise.filter _ (List.nodup_finRange 41)) (fun v hv => (fresh v hv).1)
  obtain ⟨both, subB, ndB, budgetB, attB⟩ := trim_exterior_of_clique (G := C) (noCycle S.blue)
    B hb hb' S.right_injective (fun i j he => ⟨fun h => he (S.right_injective h), S.right_clique i j he⟩)
    left ndL (fun v hv => (fresh v (subL hv)).2)
  let kept := both.take 21
  have keptSize : kept.length = 21 := by
    rw [List.length_take, Nat.min_eq_left]
    omega
  have nd : kept.Nodup := ndB.take
  have keptSub : kept ⊆ both := fun _ h => List.mem_of_mem_take h
  have keptL : kept ⊆ left := fun _ h => subB (keptSub h)
  have freshK (v) (hv : v ∈ kept) := fresh v (subL (keptL hv))
  have assigned (v) (hv : v ∈ kept) :=
    hg v (freshK v hv).1 (freshK v hv).2
  let first (v : Fin 41) : Bool := decide (∀ i, ¬ G.Adj v (A i))
  let L := kept.filter first
  let R := kept.filter fun v => !first v
  have lm (u) (h : u ∈ L) : u ∈ kept ∧ ∀ i, ¬ G.Adj u (A i) := by simpa [L, first] using h
  have rm (u) (h : u ∈ R) : u ∈ kept ∧ ¬ ∀ i, ¬ G.Adj u (A i) := by simpa [R, first] using h
  have greenL (u) (h : u ∈ L) := (lm u h).2
  have greenR (u) (h : u ∈ R) := (assigned u (rm u h).1).resolve_left (rm u h).2
  have bothSize : L.length + R.length = 21 := by
    have hh := List.length_eq_countP_add_countP first (l := kept)
    simp only [List.countP_eq_length_filter, Bool.decide_coe, decide_not] at hh
    exact hh.symm.trans keptSize
  have lnd : L.Nodup := List.Pairwise.filter _ nd
  have rnd : R.Nodup := List.Pairwise.filter _ nd
  have lr (u) (h : u ∈ L) : u ∉ R := fun hn => (rm u hn).2 (lm u h).2
  have rl (u) (h : u ∈ R) : u ∉ L := fun hn => lr u hn h
  have lA (u) (h : u ∈ L) := (freshK u (lm u h).1).1
  have lB (u) (h : u ∈ L) := (freshK u (lm u h).1).2
  have rA (u) (h : u ∈ R) := (freshK u (rm u h).1).1
  have rB (u) (h : u ∈ R) := (freshK u (rm u h).1).2
  have bothKept : L ++ R ⊆ kept :=
    fun u hu => (List.mem_append.mp hu).elim (fun h => (lm u h).1) (fun h => (rm u h).1)
  have swappedKept : R ++ L ⊆ kept :=
    fun u hu => (List.mem_append.mp hu).elim (fun h => (rm u h).1) (fun h => (lm u h).1)
  by_cases major : 11 ≤ L.length
  · apply exterior_groups_contradiction hsym havoid S.red_ne_blue S.red_ne_green S.blue_ne_green
      A B ha hb S.left_injective S.right_injective S.disjoint
      L R lnd rnd lr bothSize major lA lB rA rB
      (attL.restrict (fun u h => keptL (lm u h).1)) (attB.restrict (fun _ h => keptSub (bothKept h)))
      greenL greenR gRight
  · apply exterior_groups_contradiction hsym havoid S.red_ne_blue S.red_ne_green S.blue_ne_green
      B A hb ha S.right_injective S.left_injective (fun i j => (S.disjoint j i).symm)
      R L rnd lnd rl (by omega) (by omega) rB rA lB lA
      (attB.restrict (fun u h => keptSub (rm u h).1)) (attL.restrict (fun _ h => keptL (swappedKept h)))
      greenR greenL gLeft

theorem Stable18Core.no_core (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3)
    (S : Stable18Core colour red a b) (ha : 8 ≤ a) (ha' : a ≤ 10) (hb : 8 ≤ b) (hb' : b ≤ 10) :
    False := by
  classical
  let G := colourGraph colour hsym S.green
  have hG : ¬ ContainsC11 G := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.green,h⟩)
  have cut (i j) (h : i ≠ S.defectLeft ∨ j ≠ S.defectRight) : G.Adj (S.left i) (S.right j) :=
    ⟨S.disjoint i j, S.cross i j h⟩
  obtain ⟨pick, pinj, pfresh⟩ := choose_indices (s := 2) [S.defectLeft] (by simp; omega)
  have two : ∃ i j, i ≠ j ∧ G.Adj (S.left i) (S.right S.defectRight) ∧ G.Adj (S.left j) (S.right S.defectRight) :=
    ⟨pick 0, pick 1, fun h => (by decide : (0 : Fin 2) ≠ 1) (pinj h),
      cut _ _ (Or.inl (fun h => pfresh 0 (List.mem_singleton.mpr h))),
      cut _ _ (Or.inl (fun h => pfresh 1 (List.mem_singleton.mpr h)))⟩
  apply S.toBlueCliquePair.no_core_of_paths colour hsym havoid red ha ha' hb hb'
  · intro v hA hB
    by_cases h : ∀ i, ¬ G.Adj v (S.left i)
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
      refine Or.inr fun j hj =>
        not_both_sides_of_cut hG S.left S.right (by omega) (by omega)
          S.left_injective S.right_injective S.disjoint S.defectRight
          (fun i j h => cut i j (Or.inr h)) two v
          (fun i => (hA i).symm) (fun j => (hB j).symm)
          i j ⟨Classical.byContradiction hi, hj⟩
  · intro i j ne
    obtain ⟨p, hp⟩ := eight_path_avoiding_opposite S.left S.right (by omega) (by omega)
      S.left_injective S.right_injective S.disjoint S.defectRight
      (fun i j h => cut i j (Or.inr h)) i j ne
    exact ⟨p, fun k => (hp k).symm⟩
  · intro i j ne
    obtain ⟨p, hp⟩ := eight_path_avoiding_opposite S.right S.left (by omega) (by omega)
      S.right_injective S.left_injective (fun i j => (S.disjoint j i).symm)
      S.defectLeft (fun i j h => G.symmetric (cut j i (Or.inl h))) i j ne
    exact ⟨p, fun k => (hp k).symm⟩

/-- The 7+10 and 8+9 stability cuts each force a monochromatic 11-cycle
in a three-colouring of the complete graph of order forty-one. -/
theorem no_independent_eighteen (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3) :
    ¬ (colourGraph colour hsym red).HasIndependentSet 18 := by
  rintro ⟨stable, hinj, hind⟩
  rcases stable18_core colour hsym havoid red stable hinj hind with h | h
  · obtain ⟨S⟩ := h
    exact Stable18Core.no_core colour hsym havoid red S (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨S⟩ := h
    exact Stable18Core.no_core colour hsym havoid red S (by decide) (by decide) (by decide) (by decide)

end RamseyC11
end
