module
import all RamseyC9.CliqueAttachments

namespace RamseyC9

theorem find_outside {xs used : List (Fin n)} (hnodup : xs.Nodup)
    (hsize : used.length < xs.length) : ∃ x, x ∈ xs ∧ x ∉ used := by
  classical
  apply Classical.byContradiction
  intro h
  have hsub : xs ⊆ used := fun x hx => Classical.byContradiction fun he => h ⟨x, hx, he⟩
  exact Nat.not_lt_of_ge (hnodup.length_le_of_subset hsub) hsize

def inList (xs : List α) (i : Fin xs.length) : α := xs[i.val]

theorem inList_injective (xs : List α) (h : xs.Nodup) : Function.Injective (inList xs) :=
  fun _ _ he => Fin.ext (h.eq_of_getElem_eq _ _ he)

theorem inList_mem (xs : List α) (i : Fin xs.length) : inList xs i ∈ xs :=
  List.getElem_mem i.isLt

theorem exists_inList_of_mem {xs : List α} {a : α} (h : a ∈ xs) :
    ∃ i, inList xs i = a := by
  obtain ⟨i, hi, ha⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨i, hi⟩, ha⟩

theorem Graph.alternating_path_in_list (G : Graph n) (C : Fin m → Fin n)
    (hC : Function.Injective C) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ C i) (hlen : d + 1 ≤ xs.length)
    (hcommon : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → d ≤ G.commonNeighbourCountOn C u v)
    (u v : Fin n) (hu : u ∈ xs) (hv : v ∈ xs) (huv : u ≠ v) (hd : 0 < d) :
    ∃ path : G.SimplePath (2 * d) u v, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = C j := by
  obtain ⟨i, hi⟩ := exists_inList_of_mem hu
  obtain ⟨j, hj⟩ := exists_inList_of_mem hv
  let complete : Graph xs.length :=
    { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ h => h) (fun _ _ h => h)
    i j (fun h => huv (hi.symm.trans (h ▸ hj))) hd (by omega)
  let outer := inList xs ∘ order.vertex
  have houter : Function.Injective outer := fun _ _ he =>
    order.injective (inList_injective xs hxs he)
  obtain ⟨path, hmem⟩ := G.alternatingPath_of_common_counts C outer hC houter
    (fun i => hfresh _ (inList_mem xs (order.vertex i))) (fun t => by
      apply Nat.lt_of_lt_of_le t.isLt
      exact hcommon _ (inList_mem xs _) _ (inList_mem xs _)
        (fun h => order.consecutive t (inList_injective xs hxs h)))
  have hfirst : outer 0 = u := (congrArg (inList xs) order.first).trans hi
  have hlast : outer (Fin.last d) = v := (congrArg (inList xs) order.last).trans hj
  have hends : ∀ a b, a = u → b = v →
      (∃ path : G.SimplePath (2 * d) a b, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = C j) →
      ∃ path : G.SimplePath (2 * d) u v, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = C j :=
    fun _ _ ha hb h => ha ▸ hb ▸ h
  refine hends _ _ hfirst hlast ⟨path, fun t => ?_⟩
  rcases hmem t with ⟨s, hs⟩ | h
  · exact Or.inl (hs ▸ inList_mem xs (order.vertex s))
  · exact Or.inr h

theorem Graph.independent_of_list_common_counts {G : Graph n} (havoid : ¬ G.ContainsC9)
    (C : Fin m → Fin n) (hC : Function.Injective C) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ C i) (hlen : 5 ≤ xs.length)
    (hcommon : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → 4 ≤ G.commonNeighbourCountOn C u v) :
    ∀ u ∈ xs, ∀ v ∈ xs, ¬ G.Adj u v := by
  intro u hu v hv hedge
  obtain ⟨path, _⟩ := G.alternating_path_in_list C hC xs hxs hfresh hlen hcommon u v hu hv
    (fun h => G.loopless v (h ▸ hedge)) (by decide)
  exact havoid (G.containsC9_of_eight_path path (G.symmetric hedge))

/-- A red six-edge path followed by the shared neighbour on the other
side forbids a red edge between the starting and final vertices. -/
theorem Graph.no_cross_edge_with_six_path {G : Graph n} (havoid : ¬ G.ContainsC9)
    (C : Fin m → Fin n) (D : Fin r → Fin n)
    (hCD : ∀ i j, C i ≠ D j) (X : List (Fin n))
    (hXD : ∀ x ∈ X, ∀ j, x ≠ D j)
    (x w y : Fin n) (path : G.SimplePath 6 x w)
    (hpath : ∀ i, path.vertex i ∈ X ∨ ∃ j, path.vertex i = C j)
    (hy : y ∉ X) (hyC : ∀ i, y ≠ C i) (hyD : ∀ j, y ≠ D j)
    (hwy : 1 ≤ G.commonNeighbourCountOn D w y) : ¬ G.Adj x y := by
  intro hedge
  obtain ⟨d, hdw, hdy, _⟩ := G.exists_commonNeighbourOn_avoiding D w y [] (by simp; omega)
  let withD := path.snoc (D d) (fun i => by
    rcases hpath i with h | ⟨k, hk⟩
    · exact hXD _ h d
    · rw [hk]
      exact hCD k d) hdw
  have hyNew (t : Fin 8) : withD.vertex t ≠ y := by
    induction t using Fin.lastCases with
    | last => rw [withD.last]; exact (hyD d).symm
    | cast t =>
      change Fin.lastCases (D d) path.vertex t.castSucc ≠ y
      rw [Fin.lastCases_castSucc]
      rcases hpath t with h | ⟨k, hk⟩
      · exact fun he => hy (he ▸ h)
      · rw [hk]; exact (hyC k).symm
  exact havoid (G.containsC9_of_eight_path (withD.snoc y hyNew (G.symmetric hdy)) (G.symmetric hedge))

/-- The red path through a third exterior vertex and two sides of the cut
excludes all red edges from that vertex's group to the opposite group
apart from edges incident to the third vertex itself. -/
theorem Graph.no_cross_edge_via_group {G : Graph n} (havoid : ¬ G.ContainsC9)
    (C : Fin m → Fin n) (D : Fin r → Fin n)
    (hC : Function.Injective C) (hCD : ∀ i j, C i ≠ D j)
    (X : List (Fin n)) (hX : X.Nodup) (hlen : 4 ≤ X.length)
    (hXC : ∀ x ∈ X, ∀ i, x ≠ C i) (hXD : ∀ x ∈ X, ∀ j, x ≠ D j)
    (hcommon : ∀ x ∈ X, ∀ w ∈ X, x ≠ w → 3 ≤ G.commonNeighbourCountOn C x w)
    (x w y : Fin n) (hx : x ∈ X) (hw : w ∈ X) (hneq : x ≠ w)
    (hy : y ∉ X) (hyC : ∀ i, y ≠ C i) (hyD : ∀ j, y ≠ D j)
    (hwy : 1 ≤ G.commonNeighbourCountOn D w y) : ¬ G.Adj x y := by
  obtain ⟨path, hpath⟩ := G.alternating_path_in_list C hC X hX hXC hlen hcommon x w hx hw hneq (by decide)
  exact G.no_cross_edge_with_six_path havoid C D hCD X hXD x w y path hpath hy hyC hyD hwy

/-- Start the alternating path with a vertex whose common neighbourhoods
can be smaller than those of the other four vertices. -/
theorem Graph.no_edge_from_special {G : Graph n} (havoid : ¬ G.ContainsC9)
    (D : Fin r → Fin n) (hD : Function.Injective D)
    (Y : List (Fin n)) (hY : Y.Nodup) (hlen : 4 ≤ Y.length)
    (hYD : ∀ y ∈ Y, ∀ j, y ≠ D j)
    (hcommon : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → 4 ≤ G.commonNeighbourCountOn D u v)
    (w y : Fin n) (hw : w ∉ Y) (hwD : ∀ j, w ≠ D j) (hy : y ∈ Y)
    (hwy : ∀ v ∈ Y, 1 ≤ G.commonNeighbourCountOn D w v) : ¬ G.Adj w y := by
  intro hedge
  obtain ⟨z, hz, hzy⟩ := find_outside (used := [y]) hY (by simp; omega)
  obtain ⟨i, hi⟩ := exists_inList_of_mem hz
  obtain ⟨j, hj⟩ := exists_inList_of_mem hy
  let complete : Graph Y.length :=
    { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ h => h) (fun _ _ h => h)
    i j (fun h => hzy (List.mem_singleton.mpr (hi.symm.trans (h ▸ hj)))) (show 0 < 3 by decide) (by omega)
  let tail := inList Y ∘ order.vertex
  let outer : Fin 5 → Fin n := Fin.cases w tail
  have hinj : Function.Injective outer := by
    intro s t he
    induction s using Fin.cases with
    | zero =>
      induction t using Fin.cases with
      | zero => rfl
      | succ t =>
        change w = inList Y (order.vertex t) at he
        exact False.elim (hw (he.symm ▸ inList_mem Y (order.vertex t)))
    | succ s =>
      induction t using Fin.cases with
      | zero =>
        change inList Y (order.vertex s) = w at he
        exact False.elim (hw (he ▸ inList_mem Y (order.vertex s)))
      | succ t => exact congrArg Fin.succ (order.injective (inList_injective Y hY he))
  have hdisj (t : Fin 5) (d : Fin r) : outer t ≠ D d := by
    induction t using Fin.cases with
    | zero => exact hwD d
    | succ t => exact hYD _ (inList_mem Y (order.vertex t)) d
  obtain ⟨path, _⟩ := G.alternatingPath_of_common_counts D outer hD hinj hdisj (by
    intro t
    induction t using Fin.cases with
    | zero => exact hwy _ (inList_mem Y (order.vertex 0))
    | succ t =>
      apply Nat.lt_of_lt_of_le t.succ.isLt
      exact hcommon _ (inList_mem Y _) _ (inList_mem Y _)
        (fun h => order.consecutive t (inList_injective Y hY h)))
  have hlast : outer (Fin.last 4) = y := (congrArg (inList Y) order.last).trans hj
  exact havoid (G.containsC9_of_eight_path path (by rw [hlast]; exact G.symmetric hedge))

/-- A nine-vertex cyclic order with no repeated vertex is a cycle witness. -/
theorem Graph.containsC9_of_order {G : Graph n} (xs : List (Fin n))
    (hsize : xs.length = 9) (hn : xs.Nodup)
    (hedge : ∀ i : Fin 9, G.Adj (xs[i.val]'(by omega)) (xs[(next i).val]'(by
      have := (next i).isLt; omega))) : G.ContainsC9 :=
  ⟨fun i => xs[i.val]'(by omega), fun _ _ he => Fin.ext (hn.eq_of_getElem_eq _ _ he), hedge⟩

/-- Two different vertices of the first group with two common neighbours
each towards the second group forbid an edge in that second group. -/
theorem Graph.no_edge_in_second_group_of_representatives {G : Graph n} (havoid : ¬ G.ContainsC9)
    (C : Fin m → Fin n) (D : Fin r → Fin n)
    (hC : Function.Injective C) (hD : Function.Injective D) (hCD : ∀ i j, C i ≠ D j)
    (X : List (Fin n)) (hX : X.Nodup) (hlen : 3 ≤ X.length)
    (hXC : ∀ x ∈ X, ∀ i, x ≠ C i) (hXD : ∀ x ∈ X, ∀ j, x ≠ D j)
    (hcommon : ∀ x ∈ X, ∀ w ∈ X, x ≠ w → 2 ≤ G.commonNeighbourCountOn C x w)
    (w₁ w₂ y₁ y₂ : Fin n) (hw₁ : w₁ ∈ X) (hw₂ : w₂ ∈ X) (hww : w₁ ≠ w₂)
    (hy₁ : y₁ ∉ X) (hy₂ : y₂ ∉ X)
    (hy₁C : ∀ i, y₁ ≠ C i) (hy₂C : ∀ i, y₂ ≠ C i)
    (hy₁D : ∀ j, y₁ ≠ D j) (hy₂D : ∀ j, y₂ ≠ D j)
    (d₁ d₂ : Fin r) (hd : d₁ ≠ d₂)
    (hwd₁ : G.Adj w₁ (D d₁)) (hyd₁ : G.Adj y₁ (D d₁))
    (hwd₂ : G.Adj w₂ (D d₂)) (hyd₂ : G.Adj y₂ (D d₂)) : ¬ G.Adj y₁ y₂ := by
  intro hedge
  obtain ⟨x, hx, hxw⟩ := find_outside (used := [w₁, w₂]) hX (by simp; omega)
  have hxw₁ : x ≠ w₁ := fun h => hxw (by simp [h])
  have hxw₂ : x ≠ w₂ := fun h => hxw (by simp [h])
  have hc₁ := hcommon _ hw₁ _ hx hxw₁.symm
  have hc₂ := hcommon _ hx _ hw₂ hxw₂
  obtain ⟨c₁, hwc₁, hxc₁, _⟩ := G.exists_commonNeighbourOn_avoiding C w₁ x [] (by simp; omega)
  obtain ⟨c₂, hxc₂, hwc₂, hcc⟩ := G.exists_commonNeighbourOn_avoiding C x w₂ [c₁] (by simp; omega)
  have hy₁y₂ : y₁ ≠ y₂ := fun h => G.loopless y₂ (h ▸ hedge)
  have hyx (y : Fin n) (hy : y ∉ X) {z : Fin n} (hz : z ∈ X) : y ≠ z :=
    fun h => hy (h.symm ▸ hz)
  have hcd : C c₁ ≠ C c₂ := fun h => hcc (List.mem_singleton.mpr (hC h).symm)
  have hdd' : D d₁ ≠ D d₂ := fun h => hd (hD h)
  apply havoid
  refine G.containsC9_of_order [y₁, D d₁, w₁, C c₁, x, C c₂, w₂, D d₂, y₂] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨hy₁D _, hyx _ hy₁ hw₁, hy₁C _, hyx _ hy₁ hx, hy₁C _, hyx _ hy₁ hw₂, hy₁D _, hy₁y₂⟩,
      ⟨(hXD _ hw₁ _).symm, (hCD _ _).symm, (hXD _ hx _).symm, (hCD _ _).symm,
        (hXD _ hw₂ _).symm, hdd', (hy₂D _).symm⟩,
      ⟨hXC _ hw₁ _, hxw₁.symm, hXC _ hw₁ _, hww, hXD _ hw₁ _, (hyx _ hy₂ hw₁).symm⟩,
      ⟨(hXC _ hx _).symm, hcd, (hXC _ hw₂ _).symm, hCD _ _, (hy₂C _).symm⟩,
      ⟨hXC _ hx _, hxw₂, hXD _ hx _, (hyx _ hy₂ hx).symm⟩,
      ⟨(hXC _ hw₂ _).symm, hCD _ _, (hy₂C _).symm⟩,
      ⟨hXD _ hw₂ _, (hyx _ hy₂ hw₂).symm⟩, (hy₂D _).symm⟩
  · intro i
    have cases : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide
    rcases cases i with h | h | h | h | h | h | h | h | h <;> subst i
    · exact hyd₁
    · exact G.symmetric hwd₁
    · exact hwc₁
    · exact G.symmetric hxc₁
    · exact hxc₂
    · exact G.symmetric hwc₂
    · exact hwd₂
    · exact G.symmetric hyd₂
    · exact G.symmetric hedge

theorem Graph.no_edge_in_second_group {G : Graph n} (havoid : ¬ G.ContainsC9)
    (C : Fin m → Fin n) (D : Fin r → Fin n)
    (hC : Function.Injective C) (hD : Function.Injective D) (hCD : ∀ i j, C i ≠ D j)
    (X : List (Fin n)) (hX : X.Nodup) (hlen : 3 ≤ X.length)
    (hXC : ∀ x ∈ X, ∀ i, x ≠ C i) (hXD : ∀ x ∈ X, ∀ j, x ≠ D j)
    (hcommon : ∀ x ∈ X, ∀ w ∈ X, x ≠ w → 2 ≤ G.commonNeighbourCountOn C x w)
    (w₁ w₂ y₁ y₂ : Fin n) (hw₁ : w₁ ∈ X) (hw₂ : w₂ ∈ X) (hww : w₁ ≠ w₂)
    (hy₁ : y₁ ∉ X) (hy₂ : y₂ ∉ X)
    (hy₁C : ∀ i, y₁ ≠ C i) (hy₂C : ∀ i, y₂ ≠ C i)
    (hy₁D : ∀ j, y₁ ≠ D j) (hy₂D : ∀ j, y₂ ≠ D j)
    (hd₁ : 1 ≤ G.commonNeighbourCountOn D w₁ y₁)
    (hd₂ : 2 ≤ G.commonNeighbourCountOn D w₂ y₂) : ¬ G.Adj y₁ y₂ := by
  obtain ⟨d₁, hwd₁, hyd₁, _⟩ := G.exists_commonNeighbourOn_avoiding D w₁ y₁ [] (by simp; omega)
  obtain ⟨d₂, hwd₂, hyd₂, hdd⟩ := G.exists_commonNeighbourOn_avoiding D w₂ y₂ [d₁] (by simp; omega)
  exact G.no_edge_in_second_group_of_representatives havoid C D hC hD hCD X hX hlen hXC hXD hcommon
    w₁ w₂ y₁ y₂ hw₁ hw₂ hww hy₁ hy₂ hy₁C hy₂C hy₁D hy₂D d₁ d₂
    (fun h => hdd (List.mem_singleton.mpr h.symm)) hwd₁ hyd₁ hwd₂ hyd₂

/-- A clique on at least nine vertices contains a 9-cycle. -/
theorem Graph.containsC9_of_clique_list {G : Graph n} (xs : List (Fin n)) (hn : xs.Nodup)
    (hlen : 9 ≤ xs.length) (he : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    G.ContainsC9 := by
  have hnext : ∀ i : Fin 9, i ≠ next i := by decide
  let k (i : Fin 9) : Fin xs.length := ⟨i.val, by omega⟩
  have hk : Function.Injective k := fun i j hij => Fin.ext (congrArg (fun t : Fin xs.length => t.val) hij)
  let order := inList xs ∘ k
  have ho : Function.Injective order := fun i j hij => hk (inList_injective xs hn hij)
  exact ⟨order, ho, fun i =>
    he _ (inList_mem xs (k i)) _ (inList_mem xs (k (next i))) (fun h => hnext i (ho h))⟩

/-- In answer-5, once the red cross edges are excluded, the bound from
answer-4 leaves only a red four-clique as the smaller group. -/
theorem stable14_second_group_is_clique {R : Graph n} (hno15 : ¬ R.HasIndependentSet 15)
    (X Y : List (Fin n)) (hX : X.Nodup) (hY : Y.Nodup)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (hlen : X.length + Y.length = 17)
    (hXi : ∀ x ∈ X, ∀ v ∈ X, ¬ R.Adj x v)
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y)
    (hYi : 5 ≤ Y.length → ∀ x ∈ Y, ∀ v ∈ Y, ¬ R.Adj x v) :
    Y.length = 4 ∧ ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R.Adj u v := by
  classical
  have hYlt : Y.length < 5 := by
    by_cases h : 5 ≤ Y.length
    · exact False.elim (hno15
        (R.hasIndependentSet_of_disjoint_lists X Y hX hY (by omega) hXi (hYi h) hXY hcross))
    · omega
  have hYgt : 2 < Y.length := by
    by_cases h : Y.length ≤ 2
    · exact False.elim (hno15 (R.hasIndependentSet_of_list X hX (by omega) hXi))
    · omega
  have h4 : Y.length = 4 := by
    by_cases h : Y.length = 3
    · obtain ⟨u, hu, _⟩ := find_outside (used := []) hY (by simp; omega)
      apply False.elim
      apply hno15
      refine R.hasIndependentSet_of_disjoint_lists X [u] hX (by simp) (by simp; omega) hXi
        (fun a ha b hb => ?_) (fun x hx y hy => ?_) (fun x hx y hy => ?_)
      · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
        exact R.loopless u
      · rw [List.mem_singleton.mp hy]
        exact hXY x hx u hu
      · rw [List.mem_singleton.mp hy]
        exact hcross x hx u hu
    · omega
  refine ⟨h4, fun u hu v hv he => Classical.byContradiction (fun h => hno15 ?_)⟩
  have memb {a : Fin n} (ha : a ∈ [u, v]) : a ∈ Y := by
    rcases (show a = u ∨ a = v by simpa using ha) with rfl | rfl
    · exact hu
    · exact hv
  refine R.hasIndependentSet_of_disjoint_lists X [u, v] hX (by simp [he]) (by simp; omega) hXi
    ?_ (fun x hx y hy => hXY x hx y (memb hy)) (fun x hx y hy => hcross x hx y (memb hy))
  intro a ha b hb
  rcases (show a = u ∨ a = v by simpa using ha) with ha | ha <;>
    rcases (show b = u ∨ b = v by simpa using hb) with hb | hb <;> rw [ha, hb]
  · exact R.loopless u
  · exact h
  · exact fun he => h (R.symmetric he)
  · exact R.loopless v

/-- When the red paths inside the two groups are available, the witnesses
in the larger group eliminate the red cross edges. The only case the
15-set bound leaves is the red four-clique in the smaller group. -/
theorem stable14_groups_reduce {R B : Graph n} (hB : ¬ B.ContainsC9)
    (hno15 : ¬ R.HasIndependentSet 15) (X Y : List (Fin n))
    (hX : X.Nodup) (hY : Y.Nodup) (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y)
    (hlen : X.length + Y.length = 17) (hlarge : 9 ≤ X.length)
    (hXi : ∀ x ∈ X, ∀ y ∈ X, ¬ R.Adj x y)
    (hYi : 5 ≤ Y.length → ∀ x ∈ Y, ∀ y ∈ Y, ¬ R.Adj x y)
    (p : Fin n → Bool)
    (hblue : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → p x = false → p y = false → B.Adj x y)
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, ∀ w ∈ X, p w = true → x ≠ w → ¬ R.Adj x y)
    (hspecial : 8 ≤ Y.length → ∀ w ∈ X, p w = true → ∀ y ∈ Y, ¬ R.Adj w y) :
    Y.length = 4 ∧
      (∀ y ∈ Y, ∀ v ∈ Y, y ≠ v → R.Adj y v) ∧
      5 ≤ (X.filter p).length ∧
      (∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y) := by
  classical
  let W := X.filter p
  let Z := X.filter fun x => !p x
  have wmem {x} (h : x ∈ W) : x ∈ X ∧ p x = true := List.mem_filter.mp h
  have zmem {x} (h : x ∈ Z) : x ∈ X ∧ p x = false := by
    simpa only [Bool.not_eq_true'] using List.mem_filter.mp h
  have hW : W.Nodup := hX.filter _
  have split : W.length + Z.length = X.length := by
    simpa [W, Z, List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP p (l := X)).symm
  have hZ : Z.length ≤ 8 := by
    apply Classical.byContradiction
    intro hs
    exact hB (B.containsC9_of_clique_list Z (hX.filter _) (by omega) fun u hu v hv he =>
      hblue u (zmem hu).1 v (zmem hv).1 he (zmem hu).2 (zmem hv).2)
  have hcross' : ∀ x ∈ X, ∀ y ∈ Y, ¬ R.Adj x y := by
    intro x hx y hy
    by_cases h : 2 ≤ W.length
    · obtain ⟨w, hw, hne⟩ := find_outside (used := [x]) hW (by simp; omega)
      exact hcross x hx y hy w (wmem hw).1 (wmem hw).2
        (fun he => hne (List.mem_singleton.mpr he.symm))
    · obtain ⟨w, hw, _⟩ := find_outside (used := []) hW (by simp; omega)
      by_cases he : x = w
      · subst w
        exact hspecial (by omega) x hx (wmem hw).2 y hy
      · exact hcross x hx y hy w (wmem hw).1 (wmem hw).2 he
  obtain ⟨hfour, hclique⟩ := stable14_second_group_is_clique hno15
    X Y hX hY hXY hlen hXi hcross' hYi
  exact ⟨hfour, hclique, by change 5 ≤ W.length; omega, hcross'⟩

/-- Finish the group argument of answer-4 once the attachments of X and Y
have been determined. The vertices of W have at least four red neighbours
on D. The complementary group in X cannot have blue edges missing. -/
theorem stable15_groups_contradiction {R B : Graph n} (hR : ¬ R.ContainsC9)
    (hB : ¬ B.ContainsC9) (hno17 : ¬ R.HasIndependentSet 17)
    (C : Fin m → Fin n) (D : Fin r → Fin n)
    (hC : Function.Injective C) (hD : Function.Injective D) (hCD : ∀ i j, C i ≠ D j)
    (X Y : List (Fin n)) (hX : X.Nodup) (hY : Y.Nodup)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (hlen : X.length + Y.length = 17) (hlarge : 9 ≤ X.length)
    (hXC : ∀ x ∈ X, ∀ i, x ≠ C i) (hXD : ∀ x ∈ X, ∀ j, x ≠ D j)
    (hYC : ∀ y ∈ Y, ∀ i, y ≠ C i) (hYD : ∀ y ∈ Y, ∀ j, y ≠ D j)
    (hXcommon : ∀ x ∈ X, ∀ w ∈ X, x ≠ w → 4 ≤ R.commonNeighbourCountOn C x w)
    (hYcommon : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → 4 ≤ R.commonNeighbourCountOn D u v)
    (hYdegree : ∀ y ∈ Y, r ≤ R.neighbourCountOn D y + 2)
    (hblue : ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
      R.neighbourCountOn D u < 4 → R.neighbourCountOn D v < 4 → B.Adj u v) : False := by
  classical
  let p (w : Fin n) := decide (4 ≤ R.neighbourCountOn D w)
  let W := X.filter p
  let Z := X.filter fun w => !p w
  have wmem {w : Fin n} (hw : w ∈ W) : w ∈ X ∧ 4 ≤ R.neighbourCountOn D w := by
    simpa [W, p] using List.mem_filter.mp hw
  have zmem {z : Fin n} (hz : z ∈ Z) : z ∈ X ∧ R.neighbourCountOn D z < 4 := by
    have h := List.mem_filter.mp hz
    exact ⟨h.1, Nat.lt_of_not_ge (by simpa [p] using h.2)⟩
  have wcommon {w y : Fin n} (hw : w ∈ W) (hy : y ∈ Y) : 2 ≤ R.commonNeighbourCountOn D w y := by
    have hh := R.commonNeighbourCountOn_lower D w y
    have hw' := (wmem hw).2
    have hy' := hYdegree y hy
    omega
  have hparts : W.length + Z.length = X.length := by
    simpa [W, Z, List.countP_eq_length_filter] using (List.length_eq_countP_add_countP p (l := X)).symm
  have hW : W.Nodup := List.Pairwise.filter _ hX
  have hZ : Z.Nodup := List.Pairwise.filter _ hX
  have hZle : Z.length ≤ 8 := by
    by_cases h : 9 ≤ Z.length
    · exact False.elim (hB (B.containsC9_of_clique_list Z hZ h fun u hu v hv he =>
        hblue u (zmem hu).1 v (zmem hv).1 he (zmem hu).2 (zmem hv).2))
    · omega
  have hXi := R.independent_of_list_common_counts hR C hC X hX hXC (by omega) hXcommon
  have hdisj {y : Fin n} (hy : y ∈ Y) : y ∉ X := fun hx => hXY y hx y hy rfl
  have hXYw {x w y : Fin n} (hx : x ∈ X) (hw : w ∈ W) (hy : y ∈ Y) (hne : x ≠ w) :
      ¬ R.Adj x y :=
    R.no_cross_edge_via_group hR C D hC hCD X hX (by omega) hXC hXD
      (fun u hu v hv h => by have := hXcommon u hu v hv h; omega)
      x w y hx (wmem hw).1 hne (hdisj hy) (hYC y hy) (hYD y hy)
      (by have := wcommon hw hy; omega)
  apply hno17
  refine R.hasIndependentSet_of_disjoint_lists X Y hX hY (by omega) hXi ?_ hXY ?_
  · intro y₁ hy₁ y₂ hy₂
    by_cases h : 5 ≤ Y.length
    · exact R.independent_of_list_common_counts hR D hD Y hY hYD h hYcommon y₁ hy₁ y₂ hy₂
    · have hw : 2 ≤ W.length := by omega
      obtain ⟨w₁, hw₁, _⟩ := find_outside (used := []) hW (by simp; omega)
      obtain ⟨w₂, hw₂, hwneq⟩ := find_outside (used := [w₁]) hW (by simp; omega)
      exact R.no_edge_in_second_group hR C D hC hD hCD X hX (by omega) hXC hXD
        (fun u hu v hv h => by have := hXcommon u hu v hv h; omega)
        w₁ w₂ y₁ y₂ (wmem hw₁).1 (wmem hw₂).1 (fun he => hwneq (List.mem_singleton.mpr he.symm))
        (hdisj hy₁) (hdisj hy₂) (hYC _ hy₁) (hYC _ hy₂) (hYD _ hy₁) (hYD _ hy₂)
        (by have := wcommon hw₁ hy₁; omega) (wcommon hw₂ hy₂)
  · intro x hx y hy
    by_cases h : ∃ w ∈ W, x ≠ w
    · obtain ⟨w, hw, hne⟩ := h
      exact hXYw hx hw hy hne
    · have hw : W.length ≤ 1 := by
        by_cases hs : 1 < W.length
        · obtain ⟨w, hw, hn⟩ := find_outside (used := [x]) hW (by simp; omega)
          exact False.elim (h ⟨w, hw, fun he => hn (List.mem_singleton.mpr he.symm)⟩)
        · omega
      obtain ⟨w, hmem, _⟩ := find_outside (used := []) hW (by simp; omega)
      have hwx : x = w := Classical.byContradiction fun he => h ⟨w, hmem, he⟩
      subst w
      exact R.no_edge_from_special hR D hD Y hY (by omega) hYD hYcommon x y
        (fun hxY => hdisj hxY hx) (hXD x hx) hy (fun v hv => by have := wcommon hmem hv; omega)

private theorem list_at_most_one {xs : List (Fin n)} (hn : xs.Nodup)
    (h : ∀ u ∈ xs, ∀ v ∈ xs, u = v) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons u xs =>
    have hs : u :: xs ⊆ [u] := fun v hv => List.mem_singleton.mpr (h v hv u (by simp))
    simpa using hn.length_le_of_subset hs

theorem Graph.clique_attachment_bad_list_bound {B : Graph n} (hB : ¬ B.ContainsC9)
    (A : Fin a → Fin n) (ha : a = 7 ∨ a = 8)
    (hA : Function.Injective A) (hclique : ∀ i j, i ≠ j → B.Adj (A i) (A j))
    (xs : List (Fin n)) (hn : xs.Nodup)
    (hbad : ∀ u ∈ xs, (∀ i, A i ≠ u) ∧ 3 ≤ B.neighbourCountOn A u) : xs.length + a ≤ 8 := by
  rcases ha with h | h <;> subst a
  · have hb : xs.length ≤ 1 := list_at_most_one hn (by
      intro u hu v hv
      by_cases h : u = v
      · exact h
      · have hh := B.clique7_other_attachment_le_one hB A hA hclique u v h
          (hbad u hu).1 (hbad v hv).1 (hbad u hu).2
        have hv' := (hbad v hv).2
        omega)
    omega
  · cases xs with
    | nil => simp
    | cons u xs =>
      have hu := hbad u (List.mem_cons_self ..)
      have hb := B.neighbourCountOn_le_one A u
        (B.clique8_attachment_at_most_one hB A hA hclique u hu.1)
      omega

private theorem only_blue : ∀ (r b g c : Fin 3), r ≠ b → r ≠ g → b ≠ g →
    c ≠ r → c ≠ g → c = b := by
  intro r b g c
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h r with hr | hr | hr <;> rcases h b with hb | hb | hb <;>
    rcases h g with hg | hg | hg <;> rcases h c with hc | hc | hc <;> subst_vars <;> decide

theorem adj_blue_of_no_red_green {paint : EdgeColouring n} {hsym : ∀ i j, paint i j = paint j i}
    {red blue green : Fin 3} (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    {x y : Fin n} (hne : x ≠ y) (hr : ¬ (colourGraph paint hsym red).Adj x y)
    (hg : ¬ (colourGraph paint hsym green).Adj x y) : (colourGraph paint hsym blue).Adj x y :=
  ⟨hne, only_blue red blue green _ hrb hrg hbg (fun h => hr ⟨hne, h⟩) (fun h => hg ⟨hne, h⟩)⟩

theorem red_degree_of_assigned_vertex {paint : EdgeColouring n}
    (hsym : ∀ i j, paint i j = paint j i) (red blue green : Fin 3)
    (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (A : Fin a → Fin n) (u : Fin n) (hu : ∀ i, u ≠ A i)
    (hblue : (colourGraph paint hsym blue).neighbourCountOn A u ≤ 2)
    (hgreen : ∀ i, ¬ (colourGraph paint hsym green).Adj u (A i)) :
    a ≤ (colourGraph paint hsym red).neighbourCountOn A u + 2 := by
  have hcount := colour_neighbourCountOn_sum paint hsym A u hu red blue green hrb hrg hbg
  rw [(Graph.neighbourCountOn_eq_zero _ _ _).mpr hgreen, Nat.add_zero] at hcount
  omega

theorem red_common_of_assigned_vertices {paint : EdgeColouring n}
    (hsym : ∀ i j, paint i j = paint j i) (red blue green : Fin 3)
    (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (A : Fin a → Fin n) (ha : a = 7 ∨ a = 8) (hA : Function.Injective A)
    (hB : ¬ (colourGraph paint hsym blue).ContainsC9)
    (hclique : ∀ i j, i ≠ j → (colourGraph paint hsym blue).Adj (A i) (A j))
    (u v : Fin n) (hne : u ≠ v) (hu : ∀ i, u ≠ A i) (hv : ∀ i, v ≠ A i)
    (hub : (colourGraph paint hsym blue).neighbourCountOn A u ≤ 2)
    (hvb : (colourGraph paint hsym blue).neighbourCountOn A v ≤ 2)
    (hug : ∀ i, ¬ (colourGraph paint hsym green).Adj u (A i))
    (hvg : ∀ i, ¬ (colourGraph paint hsym green).Adj v (A i)) :
    4 ≤ (colourGraph paint hsym red).commonNeighbourCountOn A u v := by
  let B := colourGraph paint hsym blue
  let R := colourGraph paint hsym red
  have hcu := colour_neighbourCountOn_sum paint hsym A u hu red blue green hrb hrg hbg
  have hcv := colour_neighbourCountOn_sum paint hsym A v hv red blue green hrb hrg hbg
  rw [(Graph.neighbourCountOn_eq_zero _ _ _).mpr hug, Nat.add_zero] at hcu
  rw [(Graph.neighbourCountOn_eq_zero _ _ _).mpr hvg, Nat.add_zero] at hcv
  change R.neighbourCountOn A u + B.neighbourCountOn A u = a at hcu
  change R.neighbourCountOn A v + B.neighbourCountOn A v = a at hcv
  change B.neighbourCountOn A u ≤ 2 at hub
  change B.neighbourCountOn A v ≤ 2 at hvb
  change 4 ≤ R.commonNeighbourCountOn A u v
  rcases ha with h | h <;> subst a
  · apply R.common_neighbours_four_of_aligned_profiles A u v (by decide) (by omega) (by omega)
    intro eu ev i
    have hb : B.neighbourCountOn A u = 2 := by omega
    have hb' : B.neighbourCountOn A v = 2 := by omega
    have hp := (B.clique7_two_attachments hB A hA hclique u v hne (fun i => (hu i).symm)
      (fun i => (hv i).symm) (Nat.le_of_eq hb.symm) (Nat.le_of_eq hb'.symm)).2 i
    constructor
    · intro h
      refine ⟨hv i, only_blue blue red green _ hrb.symm hbg hrg ?_ (fun h => hvg i ⟨hv i, h⟩)⟩
      exact fun e => hrb (h.2.symm.trans (hp.mpr ⟨hv i, e⟩).2)
    · intro h
      refine ⟨hu i, only_blue blue red green _ hrb.symm hbg hrg ?_ (fun h => hug i ⟨hu i, h⟩)⟩
      exact fun e => hrb (h.2.symm.trans (hp.mp ⟨hu i, e⟩).2)
  · have hh := R.commonNeighbourCountOn_lower A u v
    omega

/-- Partition seventeen eligible exterior vertices using the two sides of
the green cut, and apply the group contradiction to the larger part. -/
private theorem stable15_partition_contradiction (paint : EdgeColouring 33)
    (hsym : ∀ i j, paint i j = paint j i) (havoid : ¬ MonochromaticC9 paint)
    (S : Stable15Core paint) (red : Fin 3)
    (hbr : S.colour ≠ red) (hgr : S.crossColour ≠ red) (hbg : S.colour ≠ S.crossColour)
    (hno17 : ¬ (colourGraph paint hsym red).HasIndependentSet 17)
    (O : List (Fin 33)) (hn : O.Nodup) (hlen : O.length = 17)
    (hfreshL : ∀ u ∈ O, ∀ i, u ≠ S.left i) (hfreshR : ∀ u ∈ O, ∀ j, u ≠ S.right j)
    (hbudgetL : ∀ u ∈ O, (colourGraph paint hsym S.colour).neighbourCountOn S.left u ≤ 2)
    (hbudgetR : ∀ u ∈ O, (colourGraph paint hsym S.colour).neighbourCountOn S.right u ≤ 2) :
    False := by
  classical
  let R := colourGraph paint hsym red
  let B := colourGraph paint hsym S.colour
  let G := colourGraph paint hsym S.crossColour
  have hnoc (c : Fin 3) : ¬ (colourGraph paint hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph paint hsym).mpr ⟨c, h⟩)
  have hsizeR : 7 ≤ S.rightSize := by rcases S.right_cases with h | h <;> omega
  have hclL (i j) (he : i ≠ j) : B.Adj (S.left i) (S.left j) :=
    ⟨fun h => he (S.left_inj h), S.left_clique i j he⟩
  have hclR (i j) (he : i ≠ j) : B.Adj (S.right i) (S.right j) :=
    ⟨fun h => he (S.right_inj h), S.right_clique i j he⟩
  have hcut (i j) (h : i ≠ S.leftException ∨ j ≠ S.rightException) : G.Adj (S.left i) (S.right j) :=
    ⟨S.disjoint i j, S.cross i j h⟩
  let p (v : Fin 33) := decide (∀ i, ¬ G.Adj v (S.left i))
  let L := O.filter p
  let D := O.filter fun v => !p v
  have ml {v} (h : v ∈ L) : v ∈ O ∧ ∀ i, ¬ G.Adj v (S.left i) := by
    simpa [L, p] using List.mem_filter.mp h
  have md {v} (h : v ∈ D) : v ∈ O ∧ ∀ j, ¬ G.Adj v (S.right j) := by
    have hm := List.mem_filter.mp h
    have has : ∃ i, G.Adj v (S.left i) := by
      apply Classical.byContradiction
      intro he
      have he' : ∀ i, ¬ G.Adj v (S.left i) := fun i hi => he ⟨i, hi⟩
      simpa [p, he'] using hm.2
    obtain ⟨i, hi⟩ := has
    exact ⟨hm.1, fun j hj => G.not_both_sides_of_cut (hnoc _) S.left S.right (by decide) (by omega)
      S.left_inj S.right_inj S.disjoint S.leftException S.rightException hcut v
      (fun i => (hfreshL _ hm.1 i).symm) (fun j => (hfreshR _ hm.1 j).symm) i j ⟨hi, hj⟩⟩
  have disj {u v} (hu : u ∈ L) (hv : v ∈ D) : u ≠ v := by
    intro he
    subst v
    have hp : p u = true := (List.mem_filter.mp hu).2
    have hnp := (List.mem_filter.mp hv).2
    simp [hp] at hnp
  have parts : L.length + D.length = 17 := by
    simpa [L, D, hlen, List.countP_eq_length_filter] using (List.length_eq_countP_add_countP p (l := O)).symm
  have cL (u) (hu : u ∈ L) (v) (hv : v ∈ L) (he : u ≠ v) :
      4 ≤ R.commonNeighbourCountOn S.left u v :=
    red_common_of_assigned_vertices hsym red S.colour S.crossColour hbr.symm hgr.symm hbg
      S.left (Or.inl rfl) S.left_inj (hnoc _) hclL u v he (hfreshL _ (ml hu).1) (hfreshL _ (ml hv).1)
      (hbudgetL _ (ml hu).1) (hbudgetL _ (ml hv).1) (ml hu).2 (ml hv).2
  have cR (u) (hu : u ∈ D) (v) (hv : v ∈ D) (he : u ≠ v) :
      4 ≤ R.commonNeighbourCountOn S.right u v :=
    red_common_of_assigned_vertices hsym red S.colour S.crossColour hbr.symm hgr.symm hbg
      S.right S.right_cases S.right_inj (hnoc _) hclR u v he (hfreshR _ (md hu).1) (hfreshR _ (md hv).1)
      (hbudgetR _ (md hu).1) (hbudgetR _ (md hv).1) (md hu).2 (md hv).2
  have green {a : Nat} (A : Fin a → Fin 33) (ha : 7 ≤ a) (u : Fin 33)
      (hf : ∀ i, u ≠ A i) (hb : B.neighbourCountOn A u ≤ 2) (hr : R.neighbourCountOn A u < 4) :
      2 ≤ G.neighbourCountOn A u := by
    have hc := colour_neighbourCountOn_sum paint hsym A u hf red S.colour S.crossColour hbr.symm hgr.symm hbg
    change R.neighbourCountOn A u + B.neighbourCountOn A u + G.neighbourCountOn A u = a at hc
    omega
  by_cases hlarge : 9 ≤ L.length
  · refine stable15_groups_contradiction (hnoc red) (hnoc S.colour) hno17 S.left S.right
      S.left_inj S.right_inj S.disjoint L D (List.Pairwise.filter _ hn) (List.Pairwise.filter _ hn)
      (fun u hu v hv => disj hu hv) parts hlarge
      (fun u hu => hfreshL u (ml hu).1) (fun u hu => hfreshR u (ml hu).1)
      (fun v hv => hfreshL v (md hv).1) (fun v hv => hfreshR v (md hv).1) cL cR ?_ ?_
    · exact fun y hy => red_degree_of_assigned_vertex hsym red S.colour S.crossColour hbr.symm hgr.symm hbg
        S.right y (hfreshR y (md hy).1) (hbudgetR y (md hy).1) (md hy).2
    · intro u hu v hv hne hr hs
      refine adj_blue_of_no_red_green hbr.symm hgr.symm hbg hne (fun he => ?_) ?_
      · exact R.independent_of_list_common_counts (hnoc red) S.left S.left_inj L
          (List.Pairwise.filter _ hn) (fun u hu => hfreshL u (ml hu).1) (by omega) cL u hu v hv he
      · exact G.not_adj_of_two_neighbours_on_cut (hnoc _) S.right S.left (by omega) (by decide)
          S.right_inj S.left_inj (fun j i => (S.disjoint i j).symm) S.rightException S.leftException
          (fun j i h => G.symmetric (hcut i j (h.elim Or.inr Or.inl))) u v
          (fun j => (hfreshR u (ml hu).1 j).symm) (fun i => (hfreshL u (ml hu).1 i).symm)
          (fun j => (hfreshR v (ml hv).1 j).symm) (fun i => (hfreshL v (ml hv).1 i).symm)
          (green _ hsizeR u (hfreshR u (ml hu).1) (hbudgetR u (ml hu).1) hr)
          (green _ hsizeR v (hfreshR v (ml hv).1) (hbudgetR v (ml hv).1) hs)
  · refine stable15_groups_contradiction (hnoc red) (hnoc S.colour) hno17 S.right S.left
      S.right_inj S.left_inj (fun j i => (S.disjoint i j).symm) D L
      (List.Pairwise.filter _ hn) (List.Pairwise.filter _ hn)
      (fun v hv u hu => (disj hu hv).symm) (by omega) (by omega)
      (fun u hu => hfreshR u (md hu).1) (fun u hu => hfreshL u (md hu).1)
      (fun v hv => hfreshR v (ml hv).1) (fun v hv => hfreshL v (ml hv).1) cR cL ?_ ?_
    · exact fun y hy => red_degree_of_assigned_vertex hsym red S.colour S.crossColour hbr.symm hgr.symm hbg
        S.left y (hfreshL y (ml hy).1) (hbudgetL y (ml hy).1) (ml hy).2
    · intro u hu v hv hne hr hs
      refine adj_blue_of_no_red_green hbr.symm hgr.symm hbg hne (fun he => ?_) ?_
      · exact R.independent_of_list_common_counts (hnoc red) S.right S.right_inj D
          (List.Pairwise.filter _ hn) (fun u hu => hfreshR u (md hu).1) (by omega) cR u hu v hv he
      · exact G.not_adj_of_two_neighbours_on_cut (hnoc _) S.left S.right (by decide) (by omega)
          S.left_inj S.right_inj S.disjoint S.leftException S.rightException hcut u v
          (fun i => (hfreshL u (md hu).1 i).symm) (fun j => (hfreshR u (md hu).1 j).symm)
          (fun i => (hfreshL v (md hv).1 i).symm) (fun j => (hfreshR v (md hv).1 j).symm)
          (green _ (by decide) u (hfreshL u (md hu).1) (hbudgetL u (md hu).1) hr)
          (green _ (by decide) v (hfreshL v (md hv).1) (hbudgetL v (md hv).1) hs)

/-- Select seventeen exterior vertices after the attachment restrictions
bound the total size of the two cliques and the excluded vertices. -/
theorem choose_eligible_exterior (B : Graph 33) (A : Fin a → Fin 33) (D : Fin b → Fin 33)
    (badL badR : List (Fin 33)) (bound : a + b + badL.length + badR.length ≤ 16)
    (leftBad : ∀ u, (∀ i, A i ≠ u) → (∀ j, D j ≠ u) → 3 ≤ B.neighbourCountOn A u → u ∈ badL)
    (rightBad : ∀ u, (∀ i, A i ≠ u) → (∀ j, D j ≠ u) → 3 ≤ B.neighbourCountOn D u → u ∈ badR) :
    ∃ xs : List (Fin 33), xs.length = 17 ∧ xs.Nodup ∧
      ∀ u ∈ xs, ((∀ i, A i ≠ u) ∧ (∀ j, D j ≠ u)) ∧
        B.neighbourCountOn A u ≤ 2 ∧ B.neighbourCountOn D u ≤ 2 := by
  classical
  let all := List.finRange 33
  let good := all.filter fun u => decide (((∀ i, A i ≠ u) ∧ (∀ j, D j ≠ u)) ∧
    B.neighbourCountOn A u ≤ 2 ∧ B.neighbourCountOn D u ≤ 2)
  let L := (List.finRange a).map A
  let R := (List.finRange b).map D
  have cover : all ⊆ L ++ R ++ badL ++ badR ++ good := by
    intro v hv
    simp only [List.mem_append]
    by_cases h₁ : ∃ i, A i = v
    · obtain ⟨i, hi⟩ := h₁
      exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩))))
    by_cases h₂ : ∃ j, D j = v
    · obtain ⟨j, hj⟩ := h₂
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, hj⟩))))
    have he : (∀ i, A i ≠ v) ∧ (∀ j, D j ≠ v) :=
      ⟨fun i h => h₁ ⟨i, h⟩, fun j h => h₂ ⟨j, h⟩⟩
    by_cases h₃ : 3 ≤ B.neighbourCountOn A v
    · exact Or.inl (Or.inl (Or.inr (leftBad v he.1 he.2 h₃)))
    by_cases h₄ : 3 ≤ B.neighbourCountOn D v
    · exact Or.inl (Or.inr (rightBad v he.1 he.2 h₄))
    exact Or.inr (List.mem_filter.mpr ⟨hv, decide_eq_true ⟨he, by omega, by omega⟩⟩)
  have hlen := (List.nodup_finRange 33).length_le_of_subset cover
  simp only [L, R, List.length_append, List.length_map, List.length_finRange] at hlen
  refine ⟨good.take 17, (List.length_take ..).trans (Nat.min_eq_left (by omega)),
    (List.Pairwise.filter _ (List.nodup_finRange 33)).take, fun u hu => ?_⟩
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hu)).2

/-- The graph-theoretic contradiction of answer-4. The only external
inputs are the order-15 and order-17 cases of two-colour stability. -/
theorem no_independent_fifteen_of_stability (s15 : StableSplit15) (s17 : StableSplit17)
    (paint : EdgeColouring 33) (hsym : ∀ i j, paint i j = paint j i)
    (havoid : ¬ MonochromaticC9 paint) (red : Fin 3) :
    ¬ (colourGraph paint hsym red).HasIndependentSet 15 := by
  classical
  intro hstable
  obtain ⟨S, hbr, hgr, hbg⟩ := stable15_core_in_colouring s15 paint hsym havoid red hstable
  let B := colourGraph paint hsym S.colour
  have hB : ¬ B.ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph paint hsym).mpr ⟨S.colour, h⟩)
  let all := List.finRange 33
  let outer (u : Fin 33) : Prop := (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
  let exL (u : Fin 33) := decide (outer u ∧ 3 ≤ B.neighbourCountOn S.left u)
  let exR (u : Fin 33) := decide (outer u ∧ 3 ≤ B.neighbourCountOn S.right u)
  let badL := all.filter exL
  let badR := all.filter exR
  have hbadL : badL.length + 7 ≤ 8 := B.clique_attachment_bad_list_bound hB S.left (Or.inl rfl)
    S.left_inj (fun i j h => ⟨fun he => h (S.left_inj he), S.left_clique i j h⟩)
    badL (List.Pairwise.filter _ (List.nodup_finRange 33)) (fun u hu => by
      obtain ⟨_, hp⟩ := List.mem_filter.mp hu
      have hh : outer u ∧ 3 ≤ B.neighbourCountOn S.left u := of_decide_eq_true hp
      exact ⟨hh.1.1, hh.2⟩)
  have hbadR : badR.length + S.rightSize ≤ 8 := B.clique_attachment_bad_list_bound hB S.right S.right_cases
    S.right_inj (fun i j h => ⟨fun he => h (S.right_inj he), S.right_clique i j h⟩)
    badR (List.Pairwise.filter _ (List.nodup_finRange 33)) (fun u hu => by
      obtain ⟨_, hp⟩ := List.mem_filter.mp hu
      have hh : outer u ∧ 3 ≤ B.neighbourCountOn S.right u := of_decide_eq_true hp
      exact ⟨hh.1.2, hh.2⟩)
  obtain ⟨O, hl, hon, ho⟩ := choose_eligible_exterior B S.left S.right badL badR (by omega)
    (fun u ha hb h => List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true ⟨⟨ha, hb⟩, h⟩⟩)
    (fun u ha hb h => List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true ⟨⟨ha, hb⟩, h⟩⟩)
  exact stable15_partition_contradiction paint hsym havoid S red hbr hgr hbg
    (no_independent_seventeen_of_stability s17 paint hsym havoid red) O hon hl
    (fun u hu i => ((ho u hu).1.1 i).symm) (fun u hu j => ((ho u hu).1.2 j).symm)
    (fun u hu => (ho u hu).2.1) (fun u hu => (ho u hu).2.2)

#print axioms stable15_groups_contradiction
#print axioms no_independent_fifteen_of_stability
#print axioms stable14_second_group_is_clique

end RamseyC9
