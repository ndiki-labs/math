module
import all RamseyC9.LongCycle13
import all RamseyC9.BlockDecomposition
import all RamseyC9.Cycle10Stability

namespace RamseyC9

/-- A cycle of length at least the given threshold. -/
def Graph.HasCycleAtLeast (G : Graph n) (threshold : Nat) : Prop :=
  ∃ length, threshold ≤ length ∧ ∃ vertices : Fin length → Fin n, Function.Injective vertices ∧
    ∀ i, G.Adj (vertices i) (vertices (cycleStep i 1))

def Graph.HasLongCycle (G : Graph n) : Prop := G.HasCycleAtLeast 9

/-- The finite specializations of Kopylov's theorem and of the stability
theorem of Füredi, Kostochka and Verstraëte used in the block argument. -/
structure LongCycleBounds13 : Prop where
  kopylov {m : Nat} (G : Graph m) :
    9 ≤ m → m ≤ 13 → G.IsTwoConnected → ¬ G.HasLongCycle → G.edgeCount ≤ 4 * m - 10
  stable {m : Nat} (G : Graph m) :
    12 ≤ m → m ≤ 13 → G.IsTwoConnected → ¬ G.HasLongCycle → 3 * m - 3 < G.edgeCount →
    G.HasIndependentSet (m - 4)

theorem Graph.longCycle_of_induced {G : Graph n} {b : VertexSubset n}
    (h : (G.induced b.vertex).HasLongCycle) : G.HasLongCycle := by
  obtain ⟨length, hlen, cycle, hinj, hcycle⟩ := h
  exact ⟨length, hlen, b.vertex ∘ cycle, b.injective.comp hinj, hcycle⟩

theorem VertexSubset.order_le (b : VertexSubset n) : b.order ≤ n := by
  have hsub : (List.finRange b.order).map b.vertex ⊆ List.finRange n :=
    fun _ _ => List.mem_finRange _
  have hn : ((List.finRange b.order).map b.vertex).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp fun h heq => h (b.injective heq))
  simpa using hn.length_le_of_subset hsub

theorem VertexSubset.choose_outside (b : VertexSubset n) (hsize : b.order + k ≤ n) :
    ∃ outside : Fin k → Fin n, Function.Injective outside ∧ ∀ i j, b.vertex i ≠ outside j := by
  let core := (List.finRange b.order).map b.vertex
  let pool := (List.finRange n).filter (fun x => !core.contains x)
  have hpool : (List.finRange n).countP (fun x => core.contains x) ≤ b.order := by
    rw [List.countP_eq_length_filter]
    have hsub : (List.finRange n).filter (fun x => core.contains x) ⊆ core :=
      fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
    have hn : ((List.finRange n).filter fun x => core.contains x).Nodup :=
      (List.nodup_finRange n).filter _
    simpa [core] using hn.length_le_of_subset hsub
  have hcounts := List.length_eq_countP_add_countP (fun x => core.contains x) (l := List.finRange n)
  rw [List.length_finRange] at hcounts
  have heq : (List.finRange n).countP (fun x => decide (¬ core.contains x = true)) = pool.length := by
    simp [pool, ← List.countP_eq_length_filter]
  rw [heq] at hcounts
  have hk : k ≤ pool.length := by omega
  let outside (i : Fin k) := pool[i.val]'(Nat.lt_of_lt_of_le i.isLt hk)
  have hnodup : pool.Nodup := (List.nodup_finRange n).filter _
  refine ⟨outside, fun i j heq => Fin.ext (hnodup.eq_of_getElem_eq _ _ heq), ?_⟩
  intro i j heq
  have hno : (!core.contains (outside j)) = true :=
    (List.mem_filter.mp (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt hk))).2
  have hmem : core.contains (outside j) = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i, List.mem_finRange i, heq⟩)
  exact (by simpa using hno : outside j ∉ core) (List.contains_iff_mem.mp hmem)

private theorem TwoColouring.counts_on_sum (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (colour : Bool)
    (side : Fin m → Fin n) (v : Fin n) (hfresh : ∀ i, v ≠ side i) :
    (paint.graph hsym colour).neighbourCountOn side v +
      (paint.graph hsym (!colour)).neighbourCountOn side v = m := by
  classical
  rw [Graph.neighbourCountOn_eq_countP, Graph.neighbourCountOn_eq_countP]
  have hp : (paint.graph hsym (!colour)).neighbourProfile side v =
      (fun i => !(paint.graph hsym colour).neighbourProfile side v i) := by
    funext i
    cases h : paint v (side i) <;> cases colour <;>
      simp [Graph.neighbourProfile, TwoColouring.graph, hfresh i, h]
  rw [hp]
  simpa using (List.length_eq_countP_add_countP
    ((paint.graph hsym colour).neighbourProfile side v) (l := List.finRange m)).symm

private def pairIndex (i : Fin 10) : Fin 5 := ⟨i.val / 2, by omega⟩

private theorem even_step : ∀ i : Fin 10, i.val % 2 = 0 →
    (cycle10Step i 1).val % 2 = 1 ∧ pairIndex (cycle10Step i 1) = pairIndex i := by decide

private theorem odd_step : ∀ i : Fin 10, i.val % 2 ≠ 0 →
    (cycle10Step i 1).val % 2 = 0 ∧ pairIndex (cycle10Step i 1) = cycleStep (pairIndex i) 1 := by
  decide

/-- Five vertices outside a block of order seven or eight yield an opposite-colour
10-cycle by choosing distinct common neighbours of cyclically successive pairs. -/
theorem TwoColouring.cycle10_of_small_block (paint : TwoColouring 13)
    (hsym : ∀ u v, paint u v = paint v u) (colour : Bool)
    (decomp : (paint.graph hsym colour).BlockDecomposition)
    (b : VertexSubset 13) (hb : b ∈ decomp.blocks) (hlo : 7 ≤ b.order) (hhi : b.order ≤ 8) :
    paint.MonochromaticC10 := by
  obtain ⟨outside, hinj, hfresh⟩ := b.choose_outside (k := 5) (by omega)
  let G := paint.graph hsym (!colour)
  have hdeg (i : Fin 5) : b.order ≤ G.neighbourCountOn b.vertex (outside i) + 1 := by
    have hred := (paint.graph hsym colour).neighbourCountOn_le_one b.vertex (outside i)
      (decomp.outside_attachment b hb (outside i) (fun j => hfresh j i))
    have hsum := paint.counts_on_sum hsym colour b.vertex (outside i) (fun j => (hfresh j i).symm)
    change _ + G.neighbourCountOn _ _ = _ at hsum
    omega
  obtain ⟨chosen, hc, hcommon⟩ :=
    G.commonNeighbour_representatives b.vertex outside (fun i => outside (cycleStep i 1)) (by
      intro i
      have hg := G.commonNeighbourCountOn_lower b.vertex (outside i) (outside (cycleStep i 1))
      have h₁ := hdeg i
      have h₂ := hdeg (cycleStep i 1)
      omega)
  let cycle (i : Fin 10) :=
    if i.val % 2 = 0 then outside (pairIndex i) else b.vertex (chosen (pairIndex i))
  refine ⟨cycle, ?_, !colour, ?_⟩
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
    · have he := congrArg Fin.val (hc (b.injective (by simpa [cycle, hi, hj] using h)))
      change i.val / 2 = j.val / 2 at he
      omega
  · intro i
    by_cases hi : i.val % 2 = 0
    · obtain ⟨hj, hidx⟩ := even_step i hi
      have hne : (cycle10Step i 1).val % 2 ≠ 0 := by omega
      simpa [cycle, hi, hne, hidx] using (hcommon (pairIndex i)).1.2
    · obtain ⟨hj, hidx⟩ := odd_step i hi
      simpa [cycle, hi, hj, hidx] using (G.symmetric (hcommon (pairIndex i)).2).2

private theorem TwoColouring.edge_count_sum (paint : TwoColouring 13)
    (hsym : ∀ u v, paint u v = paint v u) :
    (paint.graph hsym false).edgeCount + (paint.graph hsym true).edgeCount = 78 := by
  classical
  let p := fun e : Fin 13 × Fin 13 => decide ((paint.graph hsym false).Adj e.1 e.2)
  have hlen : (edgePairs 13).length = 78 := by decide
  have hcount := List.length_eq_countP_add_countP p (l := edgePairs 13)
  rw [hlen] at hcount
  unfold Graph.edgeCount
  rw [hcount]
  congr 1
  apply List.countP_congr
  intro e he
  have hne := Fin.ne_of_lt (edgePairs_lt_of_mem he)
  cases h : paint e.1 e.2 <;> simp [p, TwoColouring.graph, hne, h]

private theorem Graph.BlockDecomposition.exists_block_ge_seven {G : Graph 13}
    (decomp : G.BlockDecomposition) (hdense : 39 ≤ G.edgeCount) :
    ∃ b ∈ decomp.blocks, 7 ≤ b.order := by
  apply Classical.byContradiction
  intro h
  have local_bound (b : VertexSubset 13) (hb : b ∈ decomp.blocks) :
      (G.induced b.vertex).edgeCount ≤ 3 * (b.order - 1) := by
    have hs : b.order ≤ 6 := by
      have : ¬ 7 ≤ b.order := fun hge => h ⟨b, hb, hge⟩
      omega
    have table : ∀ k : Fin 7, cycleFreeEdgeBound k.val ≤ 3 * (k.val - 1) := by decide
    exact Nat.le_trans ((G.induced b.vertex).edge_count_le_small_bound (by omega)) (table ⟨b.order, by omega⟩)
  have sum_bound (pieces : List (VertexSubset 13)) (hsub : pieces ⊆ decomp.blocks) :
      (pieces.map fun b => (G.induced b.vertex).edgeCount).sum ≤
        3 * (pieces.map fun b => b.order - 1).sum := by
    induction pieces with
    | nil => simp
    | cons b rest ih =>
      have head := local_bound b (hsub (by simp))
      have tail := ih (fun _ hmem => hsub (List.mem_cons_of_mem _ hmem))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      omega
  have hcost := decomp.vertex_budget
  have hsum := sum_bound decomp.blocks (fun _ hmem => hmem)
  rw [decomp.edge_sum] at hdense
  omega

private theorem Graph.BlockDecomposition.remainder_edge_bound {G : Graph 13}
    (decomp : G.BlockDecomposition) (b : VertexSubset 13) (hb : b ∈ decomp.blocks)
    (hlo : 9 ≤ b.order) :
    G.edgeCount ≤ (G.induced b.vertex).edgeCount + cycleFreeEdgeBound (14 - b.order) := by
  obtain ⟨before, after, hpieces⟩ := List.append_of_mem hb
  let rest := (before ++ after).map fun v => (v.order, (G.induced v.vertex).edgeCount)
  have hcost := decomp.vertex_budget
  rw [hpieces] at hcost
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hcost
  have hrestCost : (rest.map fun p => p.1 - 1).sum ≤ 13 - b.order := by
    simp only [rest, List.map_map, Function.comp_def, List.map_append, List.sum_append]
    omega
  have hcostEach (v : VertexSubset 13) (hv : v ∈ before ++ after) :
      v.order - 1 ≤ 13 - b.order := by
    have hmem : v.order - 1 ∈ rest.map (fun p => p.1 - 1) :=
      List.mem_map.mpr ⟨(v.order, (G.induced v.vertex).edgeCount), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩
    have le_sum (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
      induction xs with
      | nil => simp at hx
      | cons a as ih =>
        rcases List.mem_cons.mp hx with rfl | hm
        · simp
        · have h := ih hm
          simp only [List.sum_cons]
          omega
    exact Nat.le_trans (le_sum _ _ hmem) hrestCost
  have hrest := exterior_edges_le rest (13 - b.order) (by omega) hrestCost (by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hin : v ∈ decomp.blocks := by
      rw [hpieces]
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hsize := hcostEach v hv
    exact ⟨decomp.order_ge_two v hin, (G.induced v.vertex).edge_count_le_small_bound (by omega)⟩)
  have hsize := b.order_le
  rw [show 13 - b.order + 1 = 14 - b.order by omega] at hrest
  simp only [rest, List.map_map, Function.comp_def, List.map_append, List.sum_append] at hrest
  rw [decomp.edge_sum, hpieces]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem TwoColouring.no_longCycle_in_colour (paint : TwoColouring 13)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool)
    (h9 : ¬ paint.MonochromaticC9) (h10 : ¬ paint.MonochromaticC10) :
    ¬ (paint.graph hsym c).HasLongCycle := by
  rintro ⟨length, hlo, vertices, hinj, hcycle⟩
  let b : VertexSubset 13 := ⟨length, vertices, hinj⟩
  have hhi : length ≤ 13 := b.order_le
  have hmono : paint.MonochromaticCycle length := ⟨vertices, hinj, c, fun i => (hcycle i).2⟩
  exact paint.no_cycle_from_nine_through_thirteen hsym h9 h10 hlo hhi hmono

private theorem TwoColouring.opposite_adj (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool) {a b : Fin n} (hne : a ≠ b)
    (h : ¬ (paint.graph hsym c).Adj a b) : (paint.graph hsym (!c)).Adj a b := by
  refine ⟨hne, ?_⟩
  have hc : paint a b ≠ c := fun heq => h ⟨hne, heq⟩
  cases c <;> cases heq : paint a b <;> simp_all

private theorem TwoColouring.cycle9_of_stable_block (paint : TwoColouring 13)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool)
    (decomp : (paint.graph hsym c).BlockDecomposition)
    (b : VertexSubset 13) (hb : b ∈ decomp.blocks) (hsize : 12 ≤ b.order)
    (hstable : ((paint.graph hsym c).induced b.vertex).HasIndependentSet (b.order - 4)) :
    paint.MonochromaticC9 := by
  obtain ⟨indep, hinj, hnone⟩ := hstable
  let opposite := paint.graph hsym (!c)
  by_cases hfull : 13 ≤ b.order
  · let vertices : Fin 9 → Fin 13 := b.vertex ∘ indep ∘ Fin.castLE (by omega)
    have hvertices : Function.Injective vertices :=
      b.injective.comp (hinj.comp (fun _ _ h => Fin.ext (congrArg (fun x : Fin (b.order - 4) => x.val) h)))
    have hn : ∀ i : Fin 9, i ≠ next i := by decide
    refine ⟨vertices, hvertices, !c, fun i => ?_⟩
    exact (paint.opposite_adj hsym c (fun heq => hn i (hvertices heq)) (hnone _ _)).2
  · obtain ⟨outside, hfresh⟩ := b.exists_outside (by omega)
    let cast : Fin 8 → Fin (b.order - 4) := Fin.castLE (by omega)
    let clique : Fin 8 → Fin 13 := b.vertex ∘ indep ∘ cast
    have hclique : Function.Injective clique :=
      b.injective.comp (hinj.comp (fun _ _ h => Fin.ext (congrArg (fun x : Fin (b.order - 4) => x.val) h)))
    have hdeg := (paint.graph hsym c).neighbourCountOn_le_one clique outside (by
      intro i j hi hj
      exact Fin.ext (congrArg (fun x : Fin (b.order - 4) => x.val)
        (hinj (decomp.outside_attachment b hb outside hfresh _ _ hi hj))))
    have hsum := paint.counts_on_sum hsym c clique outside (fun i => (hfresh (indep (cast i))).symm)
    change _ + opposite.neighbourCountOn _ _ = _ at hsum
    obtain ⟨i, hi, _⟩ := opposite.exists_neighbourOn_avoiding clique outside [] (by simp; omega)
    obtain ⟨j, hj, hne⟩ := opposite.exists_neighbourOn_avoiding clique outside [i] (by simp; omega)
    have hij : i ≠ j := fun heq => hne (by simp [heq])
    obtain ⟨path, hmem⟩ := Graph.clique_paths (G := opposite) clique hclique
      (fun u v huv => paint.opposite_adj hsym c (fun h => huv (hclique h)) (hnone _ _))
      i j hij (by decide : 0 < 7) (by decide : 7 < 8)
    exact paint.monochromatic_of_cycle hsym (!c) (opposite.containsC9_of_seven_path path outside
      (fun k => by obtain ⟨u, hu⟩ := hmem k; rw [hu]; exact hfresh _) hi (opposite.symmetric hj))

/-- Discharge the 13-vertex two-colour input from the block decomposition
and the indicated finite Kopylov bounds. -/
theorem cycle10_ramsey13_of_dense_block_bounds
    (kopylov : ∀ {m} (G : Graph m), 9 ≤ m → m ≤ 13 → G.IsTwoConnected →
      ¬ G.HasLongCycle → G.edgeCount ≤ 4 * m - 10)
    (stable : ∀ {m} (G : Graph m), 12 ≤ m → m ≤ 13 → G.IsTwoConnected →
      ¬ G.HasLongCycle → m + 26 ≤ G.edgeCount → G.HasIndependentSet (m - 4))
    (blocks : ∀ G : Graph 13, Nonempty G.BlockDecomposition) : Cycle10Ramsey13 := by
  intro paint hsym h9
  apply Classical.byContradiction
  intro h10
  have htotal := paint.edge_count_sum hsym
  have hdense : ∃ c : Bool, 39 ≤ (paint.graph hsym c).edgeCount := by
    by_cases h : 39 ≤ (paint.graph hsym false).edgeCount
    · exact ⟨false, h⟩
    · exact ⟨true, by omega⟩
  obtain ⟨c, hc⟩ := hdense
  let G := paint.graph hsym c
  obtain ⟨decomp⟩ := blocks G
  obtain ⟨b, hb, hlo⟩ := decomp.exists_block_ge_seven hc
  by_cases hsmall : b.order ≤ 8
  · exact h10 (paint.cycle10_of_small_block hsym c decomp b hb hlo hsmall)
  have hhi := b.order_le
  have hconnected : (G.induced b.vertex).IsTwoConnected := by
    rcases decomp.connected b hb with h | h
    · omega
    · exact h
  have hnolong : ¬ (G.induced b.vertex).HasLongCycle :=
    fun h => paint.no_longCycle_in_colour hsym c h9 h10 (Graph.longCycle_of_induced h)
  have hrem := decomp.remainder_edge_bound b hb (by omega)
  have hlocal := kopylov (G.induced b.vertex) (by omega) hhi hconnected hnolong
  have arithmetic : ∀ m : Fin 14, 9 ≤ m.val →
      ∀ e : Fin 79, 39 ≤ e.val + cycleFreeEdgeBound (14 - m.val) →
        e.val ≤ 4 * m.val - 10 → 12 ≤ m.val ∧ m.val + 26 ≤ e.val := by decide
  have hbelow : (G.induced b.vertex).edgeCount < 79 := by omega
  have horder : 9 ≤ b.order := by omega
  have hminal : 39 ≤ (G.induced b.vertex).edgeCount + cycleFreeEdgeBound (14 - b.order) :=
    Nat.le_trans hc hrem
  have hmin := arithmetic ⟨b.order, by omega⟩ horder
    ⟨(G.induced b.vertex).edgeCount, hbelow⟩ hminal hlocal
  have hstable := stable (G.induced b.vertex) hmin.1 hhi hconnected hnolong hmin.2
  exact h9 (paint.cycle9_of_stable_block hsym c decomp b hb hmin.1 hstable)

theorem cycle10_ramsey13_of_block_bounds (bounds : LongCycleBounds13)
    (blocks : ∀ G : Graph 13, Nonempty G.BlockDecomposition) : Cycle10Ramsey13 :=
  cycle10_ramsey13_of_dense_block_bounds bounds.kopylov
    (fun G hlo hhi hc hn hd => bounds.stable G hlo hhi hc hn (by omega)) blocks

/-- The resulting independence bound from `answer-4`, with the remaining
graph-theoretic premises stated explicitly. -/
theorem no_independent_fifteen_of_block_bounds (bounds : LongCycleBounds13)
    (blocks : ∀ G : Graph 13, Nonempty G.BlockDecomposition) (paint : EdgeColouring 33)
    (hsym : ∀ i j, paint i j = paint j i) (havoid : ¬ MonochromaticC9 paint) (red : Fin 3) :
    ¬ (colourGraph paint hsym red).HasIndependentSet 15 :=
  no_independent_fifteen_of_cycle10_ramsey13
    (cycle10_ramsey13_of_block_bounds bounds blocks) paint hsym havoid red

/-- The two-colour input at order 13 follows from the finite Kopylov bounds. -/
theorem cycle10_ramsey13_of_kopylov_bounds (bounds : LongCycleBounds13) : Cycle10Ramsey13 :=
  cycle10_ramsey13_of_block_bounds bounds Graph.exists_blockDecomposition

theorem no_independent_fifteen_of_kopylov_bounds (bounds : LongCycleBounds13)
    (paint : EdgeColouring 33) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ MonochromaticC9 paint) (red : Fin 3) :
    ¬ (colourGraph paint hsym red).HasIndependentSet 15 :=
  no_independent_fifteen_of_cycle10_ramsey13
    (cycle10_ramsey13_of_kopylov_bounds bounds) paint hsym havoid red

#print axioms TwoColouring.cycle10_of_small_block
#print axioms cycle10_ramsey13_of_block_bounds
#print axioms no_independent_fifteen_of_block_bounds
#print axioms cycle10_ramsey13_of_kopylov_bounds
#print axioms no_independent_fifteen_of_kopylov_bounds

end RamseyC9
