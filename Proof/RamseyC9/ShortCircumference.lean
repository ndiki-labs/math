module
import all RamseyC9.KopylovNine

namespace RamseyC9

private theorem Graph.block_edges_of_short_circumference {G : Graph n}
    (pathLemma : ∀ m, m ≤ n → KopylovPathLemmaNine m) (hno : ¬ G.HasLongCycle)
    (D : G.BlockDecomposition) (b : VertexSubset n) (hb : b ∈ D.blocks) :
    (G.induced b.vertex).edgeCount ≤ shortCircumferenceBlockBound b.order := by
  by_cases h : b.order ≤ 8
  · have heq : shortCircumferenceBlockBound b.order = cycleFreeEdgeBound b.order := by
      have table : ∀ s : Fin 9, shortCircumferenceBlockBound s.val = cycleFreeEdgeBound s.val := by decide
      exact table ⟨b.order, by omega⟩
    rw [heq]
    exact (G.induced b.vertex).edge_count_le_small_bound h
  · have hconn : (G.induced b.vertex).IsTwoConnected := by
      rcases D.connected b hb with htwo | hconn
      · omega
      · exact hconn
    rw [shortCircumferenceBlockBound, ite_eq_right h]
    exact Graph.kopylov_nine_of_path_lemma (pathLemma b.order b.order_le) (by omega) hconn
      (fun hc => hno (G.longCycle_of_induced hc))

private theorem Graph.edgeCount_le_shortCircumferenceBudget {G : Graph n}
    (pathLemma : ∀ m, m ≤ n → KopylovPathLemmaNine m) (hno : ¬ G.HasLongCycle) (hn : n ≤ 16) :
    G.edgeCount ≤ shortCircumferenceBudget (n - 1) := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let records := D.blocks.map fun b => (b.order, (G.induced b.vertex).edgeCount)
  have hcost : (records.map fun b => b.1 - 1).sum ≤ n - 1 := by
    simpa only [records, List.map_map, Function.comp_def] using D.vertex_budget
  have hentry : ∀ b ∈ records, 2 ≤ b.1 ∧ b.2 ≤ shortCircumferenceBlockBound b.1 := by
    intro b hb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact ⟨D.order_ge_two v hv, G.block_edges_of_short_circumference pathLemma hno D v hv⟩
  have h := block_edges_le_shortCircumferenceBudget records (n - 1) (by omega) hcost hentry
  rw [D.edge_sum]
  simpa only [records, List.map_map, Function.comp_def] using h

private theorem shortCircumferenceBlockBound_le (m : Nat) :
    shortCircumferenceBlockBound m ≤ 4 * (m - 1) := by
  by_cases h : m ≤ 8
  · have test : ∀ s : Fin 9, shortCircumferenceBlockBound s.val ≤ 4 * (s.val - 1) := by decide
    exact test ⟨m, by omega⟩
  · rw [shortCircumferenceBlockBound, ite_eq_right h]
    omega

private theorem Graph.edgeCount_le_four_mul_pred_of_short_circumference {G : Graph n}
    (pathLemma : ∀ m, m ≤ n → KopylovPathLemmaNine m) (hno : ¬ G.HasLongCycle) :
    G.edgeCount ≤ 4 * (n - 1) := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  have bound (pieces : List (VertexSubset n)) (hsub : pieces ⊆ D.blocks) :
      (pieces.map fun b => (G.induced b.vertex).edgeCount).sum ≤
        4 * (pieces.map fun b => b.order - 1).sum := by
    induction pieces with
    | nil => simp
    | cons b rest ih =>
      have hhead := Nat.le_trans (G.block_edges_of_short_circumference pathLemma hno D b (hsub (by simp)))
        (shortCircumferenceBlockBound_le b.order)
      have htail := ih (fun _ hm => hsub (List.mem_cons_of_mem _ hm))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add hhead htail
  rw [D.edge_sum]
  exact Nat.le_trans (bound _ (fun _ h => h)) (Nat.mul_le_mul_left _ D.vertex_budget)

/-- The circumference-at-most-eight branch of the extremal bound in the
Ramsey reduction. It uses the same single path lemma as the block bound. -/
theorem Graph.cycleFreeEdgeBound_of_short_circumference {G : Graph n}
    (pathLemma : ∀ m, m ≤ n → KopylovPathLemmaNine m) (hno : ¬ G.HasLongCycle) :
    G.edgeCount ≤ cycleFreeEdgeBound n := by
  by_cases hn : n ≤ 16
  · have table : ∀ t : Fin 17, shortCircumferenceBudget (t.val - 1) ≤ cycleFreeEdgeBound t.val := by decide
    exact Nat.le_trans (G.edgeCount_le_shortCircumferenceBudget pathLemma hno hn) (table ⟨n, by omega⟩)
  · have hmul : 16 * (n - 1) ≤ n * n :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have hdiv : 4 * (n - 1) ≤ n * n / 4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
    unfold cycleFreeEdgeBound
    rw [ite_eq_right (by omega : ¬ n < 9), ite_eq_right (by omega : ¬ n < 14)]
    exact Nat.le_trans (G.edgeCount_le_four_mul_pred_of_short_circumference pathLemma hno) hdiv

/-- Combine the short-circumference proof with the remaining extremal bound
for graphs that contain a cycle of length at least nine. -/
theorem cycleFreeEdgeBound_of_path_lemma_and_long_cycles
    (pathLemma : ∀ n, KopylovPathLemmaNine n)
    (long_cycles : ∀ (n : Nat) (G : Graph n), ¬ G.ContainsC9 → G.HasLongCycle →
      G.edgeCount ≤ cycleFreeEdgeBound n) :
    ∀ (n : Nat) (G : Graph n), ¬ G.ContainsC9 → G.edgeCount ≤ cycleFreeEdgeBound n := by
  classical
  intro n G hno
  by_cases h : G.HasLongCycle
  · exact long_cycles n G hno h
  · exact G.cycleFreeEdgeBound_of_short_circumference (fun m _ => pathLemma m) h

/-- The short-circumference part of the order-16 base case, with no clique
restriction needed. The maximum block budget at cost 15 is 57. -/
theorem Graph.edgeCount_le_densityBound16_of_short_circumference {G : Graph 16}
    (pathLemma : ∀ m, m ≤ 16 → KopylovPathLemmaNine m) (hno : ¬ G.HasLongCycle) : G.edgeCount ≤ densityBound 16 := by
  exact Nat.le_trans (G.edgeCount_le_shortCircumferenceBudget pathLemma hno (by decide))
    (by decide : shortCircumferenceBudget (16 - 1) ≤ densityBound 16)

theorem Graph.cycleFreeEdgeBound_of_no_long_cycle {G : Graph n} (hno : ¬ G.HasLongCycle) :
    G.edgeCount ≤ cycleFreeEdgeBound n :=
  G.cycleFreeEdgeBound_of_short_circumference (fun m _ => kopylovPathLemmaNine m) hno

theorem Graph.edgeCount_le_four_mul_pred_of_no_long_cycle {G : Graph n} (hno : ¬ G.HasLongCycle) :
    G.edgeCount ≤ 4 * (n - 1) :=
  G.edgeCount_le_four_mul_pred_of_short_circumference (fun m _ => kopylovPathLemmaNine m) hno

theorem Graph.edgeCount_le_densityBound16_of_no_long_cycle {G : Graph 16}
    (hno : ¬ G.HasLongCycle) : G.edgeCount ≤ densityBound 16 :=
  G.edgeCount_le_densityBound16_of_short_circumference (fun m _ => kopylovPathLemmaNine m) hno

theorem Graph.edgeCountIn_eq_cross_sum (G : Graph n) (left right : List (Fin n))
    (noLeft : ∀ u ∈ left, ∀ v ∈ left, ¬ G.Adj u v)
    (noRight : ∀ u ∈ right, ∀ v ∈ right, ¬ G.Adj u v) :
    G.edgeCountIn (left ++ right) = (left.map (G.degreeIn right)).sum := by
  classical
  have independent (xs : List (Fin n)) (no : ∀ u ∈ xs, ∀ v ∈ xs, ¬ G.Adj u v) :
      G.edgeCountIn xs = 0 := by
    induction xs with
    | nil => rfl
    | cons u tail ih =>
      have degree : G.degreeIn tail u = 0 := by
        unfold Graph.degreeIn
        apply List.countP_eq_zero.mpr
        intro v hv edge
        exact no u (by simp) v (List.mem_cons_of_mem _ hv) (of_decide_eq_true edge)
      rw [Graph.edgeCountIn, degree, ih (fun a ha b hb => no a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
  simp only [G.edgeCountIn_append, independent left noLeft, independent right noRight, Nat.zero_add]

/-- Counting only the edges across a bipartition gives the product of the
two part sizes, which is at most the balanced product. -/
theorem Graph.edgeCount_le_quarter_of_bipartite {G : Graph n} (h : G.Bipartite) :
    G.edgeCount ≤ n * n / 4 := by
  classical
  obtain ⟨part, cross⟩ := h
  let vertices := List.finRange n
  let left := vertices.filter part
  let right := vertices.filter fun u => !part u
  have perm : (left ++ right).Perm vertices := List.filter_append_perm part vertices
  have size : left.length + right.length = n := by
    simpa only [vertices, List.length_append, List.length_finRange] using perm.length_eq
  have prod : (left.map (G.degreeIn right)).sum ≤ left.length * right.length := by
    have bound (xs : List (Fin n)) : (xs.map (G.degreeIn right)).sum ≤ xs.length * right.length := by
      induction xs with
      | nil => simp
      | cons u tail ih =>
        have hd : G.degreeIn right u ≤ right.length := by
          unfold Graph.degreeIn
          exact List.countP_le_length
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    exact bound left
  have hp : ∀ a b : Nat, 4 * (a * b) ≤ (a + b) * (a + b) := by
    have ordered (a b : Nat) (hab : a ≤ b) : 4 * (a * b) ≤ (a + b) * (a + b) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm k a]
      omega
    intro a b
    by_cases h : a ≤ b
    · exact ordered a b h
    · simpa only [Nat.add_comm a b, Nat.mul_comm a b] using ordered b a (by omega)
  rw [← G.edgeCountIn_finRange, ← G.edgeCountIn_perm perm]
  rw [G.edgeCountIn_eq_cross_sum left right]
  · refine Nat.le_trans prod ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_)
    have hq := hp left.length right.length
    rw [size] at hq
    simpa only [Nat.mul_comm] using hq
  · intro u hu v hv edge
    exact cross u v edge ((List.mem_filter.mp hu).2.trans (List.mem_filter.mp hv).2.symm)
  · intro u hu v hv edge
    have pu : part u = false := by simpa using (List.mem_filter.mp hu).2
    have pv : part v = false := by simpa using (List.mem_filter.mp hv).2
    exact cross u v edge (pu.trans pv.symm)

private theorem quarter_le_cycleFreeEdgeBound (n : Nat) : n * n / 4 ≤ cycleFreeEdgeBound n := by
  by_cases h : n < 14
  · exact (show ∀ m : Fin 14, m.val * m.val / 4 ≤ cycleFreeEdgeBound m.val by decide) ⟨n, h⟩
  · unfold cycleFreeEdgeBound
    rw [ite_eq_right (by omega : ¬ n < 9), ite_eq_right h]
    exact Nat.le_refl _

theorem Graph.cycleFreeEdgeBound_of_bipartite {G : Graph n} (h : G.Bipartite) :
    G.edgeCount ≤ cycleFreeEdgeBound n :=
  Nat.le_trans (G.edgeCount_le_quarter_of_bipartite h) (quarter_le_cycleFreeEdgeBound n)

/-- Brandt's edge threshold for forcing the missing cycle when a
nonbipartite graph contains a cycle of length at least nine. -/
def brandtThreshold (n : Nat) : Nat := (n - 1) * (n - 1) / 4 + 1

def BrandtNineThrough (limit : Nat) : Prop :=
  ∀ (n : Nat) (G : Graph n), n ≤ limit → ¬ G.Bipartite → G.HasLongCycle →
    brandtThreshold n < G.edgeCount → G.ContainsC9

/-- The only use of Brandt in the small-block extremal bound. -/
theorem Graph.cycleFreeEdgeBound_of_brandt_nine {G : Graph n}
    (brandt : BrandtNineThrough 24) (hn : n ≤ 24) (hno : ¬ G.ContainsC9) :
    G.edgeCount ≤ cycleFreeEdgeBound n := by
  classical
  by_cases h : G.HasLongCycle
  · by_cases bipartite : G.Bipartite
    · exact G.cycleFreeEdgeBound_of_bipartite bipartite
    · have size : 9 ≤ n := by
        obtain ⟨m, hm, cycle, hinj, _⟩ := h
        exact Nat.le_trans hm (VertexSubset.order_le ⟨m, cycle, hinj⟩)
      have table : ∀ m : Fin 25, 9 ≤ m.val → brandtThreshold m.val ≤ cycleFreeEdgeBound m.val := by decide
      have stop : G.edgeCount ≤ brandtThreshold n :=
        Nat.le_of_not_gt fun dense => hno (brandt n G hn bipartite h dense)
      exact Nat.le_trans stop (table ⟨n, by omega⟩ size)
  · exact G.cycleFreeEdgeBound_of_no_long_cycle h

theorem Graph.edgeCount_le_densityBound16_of_brandt_nine {G : Graph 16}
    (brandt : BrandtNineThrough 24) (noCycle : ¬ G.ContainsC9) (nonbipartite : ¬ G.Bipartite) :
    G.edgeCount ≤ densityBound 16 := by
  classical
  by_cases h : G.HasLongCycle
  · change G.edgeCount ≤ brandtThreshold 16
    exact Nat.le_of_not_gt fun dense => noCycle (brandt 16 G (by decide) nonbipartite h dense)
  · exact G.edgeCount_le_densityBound16_of_no_long_cycle h

#print axioms Graph.edgeCount_le_quarter_of_bipartite
#print axioms Graph.cycleFreeEdgeBound_of_brandt_nine
#print axioms Graph.edgeCount_le_densityBound16_of_brandt_nine
#print axioms Graph.cycleFreeEdgeBound_of_short_circumference
#print axioms Graph.edgeCount_le_densityBound16_of_short_circumference
#print axioms Graph.cycleFreeEdgeBound_of_no_long_cycle
#print axioms Graph.edgeCount_le_densityBound16_of_no_long_cycle

end RamseyC9
