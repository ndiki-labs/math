module
import all RamseyC9.BlockDecomposition
import all RamseyC9.LowerBound
import all RamseyC9.SixRedPaths
import all RamseyC9.DenseBlock
import all RamseyC9.SmallCycleExclusion

namespace RamseyC9

/-- The block budget needs the extremal bound only on small two-connected
graphs. Every large block above its edge threshold enters the hereditary
density argument once the two forbidden subgraphs are excluded. -/
theorem isRamseyNumber33_of_small_block_reductions
    (independence_bound : ∀ (colour : EdgeColouring 33)
      (hsym : ∀ u v, colour u v = colour v u), ¬ MonochromaticC9 colour →
        ∀ c, ¬ (colourGraph colour hsym c).HasIndependentSet 13)
    (decomposition : ∀ G : Graph 33, Nonempty G.BlockDecomposition)
    (extremal_bound : ∀ (n : Nat) (G : Graph n), n ≤ 24 → G.IsTwoConnected → ¬ G.ContainsC9 →
      G.edgeCount ≤ cycleFreeEdgeBound n)
    (block_restrictions : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      25 ≤ b.order → b.order ≤ 33 → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        DensityRestrictions (G.induced b.vertex))
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  classical
  apply ramsey_number_iff_upper_bound.mpr
  intro colour hsym
  by_cases hcycle : MonochromaticC9 colour
  · exact hcycle
  · exfalso
    obtain ⟨c, hdense, havoid⟩ := exists_dense_c9_free_colourGraph colour hsym hcycle
    let G := colourGraph colour hsym c
    obtain ⟨blocks⟩ := decomposition G
    obtain ⟨block, hmem, hlo, hhi, hedges, hconn, _⟩ :=
      Graph.exists_large_block_of_small_bounds blocks hdense havoid extremal_bound
    let B := G.induced block.vertex
    have hclass := block_restrictions G blocks block hmem hlo hhi hconn havoid
      (independence_bound colour hsym hcycle c) hedges
    obtain ⟨n, H, hnlo, hnhi, hH, hHdense, hmin⟩ := exists_minimal_dense_graph B
      (by omega) hhi hclass (densityBound_lt_of_large_block B hlo hhi hedges)
    exact exclude_minimal n H hnlo hnhi hH hHdense hmin

/-- Compose the checked reductions for a supplied block decomposition. -/
theorem isRamseyNumber33_of_reductions
    (independence_bound : ∀ (colour : EdgeColouring 33)
      (hsym : ∀ u v, colour u v = colour v u), ¬ MonochromaticC9 colour →
        ∀ c, ¬ (colourGraph colour hsym c).HasIndependentSet 13)
    (decomposition : ∀ G : Graph 33, Nonempty G.BlockDecomposition)
    (extremal_bound : ∀ (n : Nat) (G : Graph n), ¬ G.ContainsC9 →
      G.edgeCount ≤ cycleFreeEdgeBound n)
    (block_restrictions : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      25 ≤ b.order → b.order ≤ 33 → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        (b.order = 32 ∨ b.order = 33) ∧ DensityRestrictions (G.induced b.vertex))
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 :=
  isRamseyNumber33_of_small_block_reductions independence_bound decomposition
    (fun n G _ _ h => extremal_bound n G h)
    (fun G D b hb hlo hhi hconn hno hind hd =>
      (block_restrictions G D b hb hlo hhi hconn hno hind hd).2)
    exclude_minimal

/-- Compose the Ramsey proof from its four remaining graph-theoretic obligations. -/
theorem isRamseyNumber33_of_remaining_reductions
    (independence_bound : ∀ (colour : EdgeColouring 33)
      (hsym : ∀ u v, colour u v = colour v u), ¬ MonochromaticC9 colour →
        ∀ c, ¬ (colourGraph colour hsym c).HasIndependentSet 13)
    (extremal_bound : ∀ (n : Nat) (G : Graph n), ¬ G.ContainsC9 →
      G.edgeCount ≤ cycleFreeEdgeBound n)
    (block_restrictions : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      25 ≤ b.order → b.order ≤ 33 → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        (b.order = 32 ∨ b.order = 33) ∧ DensityRestrictions (G.induced b.vertex))
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 :=
  isRamseyNumber33_of_reductions independence_bound Graph.exists_blockDecomposition
    extremal_bound block_restrictions exclude_minimal

/-- Compose the Ramsey proof from the three remaining graph-theoretic obligations. -/
theorem isRamseyNumber33_of_graph_bounds
    (extremal_bound : ∀ (n : Nat) (G : Graph n), ¬ G.ContainsC9 →
      G.edgeCount ≤ cycleFreeEdgeBound n)
    (block_restrictions : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      25 ≤ b.order → b.order ≤ 33 → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        (b.order = 32 ∨ b.order = 33) ∧ DensityRestrictions (G.induced b.vertex))
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 :=
  isRamseyNumber33_of_remaining_reductions no_independent_thirteen extremal_bound
    block_restrictions exclude_minimal

/-- The independence, block decomposition and small-block extremal bounds
are verified. Only the forbidden subgraphs and the minimal graph remain. -/
theorem isRamseyNumber33_of_block_restrictions
    (block_restrictions : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      25 ≤ b.order → b.order ≤ 33 → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        ¬ (G.induced b.vertex).ContainsClique 6 ∧ ¬ (G.induced b.vertex).ContainsInducedK44)
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_small_block_reductions no_independent_thirteen Graph.exists_blockDecomposition
    (fun _ G hn _ hno => G.small_block_extremal_bound hn hno) _ exclude_minimal
  intro G blocks b hb hlo hhi hconn hno hind hd
  obtain ⟨clique, cut⟩ := block_restrictions G blocks b hb hlo hhi hconn hno hind hd
  refine ⟨fun h => hno (G.containsC9_of_induced b.vertex b.injective h), ?_, clique, cut⟩
  rintro ⟨stable, hinj, hedges⟩
  exact hind ⟨b.vertex ∘ stable, b.injective.comp hinj, hedges⟩

private theorem Graph.BlockDecomposition.no_disjoint_stable_twelves {G : Graph 33}
    (blocks : G.BlockDecomposition) (b : VertexSubset 33) (hb : b ∈ blocks.blocks)
    (order : b.order = 32) (indep : ¬G.HasIndependentSet 13) :
    (G.induced b.vertex).NoDisjointStableTwelves := by
  obtain ⟨w,fresh⟩ := b.exists_outside (by omega)
  intro I J ndI ndJ lenI lenJ stI stJ disjoint
  let f (i : Fin 12) := inList I (i.cast lenI.symm)
  let g (i : Fin 12) := inList J (i.cast lenJ.symm)
  have fmem (i : Fin 12) : f i ∈ I := inList_mem _ _
  have gmem (i : Fin 12) : g i ∈ J := inList_mem _ _
  have finj : Function.Injective f := fun i j h =>
    Fin.ext (congrArg (fun k : Fin I.length => k.val) (inList_injective I ndI h))
  have ginj : Function.Injective g := fun i j h =>
    Fin.ext (congrArg (fun k : Fin J.length => k.val) (inList_injective J ndJ h))
  obtain ⟨i,ei,_⟩ := G.block_stable_attachment blocks b hb w fresh indep f finj
    (fun i j => stI _ (fmem i) _ (fmem j))
  obtain ⟨j,ej,_⟩ := G.block_stable_attachment blocks b hb w fresh indep g ginj
    (fun i j => stJ _ (gmem i) _ (gmem j))
  have labels := blocks.outside_attachment b hb w fresh _ _ ei ej
  exact disjoint _ (fmem i) (labels.symm ▸ gmem j)

/-- With the six-clique exclusion verified, only the order-33 induced
biclique case and the hereditary minimal graph remain as inputs. -/
theorem isRamseyNumber33_of_order33_cut_exclusion
    (exclude_cut : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      b.order = 33 → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        ¬ (G.induced b.vertex).ContainsInducedK44)
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_block_restrictions _ exclude_minimal
  intro G blocks b hb hlo hhi hconn hno hind hd
  let H := G.induced b.vertex
  have avoid : ¬ H.ContainsC9 := fun h => hno (G.containsC9_of_induced b.vertex b.injective h)
  have indep : ¬ H.HasIndependentSet 13 := by
    rintro ⟨stable,hinj,edges⟩
    exact hind ⟨b.vertex ∘ stable,b.injective.comp hinj,edges⟩
  refine ⟨H.no_sixClique_of_dense_order hlo hhi hconn avoid indep hd,?_⟩
  by_cases small : b.order ≤ 31
  · exact H.no_inducedK44_through31 hlo small hconn avoid indep hd
  by_cases order : b.order = 32
  · exact H.no_inducedK44_at32 order hconn avoid indep hd
      (blocks.no_disjoint_stable_twelves b hb order hind)
  · exact exclude_cut G blocks b hb (by omega) hconn hno hind hd

/-- The dense-block restrictions are verified. Only the hereditary
exclusion of the minimal induced graph remains as an input. -/
theorem isRamseyNumber33_of_minimal_exclusion
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_order33_cut_exclusion _ exclude_minimal
  intro G _ b _ order conn noCycle noStable dense
  let H := G.induced b.vertex
  have avoid : ¬ H.ContainsC9 := fun h => noCycle (G.containsC9_of_induced b.vertex b.injective h)
  have indep : ¬ H.HasIndependentSet 13 := by
    rintro ⟨stable, hinj, edges⟩
    exact noStable ⟨b.vertex ∘ stable, b.injective.comp hinj, edges⟩
  exact H.no_inducedK44_at33 order conn avoid indep dense

/-- The hereditary reduction leaves the small orders at the pancyclicity
degree threshold and the large orders at minimum degree eight. -/
theorem isRamseyNumber33_of_structured_minimal_exclusions
    (exclude_small : ∀ (n : Nat) (G : Graph n),
      17 ≤ n → n ≤ 22 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, n+2 ≤ 3 * G.degreeIn (List.finRange n) v) →
      (∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
        (G.induced f).edgeCount ≤ densityBound m) → False)
    (exclude_large : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) →
      (∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
        (G.induced f).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_minimal_exclusion
  intro n G low high restricted dense minimal
  obtain ⟨n17, nonbipartite, connected, cycle, degree⟩ :=
    G.minimal_density_structure low high restricted dense minimal
  by_cases small : n ≤ 22
  · apply exclude_small n G n17 small restricted dense nonbipartite connected cycle _ minimal
    intro v
    have bound := degree v
    split at bound <;> omega
  · apply exclude_large n G (by omega) high restricted dense nonbipartite connected cycle _ minimal
    intro v
    simpa only [ite_eq_right (by omega : n ≠ 17)] using degree v

section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem brandtHamiltonianDegreeCheck18 :
    brandtHamiltonianDegreeCheck 18 7 = true := by decide +kernel

private theorem brandtHamiltonianDegreeCheck19 :
    brandtHamiltonianDegreeCheck 19 7 = true := by decide +kernel

private theorem brandtHamiltonianDegreeCheck20 :
    brandtHamiltonianDegreeCheck 20 8 = true := by decide +kernel

private theorem brandtHamiltonianDegreeCheck21 :
    brandtHamiltonianDegreeCheck 21 8 = true := by decide +kernel

private theorem brandtHamiltonianDegreeCheck22 :
    brandtHamiltonianDegreeCheck 22 8 = true := by decide +kernel

end

/-- The kernel-checked Hamiltonian orders through twenty. -/
theorem brandtHamiltonianDegreeCheck_through20 (n : Nat) (lower : 17 ≤ n) (upper : n ≤ 20) :
    brandtHamiltonianDegreeCheck n ((n + 4) / 3) = true := by
  have orders : n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  rcases orders with rfl | rfl | rfl | rfl
  · exact brandtHamiltonianDegreeCheck17
  · exact brandtHamiltonianDegreeCheck18
  · exact brandtHamiltonianDegreeCheck19
  · exact brandtHamiltonianDegreeCheck20


/-- A kernel-checked Hamiltonian case is excluded by the degree threshold.
The residual cases are outside the checked Hamiltonian and odd-cycle orders. -/
theorem isRamseyNumber33_of_remaining_small_degree_cases
    (exclude_small : ∀ (n : Nat) (G : Graph n),
      17 ≤ n → n ≤ 22 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, n + 2 ≤ 3 * G.degreeIn (List.finRange n) v) →
      (∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
        (G.induced f).edgeCount ≤ densityBound m) →
      ∀ (m : Nat) (cycle : Fin m → Fin n),
        2 * ((n + 4) / 3) ≤ m → m ≤ n →
        (¬ excludedLongestOddCycleOrder n m) →
        (m < n ∨ (21 ≤ n ∧ brandtHamiltonianDegreeCheck n ((n + 4) / 3) = false)) →
        Function.Injective cycle →
        (∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))) →
        (¬ G.HasCycleAtLeast (m + 1)) → False)
    (exclude_large : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) →
      (∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
        (G.induced f).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_structured_minimal_exclusions _ exclude_large
  intro n G lower upper restricted dense nonbipartite connected long degree minimal
  obtain ⟨m, cycle, size, cap, injective, edges, longest⟩ :=
    G.longest_cycle_at_small_degree_threshold lower upper connected.isTwoConnected degree
  by_cases oddCases : excludedLongestOddCycleOrder n m
  · exact G.no_longest_odd_cycle_of_small_degree_threshold cycle oddCases injective
      edges longest restricted.noCycle degree
  by_cases span : m = n
  · subst m
    by_cases checked : brandtHamiltonianDegreeCheck n ((n + 4) / 3) = true
    · exact restricted.noCycle
        (G.containsC9_of_hamiltonian_degree_threshold (by omega) nonbipartite degree checked
          ⟨n, Nat.le_refl _, cycle, injective, edges⟩)
    · have order : 21 ≤ n := by
        by_cases small : n ≤ 20
        · exact (checked (brandtHamiltonianDegreeCheck_through20 n lower small)).elim
        · omega
      exact exclude_small n G lower upper restricted dense nonbipartite connected long degree minimal
        n cycle size cap oddCases (Or.inr ⟨order, Bool.eq_false_iff.mpr checked⟩) injective edges longest
  · exact exclude_small n G lower upper restricted dense nonbipartite connected long degree minimal
      m cycle size cap oddCases (Or.inl (by omega)) injective edges longest

/-- All six Hamiltonian checks at the degree threshold. -/
theorem brandtHamiltonianDegreeCheck_through22 (n : Nat) (lower : 17 ≤ n) (upper : n ≤ 22) :
    brandtHamiltonianDegreeCheck n ((n + 4) / 3) = true := by
  by_cases small : n ≤ 20
  · exact brandtHamiltonianDegreeCheck_through20 n lower small
  have orders : n = 21 ∨ n = 22 := by omega
  rcases orders with rfl | rfl
  · exact brandtHamiltonianDegreeCheck21
  · exact brandtHamiltonianDegreeCheck22

/-- No minimal density violation has between 17 and 22 vertices. -/
theorem Graph.no_small_minimal_density {G : Graph n} (lower : 16 ≤ n) (upper : n ≤ 22)
    (restricted : DensityRestrictions G) (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
      (G.induced f).edgeCount ≤ densityBound m) : False := by
  obtain ⟨n17, notBipartite, connected, _, degree⟩ :=
    G.minimal_density_structure lower (by omega) restricted dense minimal
  have weak (v : Fin n) : n + 2 ≤ 3 * G.degreeIn (List.finRange n) v := by
    have d := degree v
    by_cases same : n = 17
    · simp only [same, ite_true] at d ⊢
      omega
    · simp only [same, ite_false] at d
      omega
  obtain ⟨m, cycle, _, cap, injective, edges, longest⟩ :=
    G.longest_cycle_at_small_degree_threshold n17 upper connected.isTwoConnected weak
  let d := if n = 17 then 7 else 8
  have range : d = 7 ∨ d = 8 := by
    unfold d
    split <;> simp
  have size : 2 * d ≤ m := by
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨k, large, f, inj, rim⟩ := G.circumference_ge_of_min_degree
      (k := 2 * d) connected.isTwoConnected (by omega) (by omega) (fun v => by
        have h : d ≤ G.degreeIn (List.finRange n) v := degree v
        omega)
    exact longest ⟨k, by omega, f, inj, rim⟩
  by_cases span : m = n
  · subst m
    exact restricted.noCycle
      (G.containsC9_of_hamiltonian_degree_threshold (by omega) notBipartite weak
        (brandtHamiltonianDegreeCheck_through22 n n17 upper)
        ⟨n, Nat.le_refl _, cycle, injective, edges⟩)
  · exact G.no_nonspanning_small_cycle cycle n17 upper size (by omega) injective edges
      longest restricted.noCycle notBipartite dense degree minimal

/-- Only the large minimal-density cases of obligation five remain. -/
theorem isRamseyNumber33_of_large_minimal_exclusion
    (exclude_large : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) →
      (∀ (m : Nat) (f : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective f →
        (G.induced f).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_minimal_exclusion
  intro n G lower upper restricted dense minimal
  by_cases small : n ≤ 22
  · exact G.no_small_minimal_density lower small restricted dense minimal
  obtain ⟨_, notBipartite, connected, cycle, degree⟩ :=
    G.minimal_density_structure lower upper restricted dense minimal
  exact exclude_large n G (by omega) upper restricted dense notBipartite connected cycle
    (by simpa only [ite_eq_right (by omega : n ≠ 17)] using degree) minimal

theorem isRamseyNumber33_of_inducedK44_exclusion
    (exclude_cut : ∀ (G : Graph 33) (blocks : G.BlockDecomposition)
      (b : VertexSubset 33), b ∈ blocks.blocks →
      (b.order = 32 ∨ b.order = 33) → (G.induced b.vertex).IsTwoConnected →
      ¬ G.ContainsC9 → ¬ G.HasIndependentSet 13 →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
        ¬ (G.induced b.vertex).ContainsInducedK44)
    (exclude_minimal : ∀ (n : Nat) (G : Graph n),
      16 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      (∀ (m : Nat) (vertices : Fin m → Fin n),
        16 ≤ m → m < n → Function.Injective vertices →
          (G.induced vertices).edgeCount ≤ densityBound m) → False) :
    IsRamseyNumber 33 :=
  isRamseyNumber33_of_order33_cut_exclusion
    (fun G blocks b h order => exclude_cut G blocks b h (Or.inr order)) exclude_minimal

#print axioms isRamseyNumber33_of_order33_cut_exclusion
#print axioms isRamseyNumber33_of_minimal_exclusion
#print axioms isRamseyNumber33_of_structured_minimal_exclusions
#print axioms brandtHamiltonianDegreeCheck_through20
#print axioms brandtHamiltonianDegreeCheck_through22
#print axioms Graph.no_small_minimal_density
#print axioms isRamseyNumber33_of_large_minimal_exclusion
#print axioms isRamseyNumber33_of_remaining_small_degree_cases
#print axioms isRamseyNumber33_of_inducedK44_exclusion
#print axioms isRamseyNumber33_of_small_block_reductions
#print axioms isRamseyNumber33_of_block_restrictions
#print axioms isRamseyNumber33_of_reductions
#print axioms isRamseyNumber33_of_remaining_reductions
#print axioms isRamseyNumber33_of_graph_bounds

end RamseyC9
