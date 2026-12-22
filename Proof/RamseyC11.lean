module
import all RamseyC11.Independence.Part01
import all RamseyC11.AlternatingCore.Part01
import all RamseyC11.TriangleFree.Part01
import all RamseyC11.FourClique.Part13
import all RamseyC11.TriangleExclusionGrouped
import all RamseyC11.FiveClique.Part02
import all RamseyC11.SixClique.Part01
import all RamseyC11.SevenClique.Part01

namespace RamseyC11

open RamseyC9

/-- A remaining stable-seventeen counterexample has at least five
exterior blue degrees of at least three, at most two of at least four,
and at most five low-degree vertices in P. Its multiple attachments
satisfy the four-site or common-triplet dichotomy of the regular 7+10 core.
The common-triplet branch requires eight or nine vertices in P. -/
theorem stable17_remaining_regular (colour : EdgeColouring 41)
    (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3)
    (hind : (colourGraph colour hsym red).HasIndependentSet 17) :
    ∃ C : BlueCliquePair colour red 7 10, ∃ _ : GreenStarCut C, ∃ E : Stable17Exterior C hsym,
      5 ≤ (E.P ++ E.W).countP (fun v => decide
        (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ∧
      (E.P ++ E.W).countP (fun v => decide
        (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2 ∧
      (E.P.filter (fun v => decide
        ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))).length ≤ 5 ∧
      MultipleSupportDichotomy (colourGraph colour hsym C.blue) C.left (E.P ++ E.W) ∧
      (E.P.length ≠ 8 → E.P.length ≠ 9 → blueSupportUnion (colourGraph colour hsym C.blue) C.left
        ((E.P ++ E.W).filter fun v => decide
          (2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 4) := by
  obtain ⟨stable,hinj,hind⟩ := hind
  obtain ⟨C,⟨K⟩⟩ := stable17_regular_core colour hsym havoid red stable hinj hind
  obtain ⟨E⟩ := regular17_exterior K hsym havoid
  have many : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) := by
    apply Classical.byContradiction
    intro hn
    exact E.exclude_at_most_three_high K havoid (by omega)
  have few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2 := by
    apply Classical.byContradiction
    intro hn
    exact E.exclude_three_large_and_four_high K havoid (by omega) many
  have manyFive : 5 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) := by
    apply Classical.byContradiction
    intro n
    exact E.exclude_exactly_four_high K havoid (by omega) few
  have low := E.low_P_bound K havoid many few
  have shape := E.multiple_support_dichotomy havoid manyFive
  refine ⟨C,K,E,manyFive,few,low,shape,fun notEight notNine => ?_⟩
  rcases shape with confined | ⟨r,q,_,hq,rd,qd,agree,spill⟩
  · exact confined
  · have cap := E.P_bound_of_repeated_triplet havoid r q hq rd qd spill low
      (fun x hx ne hxDegree => agree x (List.mem_append_left _ hx) hxDegree ne)
    exfalso
    exact E.exclude_repeated_triplet_at_seven K havoid r q rd
      (fun x hx ne degree => agree x hx degree ne) few (by omega)

/-- Every remaining stable-seventeen counterexample has all multiple blue
attachments confined to at most four sites in the regular seven-clique. -/
theorem stable17_remaining_confined (colour : EdgeColouring 41)
    (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3)
    (hind : (colourGraph colour hsym red).HasIndependentSet 17) :
    ∃ C : BlueCliquePair colour red 7 10, ∃ _ : GreenStarCut C, ∃ E : Stable17Exterior C hsym,
      5 ≤ (E.P ++ E.W).countP (fun v => decide
        (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ∧
      (E.P ++ E.W).countP (fun v => decide
        (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2 ∧
      (E.P.filter (fun v => decide
        ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))).length ≤ 5 ∧
      blueSupportUnion (colourGraph colour hsym C.blue) C.left
        ((E.P ++ E.W).filter fun v => decide
          (2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 4 := by
  obtain ⟨C,K,E,many,few,low,shape,cap⟩ := stable17_remaining_regular colour hsym havoid red hind
  refine ⟨C,K,E,many,few,low,?_⟩
  rcases shape with confined | ⟨r,q,_,hq,rd,qd,agree,spill⟩
  · exact confined
  by_cases size : E.P.length = 8 ∨ E.P.length = 9
  · exact False.elim (E.exclude_repeated_triplet_at_eight_or_nine K havoid r q hq rd qd spill
      (fun x hx ne degree => agree x hx degree ne) few low size)
  · exact cap (fun h => size (Or.inl h)) (fun h => size (Or.inr h))

/-- Every colour class has independence number at most sixteen in a
symmetric three-colouring of K₄₁ without a monochromatic C₁₁. -/
theorem no_independent_seventeen (colour : EdgeColouring 41)
    (hsym : ∀ u v, colour u v = colour v u)
    (no : ¬ MonochromaticC11 colour) (red : Fin 3) :
    ¬ (colourGraph colour hsym red).HasIndependentSet 17 := by
  intro hind
  obtain ⟨C,K,E,many,_,low,cap⟩ := stable17_remaining_confined colour hsym no red hind
  exact E.exclude_confined_attachments K no many low cap

/-- The block proof after discharging independence, the small-block
edge bound, and the bipartite part of the hereditary bound. -/
theorem isRamseyNumber41_of_remaining_block_bounds
    (block_restrictions : ∀ (G : Graph 41) (D : G.BlockDecomposition) (b : VertexSubset 41),
      b ∈ D.blocks → 31 ≤ b.order → b.order ≤ 41 → ¬ ContainsC11 G →
      ¬ G.HasIndependentSet 17 → (G.induced b.vertex).IsTwoConnected →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
      ¬ (G.induced b.vertex).ContainsClique 8 ∧ ¬ ContainsInducedK55 (G.induced b.vertex))
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      ¬ H.Bipartite → H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 :=
  isRamseyNumber41_of_block_bounds no_independent_seventeen
    (fun _ _ lo hi conn avoid => small_block_extremal_bound lo hi conn avoid)
    block_restrictions (fun n H lo hi avoid independent noK8 noK55 => by
      by_cases bip : H.Bipartite
      · exact edgeCount_le_densityBound_of_bipartite (by omega) independent noK55 bip
      · exact hereditary_bound n H lo hi avoid independent noK8 noK55 bip)

/-- The eight-clique part of the block restriction reduces to excluding
two disjoint three-edge ears on a common pair of clique vertices. -/
theorem isRamseyNumber41_of_remaining_ear_and_biclique_bounds
    (block_restrictions : ∀ (G : Graph 41) (D : G.BlockDecomposition) (b : VertexSubset 41),
      b ∈ D.blocks → 31 ≤ b.order → b.order ≤ 41 → ¬ ContainsC11 G →
      ¬ G.HasIndependentSet 17 → (G.induced b.vertex).IsTwoConnected →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
      (¬ ∃ C : EightCliqueEarCore (G.induced b.vertex), C.HasSecondEar) ∧
        ¬ ContainsInducedK55 (G.induced b.vertex))
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      ¬ H.Bipartite → H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_block_bounds _ hereditary_bound
  intro G D b mem lo hi avoid independent conn dense
  obtain ⟨noEars,noK55⟩ := block_restrictions G D b mem lo hi avoid independent conn dense
  have avoidB : ¬ ContainsC11 (G.induced b.vertex) := fun h =>
    avoid (containsC11_of_induced _ b.injective h)
  exact ⟨fun h => noEars (two_same_pair_ears_of_dense_eightClique lo hi conn avoidB dense h), noK55⟩

/-- After the eight-clique exclusion, the block restriction only
requires excluding the induced five-by-five biclique. -/
theorem isRamseyNumber41_of_remaining_biclique_bounds
    (block_restriction : ∀ (G : Graph 41) (D : G.BlockDecomposition) (b : VertexSubset 41),
      b ∈ D.blocks → 31 ≤ b.order → b.order ≤ 41 → ¬ ContainsC11 G →
      ¬ G.HasIndependentSet 17 → (G.induced b.vertex).IsTwoConnected →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
      ¬ ContainsInducedK55 (G.induced b.vertex))
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      ¬ H.Bipartite → H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_block_bounds _ hereditary_bound
  intro G D b mem lo hi avoid independent conn dense
  have avoidB : ¬ ContainsC11 (G.induced b.vertex) := fun h =>
    avoid (containsC11_of_induced _ b.injective h)
  exact ⟨no_eightClique_of_dense_block lo hi conn avoidB dense,
    block_restriction G D b mem lo hi avoid independent conn dense⟩

/-- The attachment counts remove orders 31 through 39 from the
induced biclique restriction. -/
theorem isRamseyNumber41_of_remaining_large_biclique_bounds
    (block_restriction : ∀ (G : Graph 41) (D : G.BlockDecomposition) (b : VertexSubset 41),
      b ∈ D.blocks → 40 ≤ b.order → b.order ≤ 41 → ¬ ContainsC11 G →
      ¬ G.HasIndependentSet 17 → (G.induced b.vertex).IsTwoConnected →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
      ¬ ContainsInducedK55 (G.induced b.vertex))
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      ¬ H.Bipartite → H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_biclique_bounds _ hereditary_bound
  intro G D b mem lo hi avoid independent conn dense
  by_cases small : b.order ≤ 39
  · exact no_inducedK55_of_candidate_block_through39 D b mem lo small avoid independent conn dense
  · exact block_restriction G D b mem (by omega) hi avoid independent conn dense

/-- The nonbipartite hereditary density bound is the remaining step
for the Ramsey upper bound. -/
theorem isRamseyNumber41_of_remaining_hereditary_density
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      ¬ H.Bipartite → H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_biclique_bounds _ hereditary_bound
  intro G D b mem lo hi avoid independent conn dense
  exact no_inducedK55_of_candidate_block_through41 D b mem lo hi avoid independent conn dense

/-- The base cases through order 22 reduce the hereditary bound to
the remaining least-order density violations. -/
theorem isRamseyNumber41_of_minimal_density_exclusion
    (exclude : ∀ (n : Nat) (G : Graph n), 23 ≤ n → MinimalDensityCounterexample G → False) :
    IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_hereditary_density
  intro n H lo hi avoid independent noK8 noK55 _
  exact edgeCount_le_densityBound_of_minimal_exclusion exclude (by omega) hi
    ⟨avoid, independent, noK8, noK55⟩

/-- The remaining orders for a least-order density violation. -/
theorem isRamseyNumber41_of_remaining_minimal_orders
    (exclude : ∀ (n : Nat) (G : Graph n), (n=29 ∨ n=30 ∨ (32≤n ∧ n≤41)) →
      MinimalDensityCounterexample G → False) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_minimal_density_exclusion
  intro n G _ h
  exact exclude n G h.remaining_order h

/-- The remaining minimal counterexamples all contain a triangle. -/
theorem isRamseyNumber41_of_remaining_triangle_cases
    (exclude : ∀ (n : Nat) (G : Graph n), (n=29 ∨ n=30 ∨ (32≤n ∧ n≤41)) →
      MinimalDensityCounterexample G → G.ContainsClique 3 → False) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_minimal_orders
  intro n G order h
  exact exclude n G order h h.contains_triangle

/-- The remaining minimal counterexamples have clique number between three and five. -/
theorem isRamseyNumber41_of_remaining_clique_three_to_five_cases
    (exclude : ∀ (n : Nat) (G : Graph n), (n=29 ∨ n=30 ∨ (32≤n ∧ n≤41)) →
      MinimalDensityCounterexample G → G.ContainsClique 3 → (¬ G.ContainsClique 6) →
      False) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_triangle_cases
  intro n G order h triangle
  exact exclude n G order h triangle h.no_six_clique

/-- The remaining minimal counterexamples have clique number three or four. -/
theorem isRamseyNumber41_of_remaining_clique_three_or_four_cases
    (exclude : ∀ (n : Nat) (G : Graph n), (n=29 ∨ n=30 ∨ (32≤n ∧ n≤41)) →
      MinimalDensityCounterexample G → G.ContainsClique 3 → (¬ G.ContainsClique 5) →
      False) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_triangle_cases
  intro n G order h triangle
  exact exclude n G order h triangle h.no_five_clique

#print axioms isRamseyNumber41_of_remaining_clique_three_or_four_cases

/-- Only the order-41 instance of the induced biclique restriction is
still needed for the hereditary route to the Ramsey upper bound. -/
theorem isRamseyNumber41_of_remaining_order41_biclique_and_density
    (block_restriction : ∀ (G : Graph 41) (D : G.BlockDecomposition) (b : VertexSubset 41),
      b ∈ D.blocks → b.order = 41 → ¬ ContainsC11 G →
      ¬ G.HasIndependentSet 17 → (G.induced b.vertex).IsTwoConnected →
      requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount →
      ¬ ContainsInducedK55 (G.induced b.vertex))
    (hereditary_bound : ∀ (n : Nat) (H : Graph n), 31 ≤ n → n ≤ 41 → ¬ ContainsC11 H →
      ¬ H.HasIndependentSet 17 → ¬ H.ContainsClique 8 → ¬ ContainsInducedK55 H →
      ¬ H.Bipartite → H.edgeCount ≤ densityBound n) : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_large_biclique_bounds _ hereditary_bound
  intro G D b mem lo hi avoid independent conn dense
  by_cases small : b.order ≤ 40
  · exact no_inducedK55_of_candidate_block_through40 D b mem (by omega) small
      avoid independent conn dense
  · exact block_restriction G D b mem (by omega) avoid independent conn dense

/-- It remains to exclude a triangle in a four-clique-free minimal density violation. -/
theorem isRamseyNumber41_of_remaining_K4_free_triangle_cases
    (exclude : ∀ (n : Nat) (G : Graph n), (n = 29 ∨ n = 30 ∨ (32 ≤ n ∧ n ≤ 41)) →
      MinimalDensityCounterexample G → G.ContainsClique 3 → (¬ G.ContainsClique 4) → False) :
    IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_triangle_cases
  intro n G order h triangle
  exact exclude n G order h triangle h.no_four_clique

#print axioms isRamseyNumber41_of_remaining_K4_free_triangle_cases

/-- The three-colour Ramsey number of the eleven-cycle is forty-one. -/
theorem ramseyNumber41 : IsRamseyNumber 41 := by
  apply isRamseyNumber41_of_remaining_K4_free_triangle_cases
  intro n G _ h triangle noFour
  exact h.no_triangle_of_no_four noFour triangle

#print axioms ramseyNumber41

end RamseyC11
