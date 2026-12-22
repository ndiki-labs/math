module
import all Erdos556External.C6SquareBlocks

/-! Christian Hissibini. Maximality of the actual intersecting family
recruits another cyclic biclique when it meets each current piece.
This supplies the isolated branch and the missing length-two argument
when a four-vertex complete block has no four-edge internal path. -/
namespace Erdos556External.C6BlockMaximality

open C6ShortCyclePaths C6MaximalBicliques C6SquareBlocks SimpleGraph
set_option autoImplicit false
universe u

/-- A maximal family contains every cyclic biclique meeting all its members. -/
theorem mem_of_touches {V : Type u} {G : SimpleGraph V} (B : Block G) (j : Biclique G)
    (touches : ∀ i ∈ B.val, (j.val.edgeSet ∩ i.val.edgeSet).Nonempty) :
    j ∈ B.val := by
  let enlarged := insert j B.val
  have included : B.val ⊆ enlarged := fun _ h => Set.mem_insert_of_mem _ h
  have eligible : Intersecting enlarged := by
    refine ⟨⟨j, by simp [enlarged]⟩, ?_⟩
    intro x hx y hy different
    change x ∈ insert j B.val at hx
    change y ∈ insert j B.val at hy
    rcases Set.mem_insert_iff.1 hx with xEq | xIn
    · subst x
      rcases Set.mem_insert_iff.1 hy with yEq | yIn
      · subst y
        exact (different rfl).elim
      · exact touches y yIn
    · rcases Set.mem_insert_iff.1 hy with yEq | yIn
      · subst y
        obtain ⟨edge, inJ, inX⟩ := touches x xIn
        exact ⟨edge, inX, inJ⟩
      · exact B.property.1.2 xIn yIn different
  exact B.property.2 eligible included (by simp [enlarged])

/-- A block consisting of one cyclic biclique is isolated in the ambient graph. -/
theorem singleton_isolated {V : Type u} {G : SimpleGraph V} (B : Block G) (i : Biclique G)
    (only : B.val = {i}) : Isolated G i.val := by
  refine ⟨i.property, ?_⟩
  intro K max u v iEdge kEdge
  let j : Biclique G := ⟨K, max⟩
  have member := mem_of_touches B j (fun z hz => by
    have same : z = i := by simpa only [only, Set.mem_singleton_iff] using hz
    subst z
    exact ⟨s(u, v), (mem_edgeSet K).2 kEdge, (mem_edgeSet i.val).2 iEdge⟩)
  have same : j = i := by simpa only [only, Set.mem_singleton_iff] using member
  exact congrArg Subtype.val same

/-- The local choice for any singleton block in the actual decomposition. -/
theorem singleton_cut {V : Type u} [Finite V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (B : Block G) (i : Biclique G) (only : B.val = {i}) :
    ∃ J : SimpleGraph V, J ≤ graph B ∧
      Nat.card (graph B).edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ graph B ≤ J → AvoidsShortCyclesOn X (graph B) := by
  have same : graph B = i.val := by
    apply le_antisymm
    · apply iSup_le
      intro j
      have equal : j.val = i := by simpa only [only, Set.mem_singleton_iff] using j.property
      rw [equal] <;> exact le_rfl
    · exact le_iSup (fun j : ↥B.val => j.val.val) ⟨i, by simp [only]⟩
  rw [same]
  obtain ⟨J, sub, count, localCut⟩ := retain_half_of_isolated no6 (singleton_isolated B i only)
  exact ⟨J, sub, le_of_eq count.symm, localCut⟩

/-- A two-edge outside path and a two-edge block path form a square.
If each constituent biclique contains at least one edge of that
block path, maximality absorbs the square. -/
theorem absorb_two_edge_path {V : Type u} [Finite V] {G : SimpleGraph V} (B : Block G)
    {a b c z : V} (az : G.Adj a z) (zb : G.Adj z b) (bc : G.Adj b c) (ca : G.Adj c a)
    (ab : a ≠ b) (zc : z ≠ c)
    (atLeastOne : ∀ i ∈ B.val, i.val.Adj c a ∨ i.val.Adj c b) :
    (graph B).Adj a z := by
  obtain ⟨K, max, first, _, third, last⟩ := square_extension az zb bc ca ab zc
  let j : Biclique G := ⟨K, max⟩
  have member := mem_of_touches B j (fun i hi => by
    rcases atLeastOne i hi with edge | edge
    · exact ⟨s(c, a), (mem_edgeSet K).2 last, (mem_edgeSet i.val).2 edge⟩
    · exact ⟨s(c, b), (mem_edgeSet K).2 third.symm, (mem_edgeSet i.val).2 edge⟩)
  exact iSup_adj.2 ⟨⟨j, member⟩, first⟩

private theorem length_at_most_four {V : Type u} (f : Fin 4 ↪ V) (xs : List V)
    (distinct : xs.Nodup) (within : ∀ x ∈ xs, x ∈ Set.range f) : xs.length ≤ 4 := by
  classical
  have included : xs.toFinset ⊆ (Finset.univ : Finset (Fin 4)).map f := by
    intro x hx
    obtain ⟨i, equal⟩ := within x (List.mem_toFinset.1 hx)
    exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, equal⟩
  have count := Finset.card_le_card included
  simpa only [List.toFinset_card_of_nodup distinct, Finset.card_map, Finset.card_univ,
    Fintype.card_fin] using count

private theorem incident_in_four_core {V : Type u} {G : SimpleGraph V} (B : Block G)
    (f : Fin 4 ↪ V) (support : (graph B).support ⊆ Set.range f)
    {a b c : V} (aIn : a ∈ Set.range f) (bIn : b ∈ Set.range f) (cIn : c ∈ Set.range f)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (i : Biclique G) (member : i ∈ B.val) :
    i.val.Adj c a ∨ i.val.Adj c b := by
  classical
  let K := i.val
  have project {u w : V} (uw : K.Adj u w) : (graph B).Adj u w :=
    iSup_adj.2 ⟨⟨i, member⟩, uw⟩
  have here {u : V} (hu : u ∈ K.support) : u ∈ Set.range f := by
    obtain ⟨w, uw⟩ := (mem_support K).1 hu
    exact support ((mem_support (graph B)).2 ⟨w, project uw⟩)
  obtain ⟨_, L, R, disjoint, left, right, shape⟩ := i.property.1
  obtain ⟨l₀, hl₀, l₁, hl₁, ll⟩ := left
  obtain ⟨r₀, hr₀, r₁, hr₁, rr⟩ := right
  have across {u w : V} (hu : u ∈ L) (hw : w ∈ R) : K.Adj u w :=
    (shape u w).2 (.inl ⟨hu, hw⟩)
  have separate {u w : V} (hu : u ∈ L) (hw : w ∈ R) : u ≠ w :=
    fun h => Set.disjoint_left.1 disjoint hu (h.symm ▸ hw)
  have leftSupport {u : V} (hu : u ∈ L) : u ∈ K.support :=
    (mem_support K).2 ⟨r₀, across hu hr₀⟩
  have rightSupport {w : V} (hw : w ∈ R) : w ∈ K.support :=
    (mem_support K).2 ⟨l₀, (across hl₀ hw).symm⟩
  have cSupport : c ∈ K.support := by
    by_contra absent
    have notL {u : V} (hu : u ∈ L) : c ≠ u := fun h => absent (h.symm ▸ leftSupport hu)
    have notR {w : V} (hw : w ∈ R) : c ≠ w := fun h => absent (h.symm ▸ rightSupport hw)
    have tooMany := length_at_most_four f [c,l₀,l₁,r₀,r₁]
      (by simp [List.nodup_cons, notL hl₀, notL hl₁, notR hr₀, notR hr₁, ll, rr,
        separate hl₀ hr₀, separate hl₀ hr₁, separate hl₁ hr₀, separate hl₁ hr₁])
      (by
        intro u hu
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact cIn
        · exact here (leftSupport hl₀)
        · exact here (leftSupport hl₁)
        · exact here (rightSupport hr₀)
        · exact here (rightSupport hr₁))
    simp at tooMany
  have two : ∃ d e : V, d ≠ e ∧ K.Adj c d ∧ K.Adj c e := by
    obtain ⟨w, cw⟩ := (mem_support K).1 cSupport
    rcases (shape c w).1 cw with ⟨cL, _⟩ | ⟨_, cR⟩
    · exact ⟨r₀, r₁, rr, across cL hr₀, across cL hr₁⟩
    · exact ⟨l₀, l₁, ll, (across hl₀ cR).symm, (across hl₁ cR).symm⟩
  obtain ⟨d, e, de, cd, ce⟩ := two
  by_contra neither
  have da : d ≠ a := fun h => neither (.inl (h ▸ cd))
  have db : d ≠ b := fun h => neither (.inr (h ▸ cd))
  have ea : e ≠ a := fun h => neither (.inl (h ▸ ce))
  have eb : e ≠ b := fun h => neither (.inr (h ▸ ce))
  have tooMany := length_at_most_four f [a,b,c,d,e]
    (by simp [List.nodup_cons, ab, ac, da.symm, ea.symm, bc, db.symm, eb.symm, cd.ne, ce.ne, de])
    (by
      intro u hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact aIn
      · exact bIn
      · exact cIn
      · exact here cd.symm.mem_support_left
      · exact here ce.symm.mem_support_left)
  simp at tooMany

/-- In a block supported on a four-vertex core, a two-edge exterior path
between core vertices is absorbed by maximality whenever the core has
the indicated common neighbour. -/
theorem absorb_four_core_path {V : Type u} [Finite V] {G : SimpleGraph V} (B : Block G)
    (f : Fin 4 ↪ V) (support : (graph B).support ⊆ Set.range f)
    {a b c z : V} (aIn : a ∈ Set.range f) (bIn : b ∈ Set.range f) (cIn : c ∈ Set.range f)
    (az : G.Adj a z) (zb : G.Adj z b) (bc : G.Adj b c) (ca : G.Adj c a)
    (ab : a ≠ b) (zc : z ≠ c) : (graph B).Adj a z :=
  absorb_two_edge_path B az zb bc ca ab zc
    (incident_in_four_core B f support aIn bIn cIn ab ca.ne' bc.ne)

#check singleton_cut
#check absorb_four_core_path
#print axioms singleton_cut
#print axioms absorb_four_core_path

end Erdos556External.C6BlockMaximality
