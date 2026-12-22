module
import all Erdos556External.C6InducedSparseCap
import all Erdos556External.C6WedgeBudget

/-! Christian Hissibini. Count the edges of the actual nine-vertex graph around
a vertex of degree at least three. The two counts on its exterior come from the
attachment geometry and the injection of ordered two-edge paths. -/
namespace Erdos556External.C6NineVertexCap

open C6ShortCyclePaths C6AttachmentCap SimpleGraph
open scoped BigOperators
set_option autoImplicit false
universe u

private abbrev Crossing {V : Type u} (G : SimpleGraph V) (s : Set V) :=
  {d : G.Dart // d.fst ∈ s ∧ d.snd ∉ s}

private def restrictDart {V : Type u} {G : SimpleGraph V} {s : Set V}
    (d : G.Dart) (left : d.fst ∈ s) (right : d.snd ∈ s) : (G.induce s).Dart :=
  ⟨(⟨d.fst, left⟩, ⟨d.snd, right⟩), d.adj⟩

private def liftDart {V : Type u} {G : SimpleGraph V} {s : Set V}
    (d : (G.induce s).Dart) : G.Dart :=
  ⟨(d.fst.val, d.snd.val), d.adj⟩

private noncomputable def splitDart {V : Type u} (G : SimpleGraph V) (s : Set V) :
    G.Dart ≃ (((G.induce s).Dart ⊕ (G.induce sᶜ).Dart) ⊕
      (Crossing G s ⊕ Crossing G s)) := by
  classical
  let split (d : G.Dart) : (((G.induce s).Dart ⊕ (G.induce sᶜ).Dart) ⊕
      (Crossing G s ⊕ Crossing G s)) :=
    if ha : d.fst ∈ s then
      if hb : d.snd ∈ s then .inl (.inl (restrictDart d ha hb))
      else .inr (.inl ⟨d, ha, hb⟩)
    else
      if hb : d.snd ∈ s then .inr (.inr ⟨d.symm, hb, ha⟩)
      else .inl (.inr (restrictDart (s := sᶜ) d ha hb))
  let join : (((G.induce s).Dart ⊕ (G.induce sᶜ).Dart) ⊕
      (Crossing G s ⊕ Crossing G s)) → G.Dart
    | .inl (.inl d) => liftDart d
    | .inl (.inr d) => liftDart d
    | .inr (.inl d) => d.val
    | .inr (.inr d) => d.val.symm
  refine ⟨split, join, ?_, ?_⟩
  · intro d
    by_cases ha : d.fst ∈ s <;> by_cases hb : d.snd ∈ s <;>
      simp [split, join, ha, hb, restrictDart, liftDart] <;> rfl
  · rintro ((d | d) | (d | d))
    · have ha : (liftDart d).fst ∈ s := d.fst.property
      have hb : (liftDart d).snd ∈ s := d.snd.property
      simp only [join, split, dif_pos ha, dif_pos hb] <;> rfl
    · have ha : (liftDart d).fst ∉ s := d.fst.property
      have hb : (liftDart d).snd ∉ s := d.snd.property
      simp only [join, split, dif_neg ha, dif_neg hb] <;> rfl
    · simp only [join, split, dif_pos d.property.1, dif_neg d.property.2]
    · have ha : d.val.symm.fst ∉ s := d.property.2
      have hb : d.val.symm.snd ∈ s := d.property.1
      simp only [join, split, dif_neg ha, dif_pos hb] <;>
        exact congrArg (fun c : Crossing G s => Sum.inr (Sum.inr c))
        (Subtype.ext d.val.symm_symm)

private theorem split_edge_count {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Set V) [DecidablePred (· ∈ s)] :
    G.edgeFinset.card = (G.induce s).edgeFinset.card +
      (G.induce sᶜ).edgeFinset.card + Nat.card (Crossing G s) := by
  classical
  have count := Nat.card_congr (splitDart G s)
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum] at count
  rw [Nat.card_eq_fintype_card (α := G.Dart),
    Nat.card_eq_fintype_card (α := (G.induce s).Dart),
    Nat.card_eq_fintype_card (α := (G.induce sᶜ).Dart),
    G.dart_card_eq_twice_card_edges, (G.induce s).dart_card_eq_twice_card_edges,
    (G.induce sᶜ).dart_card_eq_twice_card_edges] at count
  omega

private theorem finish_count (b t u h : Nat) (limit : b ≤ 5) (partition : b = t + u)
    (wedges : 6 * h ≤ b * (b + 1)) (attachments : 2 * h ≤ t + 2 * u + u * (u - 1)) :
    8 - b + t + h ≤ 10 := by
  have sides : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  have rest : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases sides with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases rest with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The nine-vertex premise consumed by the induction by deletion. -/
theorem cap : C6InducedSparseCap.NineVertexCap.{u} := by
  intro V _ G _ size no3 no4 no6
  classical
  by_cases small : ∀ v, G.degree v ≤ 2
  · have twice : (∑ v : V, G.degree v) ≤ ∑ _v : V, (2 : Nat) :=
      Finset.sum_le_sum (fun v _ => small v)
    rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      Nat.nsmul_eq_mul, size] at twice
    omega
  obtain ⟨v, degree_not_small⟩ := Classical.not_forall.mp small
  let d := G.degree v
  have degree_lower : 3 ≤ d := by dsimp only [d]; omega
  have degree_upper : d ≤ 8 := by
    have degree_lt := G.degree_lt_card_verts v
    rw [size] at degree_lt
    dsimp only [d]
    omega
  let s : Set V := ({v} : Set V)ᶜ
  let H := G.induce s
  let A : Set ↥s := {x | G.Adj v x.val}
  let X := H.induce Aᶜ
  let b := Fintype.card ↥(Aᶜ)
  let inNeighbour : ↥A ≃ G.neighborSet v :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.ne'⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let exterior : ↥(Aᶜ) ≃ Exterior G v :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let T : Set ↥(Aᶜ) := {x | Attached G v (exterior x)}
  let t := Fintype.card ↥T
  let u := Fintype.card ↥(Tᶜ)
  have sizeS : Fintype.card ↥s = 8 := by
    change Fintype.card ↥(({v} : Set V)ᶜ) = 8
    rw [Fintype.card_compl_set, Set.card_singleton, size] <;> decide
  have sizeA : Fintype.card ↥A = d := by
    rw [Fintype.card_congr inNeighbour, G.card_neighborSet_eq_degree]
  have sizeB : b = 8 - d := by
    dsimp only [b]
    rw [Fintype.card_compl_set, sizeS, sizeA]
  have sizeT : b = t + u := by
    have le : t ≤ b := Fintype.card_le_of_injective
      (Subtype.val : ↥T → ↥(Aᶜ)) Subtype.val_injective
    have complement : u = b - t := Fintype.card_compl_set T
    omega
  obtain ⟨independent, uniqueAttach, uniqueNeighbour⟩ := attachment_geometry G no3 no4 no6 v
  have deleted : H.edgeFinset.card + d = G.edgeFinset.card := by
    change (G.induce ({v} : Set V)ᶜ).edgeFinset.card + _ = _
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
    exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
  have empty : (H.induce A).edgeFinset.card = 0 := by
    have eq : H.induce A = ⊥ := by
      ext x y
      exact iff_false_intro (independent (inNeighbour x) (inNeighbour y))
    have noEdges : (H.induce A).edgeSet=∅ := by rw [eq];simp
    have finEmpty : (H.induce A).edgeFinset=∅ := by
      ext e
      simp [noEdges]
    rw [finEmpty]
    simp
  let reached (c : Crossing H A) : ↥T :=
    ⟨⟨c.val.snd, c.property.2⟩, inNeighbour ⟨c.val.fst, c.property.1⟩, c.val.adj⟩
  let anchor (x : ↥T) : G.neighborSet v := Classical.choose x.property
  let reaches (x : ↥T) : Crossing H A :=
    let a := inNeighbour.symm (anchor x)
    ⟨⟨(a.val, x.val.val), Classical.choose_spec x.property⟩, a.property, x.val.property⟩
  let cut : Crossing H A ≃ ↥T :=
    { toFun := reached
      invFun := reaches
      left_inv := by
        intro c
        have same : anchor (reached c) = inNeighbour ⟨c.val.fst, c.property.1⟩ :=
          uniqueAttach (exterior (reached c).val) _ _
            (Classical.choose_spec (reached c).property) c.val.adj
        apply Subtype.ext
        apply Dart.ext
        apply Prod.ext
        · simpa only [Equiv.symm_apply_apply] using
            congrArg (fun a => (inNeighbour.symm a).val) same
        · rfl
      right_inv := fun _ => rfl }
  have cutSize : Nat.card (Crossing H A) = t :=
    (Nat.card_congr cut).trans Nat.card_eq_fintype_card
  have total : G.edgeFinset.card = d + t + X.edgeFinset.card := by
    have h := split_edge_count H A
    rw [empty, cutSize] at h
    change H.edgeFinset.card = 0 + X.edgeFinset.card + t at h
    omega
  have atMostOne (z x y : ↥(Aᶜ)) (hx : x ∈ T) (hy : y ∈ T)
      (zx : X.Adj z x) (zy : X.Adj z y) : x = y :=
    exterior.injective (uniqueNeighbour (exterior z) (exterior x) (exterior y) hx hy zx zy)
  have withinAttachments : 2 * (X.induce T).edgeFinset.card ≤ t := by
    have degree (z : ↥T) : (X.induce T).degree z ≤ 1 := by
      rw [← (X.induce T).card_neighborSet_eq_degree]
      refine Fintype.card_le_one_iff.2 (fun x y => Subtype.ext (Subtype.ext ?_))
      exact atMostOne z.val x.val.val y.val.val x.val.property y.val.property x.property y.property
    have sum : (∑ z : ↥T, (X.induce T).degree z) ≤ ∑ _z : ↥T, (1 : Nat) :=
      Finset.sum_le_sum (fun z _ => degree z)
    rwa [(X.induce T).sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      Nat.nsmul_eq_mul, Nat.mul_one] at sum
  let target (c : Crossing X T) : ↥(Tᶜ) := ⟨c.val.snd, c.property.2⟩
  have uniqueTarget : Function.Injective target := by
    intro c c' equal
    have same : c.val.snd = c'.val.snd := congrArg Subtype.val equal
    have sameFirst := atMostOne c.val.snd c.val.fst c'.val.fst c.property.1 c'.property.1
      c.val.adj.symm (by simpa only [same] using c'.val.adj.symm)
    exact Subtype.ext (Dart.ext _ _ (Prod.ext sameFirst same))
  have between : Nat.card (Crossing X T) ≤ u := by
    simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective target uniqueTarget
  have withinRest : 2 * (X.induce Tᶜ).edgeFinset.card ≤ u * (u - 1) := by
    have degree (z : ↥(Tᶜ)) : (X.induce Tᶜ).degree z ≤ u - 1 := by
      have lt : (X.induce Tᶜ).degree z < u := (X.induce Tᶜ).degree_lt_card_verts z
      omega
    have sum : (∑ z : ↥(Tᶜ), (X.induce Tᶜ).degree z) ≤ ∑ _z : ↥(Tᶜ), (u - 1) :=
      Finset.sum_le_sum (fun z _ => degree z)
    rwa [(X.induce Tᶜ).sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      Nat.nsmul_eq_mul] at sum
  have attachmentBound : 2 * X.edgeFinset.card ≤ t + 2 * u + u * (u - 1) := by
    have h := split_edge_count X T
    omega
  have liftCycle {k : Nat} (cycle : HasCycle X k) : HasCycle G k := by
    obtain ⟨vertices, inj, edges⟩ := cycle
    refine ⟨fun i => (vertices i).val.val, ?_, fun i => edges i⟩
    intro i j equal
    exact inj (Subtype.ext (Subtype.ext equal))
  have wedgeBound : 6 * X.edgeFinset.card ≤ b * (b + 1) :=
    C6WedgeBudget.edge_cap X (fun cycle => no3 (liftCycle cycle)) (fun cycle => no4 (liftCycle cycle))
  have h := finish_count b t u X.edgeFinset.card (by omega) sizeT wedgeBound attachmentBound
  omega

/-- A graph on 9–21 vertices with no triangle, quadrilateral or hexagon. -/
theorem cap_9_21 {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lower : 9 ≤ Fintype.card V) (upper : Fintype.card V ≤ 21)
    (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4) (no6 : ¬ HasCycle G 6) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 8 :=
  C6InducedSparseCap.cap_from_nine cap G lower upper no3 no4 no6

#check cap_9_21
#print axioms cap_9_21

end Erdos556External.C6NineVertexCap
