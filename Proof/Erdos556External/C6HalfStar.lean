module
import all Erdos556External.C6HalfCut
import all Erdos556External.C6StrongInduction

/-! Christian Hissibini. The local choice for the three- and four-vertex
cores with attached leaves. Keep all edges at the common hub. -/
namespace Erdos556External.C6HalfStar

open C6ShortCyclePaths SimpleGraph
set_option autoImplicit false
universe u

private theorem touches {V : Type u} [DecidableEq V] {x y a : V} (different : x ≠ y) :
    (decide (x = a) ≠ decide (y = a)) ↔ a = x ∨ a = y := by
  constructor
  · intro labels
    by_cases hx : x = a
    · exact .inl hx.symm
    by_cases hy : y = a
    · exact .inr hy.symm
    exact (labels (by simp [hx,hy])).elim
  · rintro (rfl | rfl)
    · simp [different, different.symm]
    · simp [different, different.symm]

/-- The star at a vertex with at least half the edges contains neither
a triangle nor a quadrilateral, on the original vertex type. -/
theorem retain {V : Type u} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (a : V) (half : B.edgeFinset.card ≤ 2 * B.degree a) :
    ∃ J : SimpleGraph V, J ≤ B ∧ ¬ HasCycle J 3 ∧ ¬ HasCycle J 4 ∧
      Nat.card B.edgeSet ≤ 2 * Nat.card J.edgeSet := by
  classical
  let label (x : V) : Bool := decide (x = a)
  let J := C6HalfCut.cut B label
  have actual : J.edgeFinset = B.incidenceFinset a := by
    ext e
    refine Sym2.ind (fun x y => ?_) e
    simp only [mem_edgeFinset, mem_incidenceFinset, incidenceSet, Set.mem_setOf_eq,
      mem_edgeSet, Sym2.mem_iff]
    change (B.Adj x y ∧ label x ≠ label y) ↔ (B.Adj x y ∧ (a = x ∨ a = y))
    exact ⟨fun h => ⟨h.1, (touches h.1.ne).1 h.2⟩,
      fun h => ⟨h.1, (touches h.1.ne).2 h.2⟩⟩
  have retained : J.edgeFinset.card = B.degree a := by
    rw [actual, B.card_incidenceFinset_eq_degree]
  have no3 : ¬ HasCycle J 3 := by
    rintro ⟨vertices, _, adjacent⟩
    exact C6HalfCut.no_triangle (adjacent 0) (adjacent 1) (adjacent 2)
  have no4 : ¬ HasCycle J 4 := by
    rintro ⟨vertices, injective, adjacent⟩
    have e01 : J.Adj (vertices 0) (vertices 1) := adjacent 0
    have e23 : J.Adj (vertices 2) (vertices 3) := adjacent 2
    rcases (touches e01.1.ne).1 e01.2 with e0 | e1 <;>
      rcases (touches e23.1.ne).1 e23.2 with e2 | e3
    · exact (by decide : (0 : Fin 4) ≠ 2) (injective (e0.symm.trans e2))
    · exact (by decide : (0 : Fin 4) ≠ 3) (injective (e0.symm.trans e3))
    · exact (by decide : (1 : Fin 4) ≠ 2) (injective (e1.symm.trans e2))
    · exact (by decide : (1 : Fin 4) ≠ 3) (injective (e1.symm.trans e3))
  refine ⟨J, C6HalfCut.cut_le B label, no3, no4, ?_⟩
  simpa only [Nat.card_eq_fintype_card, card_edgeSet, retained] using half

/-- A clique core of size three or four and two possible incidences
per leaf give the hub the degree budget required by the local star. -/
theorem fan_degree_budget {V : Type u} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    [DecidableRel B.Adj] (a : V) (core leaves : Finset V)
    (other : {x : V // x ∈ leaves} → V) (centre : a ∈ core) (separate : Disjoint core leaves)
    (coreSize : core.card = 3 ∨ core.card = 4)
    (atCore : ∀ x ∈ core, x ≠ a → B.Adj a x) (atLeaves : ∀ x ∈ leaves, B.Adj a x)
    (edges : ∀ e ∈ B.edgeFinset,
      (∃ x y : {x : V // x ∈ core}, e = s(x.val,y.val)) ∨
      (∃ x : {x : V // x ∈ leaves}, e = s(a,x.val)) ∨
      (∃ x : {x : V // x ∈ leaves}, e = s(other x,x.val))) :
    B.edgeFinset.card ≤ 2 * B.degree a := by
  classical
  let embedding := Function.Embedding.subtype (· ∈ core)
  let clique := (⊤ : SimpleGraph {x : V // x ∈ core}).map embedding
  let primary := leaves.attach.image (fun x => s(a,x.val))
  let secondary := leaves.attach.image (fun x => s(other x,x.val))
  have countCore : clique.edgeFinset.card = core.card.choose 2 := by
    dsimp only [clique]
    rw [card_edgeFinset_map, card_edgeFinset_top_eq_card_choose_two]
    simp
  have primaryCount : primary.card ≤ leaves.card := by
    simpa only [Finset.card_attach] using
      (show primary.card ≤ leaves.attach.card from Finset.card_image_le)
  have secondaryCount : secondary.card ≤ leaves.card := by
    simpa only [Finset.card_attach] using
      (show secondary.card ≤ leaves.attach.card from Finset.card_image_le)
  have cover : B.edgeFinset ⊆ (clique.edgeFinset ∪ primary) ∪ secondary := by
    intro e he
    rcases edges e he with ⟨x,y,rfl⟩ | ⟨x,rfl⟩ | ⟨x,rfl⟩
    · have different : x.val ≠ y.val := by
        intro equal
        exact not_isDiag_of_mem_edgeFinset he (Sym2.mk_isDiag_iff.2 equal)
      have edge : clique.Adj x.val y.val := (map_adj embedding _ _ _).2
        ⟨x, y, (top_adj _ _).2 (fun h => different (congrArg Subtype.val h)), rfl, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_edgeFinset.2 ((mem_edgeSet clique).2 edge)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, by simp, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, by simp, rfl⟩)
  have upper : B.edgeFinset.card ≤ core.card.choose 2 + 2 * leaves.card := by
    have total := Finset.card_le_card cover
    have addLast := Finset.card_union_le (clique.edgeFinset ∪ primary) secondary
    have addFirst := Finset.card_union_le clique.edgeFinset primary
    omega
  have hubNeighbours : core.erase a ∪ leaves ⊆ B.neighborFinset a := by
    intro x hx
    apply (B.mem_neighborFinset a x).2
    rcases Finset.mem_union.1 hx with central | leaf
    · exact atCore x (Finset.mem_erase.1 central).2 (Finset.mem_erase.1 central).1
    · exact atLeaves x leaf
  have lower : core.card - 1 + leaves.card ≤ B.degree a := by
    have count := Finset.card_le_card hubNeighbours
    have disjoint : Disjoint (core.erase a) leaves := separate.mono_left (Finset.erase_subset _ _)
    rw [Finset.card_union_of_disjoint disjoint, Finset.card_erase_of_mem centre] at count
    exact count
  rcases coreSize with three | four
  · rw [three] at upper lower
    rw [show Nat.choose 3 2 = 3 by decide] at upper
    omega
  · rw [four] at upper lower
    rw [show Nat.choose 4 2 = 6 by decide] at upper
    omega

/-- A strongly induced block with the hub budget supplies the local
choice used by the global assembly. -/
theorem retain_induced {V : Type u} [Fintype V] {G B : SimpleGraph V} [DecidableRel B.Adj]
    (closed : C6StrongInduction.StronglyInduced G B) (a : V) (half : B.edgeFinset.card ≤ 2 * B.degree a) :
    ∃ J : SimpleGraph V, J ≤ B ∧ Nat.card B.edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ B ≤ J → C6MaximalBicliques.AvoidsShortCyclesOn X B := by
  obtain ⟨J, sub, no3, no4, count⟩ := retain B a half
  exact ⟨J, sub, count, C6StrongInduction.safe_choice closed no3 no4⟩

#check retain_induced
#check fan_degree_budget
#print axioms retain_induced
#print axioms fan_degree_budget

end Erdos556External.C6HalfStar
