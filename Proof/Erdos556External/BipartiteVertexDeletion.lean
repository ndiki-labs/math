module
import all Erdos556External.BipartiteDisconnectedGRS
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Christian Hissibini. Erasing a vertex from an actual bipartite graph
preserves path absence and changes the two populations and edge budget
by the exact quantities required in the GRS induction. -/
namespace Erdos556External.BipartiteVertexDeletion

open SimpleGraph Erdos556.OddWindows
open BipartiteDisconnectedGRS (Part)
open scoped Classical
set_option autoImplicit false
universe u

abbrev Remain {V : Type u} (v : V) := ↥({v}ᶜ : Set V)

abbrev erase {V : Type u} (G : SimpleGraph V) (v : V) : SimpleGraph (Remain v) :=
  G.induce ({v}ᶜ : Set V)

abbrev restricted {V : Type u} {v : V} (side : V → Bool) (x : Remain v) : Bool :=
  side x.val

theorem lower_order {V : Type u} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card (Remain v)<Fintype.card V := by
  classical
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro surjective
  obtain ⟨x,hit⟩ := surjective v
  exact x.property (Set.mem_singleton_iff.mpr hit)

theorem no_path {V : Type u} {G : SimpleGraph V} {n : Nat}
    (absent : ¬ Nonempty (Path G.Adj n)) (v : V) :
    ¬ Nonempty (Path (erase G v).Adj n) := by
  rintro ⟨P⟩
  exact absent ⟨{
    vertex := fun i => (P.vertex i).val
    injective := fun _ _ same => P.injective (Subtype.ext same)
    step := fun i => P.step i }⟩

theorem count_edges {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (erase G v).edgeFinset.card+G.degree v=G.edgeFinset.card := by
  rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)

theorem degree_le {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (w : Remain v) :
    (erase G v).degree w≤G.degree w.val := by
  classical
  let send (x : (erase G v).neighborSet w) : G.neighborSet w.val := ⟨x.val.val,x.property⟩
  have injective : Function.Injective send := by
    intro x y same
    have values := congrArg (fun z : G.neighborSet w.val => z.val) same
    exact Subtype.ext (Subtype.ext values)
  simpa only [card_neighborSet_eq_degree] using Fintype.card_le_of_injective send injective

theorem count_side {V : Type u} [Fintype V] (side : V → Bool) (shade : Bool) (v : V) :
    Nat.card (Part (@restricted V v side) shade)+(if side v=shade then 1 else 0) =
      Nat.card (Part side shade) := by
  classical
  let whole := (Finset.univ : Finset V).filter (fun x => side x=shade)
  let remaining := whole.erase v
  have old : Nat.card (Part side shade)=whole.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype whole (by intro x; simp [whole])
  let pack : Part (@restricted V v side) shade ≃ {x : V // x ∈ remaining} := {
    toFun := fun x => ⟨x.val.val,by
      apply Finset.mem_erase.2
      exact ⟨x.val.property,Finset.mem_filter.2 ⟨Finset.mem_univ _,x.property⟩⟩⟩
    invFun := fun x => ⟨⟨x.val,(Finset.mem_erase.1 x.property).1⟩,
      (Finset.mem_filter.1 (Finset.mem_erase.1 x.property).2).2⟩
    left_inv := by rintro ⟨⟨x,hx⟩,shadeX⟩; rfl
    right_inv := by rintro ⟨x,mem⟩; rfl }
  have after : Nat.card (Part (@restricted V v side) shade)=remaining.card := by
    rw [Nat.card_congr pack,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [old,after]
  by_cases erasedShade : side v=shade
  · have erased : v ∈ whole := by simp [whole,erasedShade]
    have positive := Finset.card_pos.2 ⟨v,erased⟩
    rw [if_pos erasedShade,show remaining.card=whole.card-1 from Finset.card_erase_of_mem erased]
    omega
  · have elsewhere : v ∉ whole := by simp [whole,erasedShade]
    simp [remaining,erasedShade,Finset.erase_eq_of_notMem elsewhere]

/-- The elementary product bound for a simple bipartite graph. -/
theorem trivial_edges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool)
    (proper : ∀ x y,G.Adj x y → side x≠side y) :
    G.edgeFinset.card≤Nat.card (Part side false)*Nat.card (Part side true) := by
  classical
  let left := (Finset.univ : Finset V).filter (fun v => side v=false)
  let right := (Finset.univ : Finset V).filter (fun v => side v=true)
  have bip : G.IsBipartiteWith (left : Set V) (right : Set V) := by
    constructor
    · rw [Set.disjoint_left]
      intro v first second
      have h₁ := (Finset.mem_filter.1 (Finset.mem_coe.1 first)).2
      have h₂ := (Finset.mem_filter.1 (Finset.mem_coe.1 second)).2
      cases h₁.symm.trans h₂
    · intro x y edge
      have opp := proper x y edge
      cases sx : side x <;> cases sy : side y
      · exact (opp (sx.trans sy.symm)).elim
      · exact .inl ⟨by simp [left,sx],by simp [right,sy]⟩
      · exact .inr ⟨by simp [right,sx],by simp [left,sy]⟩
      · exact (opp (sx.trans sy.symm)).elim
  have countLeft : Nat.card (Part side false)=left.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype left (by intro x; simp [left])
  have countRight : Nat.card (Part side true)=right.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype right (by intro x; simp [right])
  have atMost (v : V) (mem : v ∈ left) : G.degree v≤right.card := by
    exact isBipartiteWith_degree_le bip mem
  rw [countLeft,countRight,← isBipartiteWith_sum_degrees_eq_card_edges bip]
  calc
    _ ≤ ∑ _v ∈ left,right.card := Finset.sum_le_sum atMost
    _ = _ := by simp [Finset.sum_const,Nat.nsmul_eq_mul]

#check count_edges
#check count_side
#check trivial_edges
#print axioms lower_order
#print axioms count_edges
#print axioms count_side
#print axioms trivial_edges

end Erdos556External.BipartiteVertexDeletion
