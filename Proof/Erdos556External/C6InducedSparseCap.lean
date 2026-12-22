module
import all Erdos556External.C6SparseCore
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! The induction by deletion for the structural C₆ bound.
Christian Hissibini. The declared nine-vertex premise is an open proof
obligation from C6-STRUCTURAL-PATH-COUNT-SELECTION-r1.md. -/
namespace Erdos556External.C6InducedSparseCap

open C6ShortCyclePaths
set_option autoImplicit false
universe u

/-- The precise base case still required by the induction. -/
def NineVertexCap : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 9 → ¬ HasCycle G 3 → ¬ HasCycle G 4 →
    ¬ HasCycle G 6 → G.edgeFinset.card ≤ 10

private theorem cycle_of_induced {V : Type u} (G : SimpleGraph V) (s : Set V) {k : Nat}
    (cycle : HasCycle (G.induce s) k) : HasCycle G k := by
  obtain ⟨vertices, injective, edges⟩ := cycle
  exact ⟨fun i => (vertices i).val,
    fun _ _ equal => injective (Subtype.ext equal), fun i => edges i⟩

private theorem at_order (base : NineVertexCap.{u}) (n : Nat) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 9 ≤ n → n ≤ 21 → ¬ HasCycle G 3 →
      ¬ HasCycle G 4 → ¬ HasCycle G 6 → G.edgeFinset.card ≤ 2*n-8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V inst G dec size lower upper no3 no4 no6
    classical
    by_cases nine : n = 9
    · simpa only [nine] using base G (size.trans nine) no3 no4 no6
    by_cases minimum : ∀ v, 3 ≤ G.degree v
    · rw [← size]
      exact C6SparseCore.cap_of_min_degree_three G no3 no4 no6 minimum
        (by omega) (by omega)
    obtain ⟨v, small⟩ := Classical.not_forall.mp minimum
    have loss : G.degree v ≤ 2 := by omega
    let s : Set V := ({v} : Set V)ᶜ
    let H := G.induce s
    have reducedOrder : Fintype.card ↥s = n-1 := by
      change Fintype.card ↥(({v} : Set V)ᶜ) = n-1
      rw [Fintype.card_compl_set, Set.card_singleton, size]
    have count : H.edgeFinset.card + G.degree v = G.edgeFinset.card := by
      change (G.induce ({v} : Set V)ᶜ).edgeFinset.card + _ = _
      rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
      exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
    have smaller : H.edgeFinset.card ≤ 2*(n-1)-8 :=
      ih (n-1) (by omega) H reducedOrder (by omega) (by omega)
        (fun cycle => no3 (cycle_of_induced G s cycle))
        (fun cycle => no4 (cycle_of_induced G s cycle))
        (fun cycle => no6 (cycle_of_induced G s cycle))
    omega

/-- Consumes the nine-vertex anchor and no other graph premise. -/
theorem cap_from_nine (base : NineVertexCap.{u}) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lower : 9 ≤ Fintype.card V)
    (upper : Fintype.card V ≤ 21) (no3 : ¬ HasCycle G 3)
    (no4 : ¬ HasCycle G 4) (no6 : ¬ HasCycle G 6) :
    G.edgeFinset.card ≤ 2*Fintype.card V-8 :=
  at_order base (Fintype.card V) G rfl lower upper no3 no4 no6

#check cap_from_nine
#print axioms cap_from_nine

end Erdos556External.C6InducedSparseCap
