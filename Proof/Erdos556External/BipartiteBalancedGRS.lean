module
import all Erdos556External.BipartiteBalancedPath
import all Erdos556External.BipartiteDisconnectedGRS
import Mathlib.Data.Fintype.EquivFin

/-! Christian Hissibini. The balanced base of the GRS upper bound on
the actual graph. The two finite labels enumerate its actual parts. -/
namespace Erdos556External.BipartiteBalancedGRS

open Erdos556.OddWindows SimpleGraph
open BipartiteDisconnectedGRS (Part)
set_option autoImplicit false
universe u

private noncomputable def oriented_edges {V : Type u} {G : SimpleGraph V} (side : V → Bool)
    (proper : ∀ x y,G.Adj x y → side x≠side y) {n : Nat}
    (left : Fin n ≃ Part side false) (right : Fin n ≃ Part side true) :
    {p : Fin n × Fin n // G.Adj (left p.1).val (right p.2).val} ≃ G.edgeSet := by
  classical
  let send (p : {p : Fin n × Fin n // G.Adj (left p.1).val (right p.2).val}) : G.edgeSet :=
    ⟨s((left p.val.1).val,(right p.val.2).val), (mem_edgeSet G).2 p.property⟩
  apply Equiv.ofBijective send
  constructor
  · intro p q equal
    have same := congrArg Subtype.val equal
    change s((left p.val.1).val,(right p.val.2).val)=s((left q.val.1).val,(right q.val.2).val) at same
    rcases Sym2.eq_iff.1 same with ⟨first,second⟩ | ⟨cross,_⟩
    · exact Subtype.ext (Prod.ext (left.injective (Subtype.ext first)) (right.injective (Subtype.ext second)))
    · have impossible : false=true :=
        (left p.val.1).property.symm.trans ((congrArg side cross).trans (right q.val.2).property)
      cases impossible
  · rintro ⟨edge,member⟩
    revert member
    refine Sym2.ind (fun x y => ?_) edge
    intro member
    have xy : G.Adj x y := (mem_edgeSet G).1 member
    have orient {a b : V} (ha : side a=false) (hb : side b=true) (ab : G.Adj a b) :
        ∃ q,send q=⟨s(a,b),(mem_edgeSet G).2 ab⟩ := by
      let i := left.symm ⟨a,ha⟩
      let j := right.symm ⟨b,hb⟩
      have first : (left i).val=a := congrArg Subtype.val (left.apply_symm_apply ⟨a,ha⟩)
      have second : (right j).val=b := congrArg Subtype.val (right.apply_symm_apply ⟨b,hb⟩)
      have actual : G.Adj (left i).val (right j).val := by rw [first,second]; exact ab
      refine ⟨⟨(i,j),actual⟩,Subtype.ext ?_⟩
      change s((left i).val,(right j).val)=s(a,b)
      rw [first,second]
    cases hx : side x <;> cases hy : side y
    · exact (proper _ _ xy (hx.trans hy.symm)).elim
    · exact orient hx hy xy
    · obtain ⟨q,hq⟩ := orient hy hx xy.symm
      exact ⟨q,hq.trans (Subtype.ext Sym2.eq_swap)⟩
    · exact (proper _ _ xy (hx.trans hy.symm)).elim

/-- When both actual sides have c+1 vertices, the strict edge surplus
would give a forbidden even path. No connectivity premise is needed. -/
theorem base_bound {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (proper : ∀ x y,G.Adj x y → side x≠side y) (c : Nat)
    (leftCard : Nat.card (Part side false)=c+1) (rightCard : Nat.card (Part side true)=c+1)
    (absent : ¬ Nonempty (Path G.Adj (2*c+2))) : G.edgeFinset.card≤c*(c+1) := by
  classical
  let n := c+1
  let left : Fin n ≃ Part side false :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card,n] using leftCard)).symm
  let right : Fin n ≃ Part side true :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card,n] using rightCard)).symm
  let R (i j : Fin n) : Prop := G.Adj (left i).val (right j).val
  have arcCount : Fintype.card {p : Fin n × Fin n // R p.1 p.2} = G.edgeFinset.card :=
    (Fintype.card_congr (oriented_edges side proper left right)).trans (card_edgeSet (G := G))
  by_contra tooMany
  have missing : Nat.card {p : Fin n × Fin n // ¬ R p.1 p.2}<n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,arcCount,Fintype.card_prod,Fintype.card_fin]
    dsimp [n] at *
    have expanded : (c+1)*(c+1)=c*(c+1)+(c+1) := by ring
    rw [expanded]
    omega
  obtain ⟨P⟩ := BipartiteBalancedPath.spanning_path (n := n) (by dsimp [n];omega) R missing
  let labels : Fin n ⊕ Fin n → V
    | .inl i => (left i).val
    | .inr j => (right j).val
  have inj : Function.Injective labels := by
    intro p q equal
    cases p with
    | inl i =>
      cases q with
      | inl j => exact congrArg Sum.inl (left.injective (Subtype.ext equal))
      | inr j =>
        have no : false=true := (left i).property.symm.trans ((congrArg side equal).trans (right j).property)
        cases no
    | inr i =>
      cases q with
      | inl j =>
        have no : true=false := (right i).property.symm.trans ((congrArg side equal).trans (left j).property)
        cases no
      | inr j => exact congrArg Sum.inr (right.injective (Subtype.ext equal))
  have maps {p q : Fin n ⊕ Fin n} (edge : BipartiteBalancedPath.adjacency R p q) :
      G.Adj (labels p) (labels q) := by
    cases p <;> cases q
    · exact edge.elim
    · exact edge
    · exact (show G.Adj _ _ from edge).symm
    · exact edge.elim
  let actual : Path G.Adj (2*n) := ⟨labels ∘ P.vertex,inj.comp P.injective,fun i => maps (P.step i)⟩
  exact absent (by simpa only [n,show 2*(c+1)=2*c+2 by omega] using Nonempty.intro actual)

#check base_bound
#print axioms base_bound

end Erdos556External.BipartiteBalancedGRS
