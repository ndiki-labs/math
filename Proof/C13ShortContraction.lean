module
import all C13ContractionDegree
import all C13ShortStop

/-! Christian Hissibini, private. When the minimum degree is at most
five, choose an incident preserving contraction and retain a minimum
vertex as the one deleted by the contraction. -/
namespace Erdos556External.C13ShortContraction

open SimpleGraph C13StabilityRecruitment
open C13ContractibleEdge (contracted)
open scoped Classical
set_option autoImplicit false

structure Step {V : Type} [Fintype V] (G : SimpleGraph V) where
  removed : V
  anchor : ↥({removed}ᶜ : Set V)
  adjacent : G.Adj removed anchor.val
  overlap : ({v : V | G.Adj removed v ∧ G.Adj anchor.val v} : Set V).ncard≤4
  kept : DeletionConnected (contracted G removed anchor)
  least_when_low : (∃ v,(G.neighborSet v).ncard≤5) →
    ∀ w,(G.neighborSet removed).ncard≤(G.neighborSet w).ncard

theorem choose {V : Type} [Fintype V] (G : SimpleGraph V) (room : 4≤Fintype.card V)
    (deletion : DeletionConnected G) (admissible : Admissible G) : Nonempty (Step G) := by
  classical
  by_cases low : ∃ v,(G.neighborSet v).ncard≤5
  · obtain ⟨v,vLow⟩ := low
    obtain ⟨x,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun x=>(G.neighborSet x).ncard) ⟨v,Finset.mem_univ v⟩
    have xLow := (least v (Finset.mem_univ v)).trans vLow
    obtain ⟨y,edge,kept⟩ := C13ContractibleEdge.exists_preserving_contraction G room deletion x
    let common := ({w : V | G.Adj x w ∧ G.Adj y.val w} : Set V)
    have included : insert y.val common⊆G.neighborSet x := by
      rintro z (eq|pair)
      · exact eq.symm ▸ edge
      exact pair.1
    have fresh : y.val∉common := fun pair=>G.irrefl pair.2
    have size := Set.ncard_le_ncard included
    rw [Set.ncard_insert_of_notMem fresh] at size
    have overlap : common.ncard≤4 := by omega
    exact ⟨⟨x,y,edge,overlap,kept,fun _ w=>least w (Finset.mem_univ w)⟩⟩
  obtain ⟨x,y,edge,few,kept⟩ := admissible
  exact ⟨⟨x,y,edge,few,kept,fun hasLow=>(low hasLow).elim⟩⟩

theorem descend {V : Type} [Fintype V] (G : SimpleGraph V) (S : Step G) (room : 14≤Fintype.card V)
    (ceiling : CycleCeiling G) (dense : 5*Fintype.card V-12<G.edgeSet.ncard) :
    CycleCeiling (contracted G S.removed S.anchor) ∧
      5*Fintype.card ↥({S.removed}ᶜ : Set V)-12<(contracted G S.removed S.anchor).edgeSet.ncard := by
  classical
  have card : Fintype.card ↥({S.removed}ᶜ : Set V)=Fintype.card V-1 := by
    rw [Fintype.card_compl_set ({S.removed} : Set V)]
    exact congrArg (Fintype.card V - ·) (Fintype.card_subtype_eq S.removed)
  have loss := C13ContractibleEdge.edge_loss G S.removed S.anchor S.adjacent
  have few := S.overlap
  refine ⟨C13ContractibleEdge.preserves_cycle_ceiling G S.removed S.anchor S.adjacent 13 ceiling,?_⟩
  rw [card]
  omega

theorem least_from_survivor {V : Type} [Fintype V] {G : SimpleGraph V} (S : Step G)
    (z : ↥({S.removed}ᶜ : Set V))
    (low : ((contracted G S.removed S.anchor).neighborSet z).ncard≤4) :
    ∀ w,(G.neighborSet S.removed).ncard≤(G.neighborSet w).ncard := by
  have physical := C13ContractionDegree.retained G S.removed S.anchor z
  exact S.least_when_low ⟨z.val,by omega⟩

#print axioms choose
#print axioms descend
#print axioms least_from_survivor
end Erdos556External.C13ShortContraction
