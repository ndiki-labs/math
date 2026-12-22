module
public meta import Lean.PrivateName
import all Even18FiveHot
import all Even20EightBlockPartition
import all Odd34FiveGraph

namespace Erdos556External.C34FiveHot
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Even20EightContactRoutes Even20EightContactBlocks Even20EightBlockPartition
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

open Even18FiveHot (rows)

macro "c34FiveHotFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even18FiveHot name.getId))

private def roads : Roads 6 := c34FiveHotFact% Erdos556External.Even18FiveHot.roads
private theorem edges : ∀ a b,adjacency roads.edges a b → Odd34FiveGraph.graph {2,3,5,6,7,8,9} a b :=
  c34FiveHotFact% Erdos556External.Even18FiveHot.edges
private theorem valid : roads.Valid 6 := c34FiveHotFact% Erdos556External.Even18FiveHot.valid
private theorem window : canChoose roads.conflict 9 (labels 6)=false :=
  c34FiveHotFact% Erdos556External.Even18FiveHot.window

theorem payment {V : Type u} (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (short : p≤17)
    (omitted : Odd36FiveDetourMissing.missing G Q={2,3,5,6,7,8,9}) :
    (∑ r : Fin 8,contacts P (Q.vertex (rows r)))≤24 := by
  have physical (a b : Fin 6) (e : adjacency roads.edges a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    apply (Odd34FiveGraph.graph_agrees G Q a b).mp
    rw [omitted]
    exact edges a b e
  have covered (i : Fin (p+1)) : ∃ j : Fin 3,6*j.val ≤ i.val ∧ i.val < 6*j.val+6 := by
    have limit := i.isLt
    refine ⟨⟨i.val/6,by omega⟩,?_⟩
    change 6*(i.val/6) ≤ i.val ∧ i.val < 6*(i.val/6)+6
    omega
  have paid := contact_sum G P (Q.vertex ∘ roads.rows) (fun j : Fin 3=>6*j.val)
    (fun _=>6) (fun _=>8) covered
    (fun j=>local_bound G P roads Q.vertex Q.injective apart physical absent valid window (6*j.val))
  have same (i : Fin 8) : roads.rows i=rows i := rfl
  simpa only [Function.comp_apply,same,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul] using paid

#print axioms payment
end Erdos556External.C34FiveHot
