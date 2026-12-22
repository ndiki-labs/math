module
import all Even20EightBlockPartition
import all Odd34FiveGraph

namespace Erdos556External.Even18FiveHot
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Even20EightContactRoutes Even20EightContactBlocks Even20EightBlockPartition
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def rows (i : Fin 8) : Fin 6 :=
  [0,1,2,3,4,5,2,3][i.val]?.getD 0

private def route : Fin 6 → Fin 6 → Nat → List (Fin 6)
  | 0, 0, 1 => [0]
  | 0, 1, 1 => [0, 1]
  | 0, 1, 2 => [0, 1]
  | 0, 1, 3 => [0, 2, 1]
  | 0, 1, 4 => [0, 5, 3, 2, 1]
  | 0, 1, 5 => [0, 5, 3, 2, 1]
  | 0, 2, 1 => [0, 2]
  | 0, 2, 2 => [0, 2]
  | 0, 2, 3 => [0, 1, 2]
  | 0, 2, 4 => [0, 5, 3, 2]
  | 0, 2, 5 => [0, 5, 4, 3, 2]
  | 0, 3, 2 => [0, 2, 3]
  | 0, 3, 3 => [0, 2, 3]
  | 0, 3, 4 => [0, 1, 2, 3]
  | 0, 4, 2 => [0, 5, 4]
  | 0, 4, 3 => [0, 5, 4]
  | 0, 4, 4 => [0, 2, 3, 4]
  | 0, 4, 5 => [0, 1, 2, 3, 4]
  | 0, 5, 1 => [0, 5]
  | 0, 5, 2 => [0, 5]
  | 0, 5, 3 => [0, 2, 3, 5]
  | 0, 5, 4 => [0, 2, 3, 5]
  | 0, 5, 5 => [0, 1, 2, 3, 5]
  | 1, 0, 1 => [1, 0]
  | 1, 0, 2 => [1, 0]
  | 1, 0, 3 => [1, 2, 0]
  | 1, 0, 4 => [1, 2, 3, 5, 0]
  | 1, 0, 5 => [1, 2, 3, 5, 0]
  | 1, 1, 1 => [1]
  | 1, 2, 1 => [1, 2]
  | 1, 2, 2 => [1, 2]
  | 1, 2, 3 => [1, 0, 2]
  | 1, 2, 4 => [1, 0, 5, 3, 2]
  | 1, 2, 5 => [1, 0, 5, 3, 2]
  | 1, 3, 2 => [1, 2, 3]
  | 1, 3, 3 => [1, 2, 3]
  | 1, 3, 4 => [1, 0, 2, 3]
  | 1, 3, 5 => [1, 0, 5, 4, 3]
  | 1, 4, 3 => [1, 0, 5, 4]
  | 1, 4, 4 => [1, 0, 5, 4]
  | 1, 4, 5 => [1, 0, 2, 3, 4]
  | 1, 5, 2 => [1, 0, 5]
  | 1, 5, 3 => [1, 0, 5]
  | 1, 5, 4 => [1, 2, 0, 5]
  | 1, 5, 5 => [1, 0, 2, 3, 5]
  | 2, 0, 1 => [2, 0]
  | 2, 0, 2 => [2, 0]
  | 2, 0, 3 => [2, 1, 0]
  | 2, 0, 4 => [2, 3, 5, 0]
  | 2, 0, 5 => [2, 3, 4, 5, 0]
  | 2, 1, 1 => [2, 1]
  | 2, 1, 2 => [2, 1]
  | 2, 1, 3 => [2, 0, 1]
  | 2, 1, 4 => [2, 3, 5, 0, 1]
  | 2, 1, 5 => [2, 3, 5, 0, 1]
  | 2, 2, 1 => [2]
  | 2, 3, 1 => [2, 3]
  | 2, 3, 2 => [2, 3]
  | 2, 3, 3 => [2, 0, 5, 3]
  | 2, 3, 4 => [2, 0, 5, 3]
  | 2, 3, 5 => [2, 0, 5, 4, 3]
  | 2, 4, 2 => [2, 3, 4]
  | 2, 4, 3 => [2, 3, 4]
  | 2, 4, 4 => [2, 0, 5, 4]
  | 2, 4, 5 => [2, 0, 5, 3, 4]
  | 2, 5, 2 => [2, 0, 5]
  | 2, 5, 3 => [2, 0, 5]
  | 2, 5, 4 => [2, 1, 0, 5]
  | 3, 0, 2 => [3, 2, 0]
  | 3, 0, 3 => [3, 2, 0]
  | 3, 0, 4 => [3, 2, 1, 0]
  | 3, 1, 2 => [3, 2, 1]
  | 3, 1, 3 => [3, 2, 1]
  | 3, 1, 4 => [3, 2, 0, 1]
  | 3, 1, 5 => [3, 4, 5, 0, 1]
  | 3, 2, 1 => [3, 2]
  | 3, 2, 2 => [3, 2]
  | 3, 2, 3 => [3, 5, 0, 2]
  | 3, 2, 4 => [3, 5, 0, 2]
  | 3, 2, 5 => [3, 4, 5, 0, 2]
  | 3, 3, 1 => [3]
  | 3, 4, 1 => [3, 4]
  | 3, 4, 2 => [3, 4]
  | 3, 4, 3 => [3, 5, 4]
  | 3, 4, 4 => [3, 2, 0, 5, 4]
  | 3, 4, 5 => [3, 2, 0, 5, 4]
  | 3, 5, 1 => [3, 5]
  | 3, 5, 2 => [3, 5]
  | 3, 5, 3 => [3, 4, 5]
  | 3, 5, 4 => [3, 2, 0, 5]
  | 3, 5, 5 => [3, 2, 1, 0, 5]
  | 4, 0, 2 => [4, 5, 0]
  | 4, 0, 3 => [4, 5, 0]
  | 4, 0, 4 => [4, 3, 2, 0]
  | 4, 0, 5 => [4, 3, 2, 1, 0]
  | 4, 1, 3 => [4, 3, 2, 1]
  | 4, 1, 4 => [4, 3, 2, 1]
  | 4, 1, 5 => [4, 3, 2, 0, 1]
  | 4, 2, 2 => [4, 3, 2]
  | 4, 2, 3 => [4, 3, 2]
  | 4, 2, 4 => [4, 5, 0, 2]
  | 4, 2, 5 => [4, 3, 5, 0, 2]
  | 4, 3, 1 => [4, 3]
  | 4, 3, 2 => [4, 3]
  | 4, 3, 3 => [4, 5, 3]
  | 4, 3, 4 => [4, 5, 0, 2, 3]
  | 4, 3, 5 => [4, 5, 0, 2, 3]
  | 4, 4, 1 => [4]
  | 4, 5, 1 => [4, 5]
  | 4, 5, 2 => [4, 5]
  | 4, 5, 3 => [4, 3, 5]
  | 4, 5, 4 => [4, 3, 2, 0, 5]
  | 4, 5, 5 => [4, 3, 2, 0, 5]
  | 5, 0, 1 => [5, 0]
  | 5, 0, 2 => [5, 0]
  | 5, 0, 3 => [5, 3, 2, 0]
  | 5, 0, 4 => [5, 3, 2, 0]
  | 5, 0, 5 => [5, 3, 2, 1, 0]
  | 5, 1, 2 => [5, 0, 1]
  | 5, 1, 3 => [5, 0, 1]
  | 5, 1, 4 => [5, 0, 2, 1]
  | 5, 1, 5 => [5, 3, 2, 0, 1]
  | 5, 2, 2 => [5, 0, 2]
  | 5, 2, 3 => [5, 0, 2]
  | 5, 2, 4 => [5, 0, 1, 2]
  | 5, 3, 1 => [5, 3]
  | 5, 3, 2 => [5, 3]
  | 5, 3, 3 => [5, 4, 3]
  | 5, 3, 4 => [5, 0, 2, 3]
  | 5, 3, 5 => [5, 0, 1, 2, 3]
  | 5, 4, 1 => [5, 4]
  | 5, 4, 2 => [5, 4]
  | 5, 4, 3 => [5, 3, 4]
  | 5, 4, 4 => [5, 0, 2, 3, 4]
  | 5, 4, 5 => [5, 0, 2, 3, 4]
  | 5, 5, 1 => [5]
  | _, _, _ => []

private def mask (a b : Fin 6) : Nat :=
  (List.range 6).foldl (fun v d=>if route a b d=[] then v else v+2^d) 0

private def roads : Roads 6 :=
  ⟨rows,[(0,1),(0,2),(0,5),(1,2),(2,3),(3,4),(3,5),(4,5)],fun i j=>mask (rows i) (rows j),
    fun i j d=>route (rows i) (rows j) d⟩

private theorem edges : ∀ a b,adjacency roads.edges a b → Odd34FiveGraph.graph {2,3,5,6,7,8,9} a b := by
  decide +kernel

private theorem valid : roads.Valid 6 := by decide +kernel
private theorem window : canChoose roads.conflict 9 (labels 6)=false := by decide +kernel

theorem payment {V : Type u} (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (short : p≤23)
    (omitted : Odd36FiveDetourMissing.missing G Q={2,3,5,6,7,8,9}) :
    (∑ r : Fin 8,contacts P (Q.vertex (rows r)))≤32 := by
  have physical (a b : Fin 6) (e : adjacency roads.edges a b) : G.Adj (Q.vertex a) (Q.vertex b) := by
    apply (Odd34FiveGraph.graph_agrees G Q a b).mp
    rw [omitted]
    exact edges a b e
  have covered (i : Fin (p+1)) : ∃ j : Fin 4,6*j.val ≤ i.val ∧ i.val < 6*j.val+6 := by
    have limit := i.isLt
    refine ⟨⟨i.val/6,by omega⟩,?_⟩
    change 6*(i.val/6) ≤ i.val ∧ i.val < 6*(i.val/6)+6
    omega
  have paid := contact_sum G P (Q.vertex ∘ roads.rows) (fun j : Fin 4=>6*j.val)
    (fun _=>6) (fun _=>8) covered
    (fun j=>local_bound G P roads Q.vertex Q.injective apart physical absent valid window (6*j.val))
  simpa [roads] using paid

#print axioms payment
end Erdos556External.Even18FiveHot
