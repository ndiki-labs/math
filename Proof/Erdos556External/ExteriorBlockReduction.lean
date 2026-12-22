module
import all RamseyC9.LongCycleBlocks13
import all RamseyC9.DegreePeeling
import all Erdos556.Statement

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-REDUCTION-COUCHES.md, exterior bound in equation (4),
and Furedi--Gunderson arXiv:1310.6766, proof of Theorem 1.
Reuse the accepted GENERIC C9 block decomposition directly. Its exact
edge sum and vertex budget are proved, not supplied as assumptions.
The two-connected extremal theorem and the numerical potential remain
explicit premises: this is NOT a proof of Brandt, Kopylov, or FG.
The last theorem consumes the actual exterior list and transports exact
simple cycles back to the master colouring, preserving labelled vertices.
-/
namespace Erdos556External.ExteriorBlockReduction

open RamseyC9
set_option autoImplicit false
universe u

def ContainsExact {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ vertices : Fin k → Fin n, Function.Injective vertices ∧
    ∀ i, G.Adj (vertices i) (vertices (Erdos556.next i))

theorem exact_cycle_of_induced {n p k : Nat} (G : Graph n)
    (labels : Fin p → Fin n) (injective : Function.Injective labels)
    (cycle : ContainsExact (G.induced labels) k) : ContainsExact G k := by
  obtain ⟨vertices,distinct,edges⟩ := cycle
  exact ⟨labels ∘ vertices,injective.comp distinct,edges⟩

private theorem potential_sum {V : Type u} (xs : List V) (cost : V → Nat)
    (F : Nat → Nat) (budget : Nat) (zero : F 0=0)
    (add : ∀ a b,a+b ≤ budget → F a+F b ≤ F (a+b))
    (room : (xs.map cost).sum ≤ budget) :
    (xs.map (fun x => F (cost x))).sum ≤ F ((xs.map cost).sum) := by
  induction xs with
  | nil => simp [zero]
  | cons x xs ih =>
    have tailRoom : (xs.map cost).sum ≤ budget := by
      have consumed : cost x+(xs.map cost).sum ≤ budget := by simpa using room
      omega
    have tail := ih tailRoom
    have step := add (cost x) (xs.map cost).sum (by simpa using room)
    simpa only [List.map_cons,List.sum_cons] using Nat.le_trans (Nat.add_le_add_left tail _) step

/-- Reduce an actual finite graph to its genuine two-connected blocks.
The local extremal bound and the potential laws are still obligations. -/
theorem edge_bound_from_two_connected {n k : Nat} (G : Graph n)
    (cycleFree : ¬ ContainsExact G k) (F : Nat → Nat) (zero : F 0=0) (one : 1 ≤ F 1)
    (mono : ∀ a b,a ≤ b → b ≤ n-1 → F a ≤ F b)
    (add : ∀ a b,a+b ≤ n-1 → F a+F b ≤ F (a+b))
    (localBound : ∀ p, p ≤ n → ∀ H : Graph p,H.IsTwoConnected →
      ¬ ContainsExact H k → H.edgeCount ≤ F (p-1)) :
    G.edgeCount ≤ F (n-1) := by
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each : ∀ b ∈ blocks.blocks,(G.induced b.vertex).edgeCount ≤ F (b.order-1) := by
    intro b member
    rcases blocks.connected b member with two | connected
    · have small := (G.induced b.vertex).edge_count_le_small_bound (by omega)
      have cap : cycleFreeEdgeBound b.order=1 := by rw [two];rfl
      rw [cap] at small
      simpa only [two] using Nat.le_trans small one
    · exact localBound b.order b.order_le (G.induced b.vertex) connected
        (fun cycle => cycleFree (exact_cycle_of_induced G b.vertex b.injective cycle))
  have sumBound : (blocks.blocks.map (fun b => (G.induced b.vertex).edgeCount)).sum ≤
      (blocks.blocks.map (fun b => F (b.order-1))).sum := by
    have sumRows : ∀ xs : List (VertexSubset n),
        (∀ b ∈ xs,(G.induced b.vertex).edgeCount ≤ F (b.order-1)) →
        (xs.map (fun b => (G.induced b.vertex).edgeCount)).sum ≤
        (xs.map (fun b => F (b.order-1))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons b bs ih =>
        intro rows
        have head := rows b (by simp)
        have tail := ih (fun c hc => rows c (List.mem_cons_of_mem b hc))
        simpa using Nat.add_le_add head tail
    exact sumRows blocks.blocks each
  rw [blocks.edge_sum]
  exact Nat.le_trans sumBound (Nat.le_trans
    (potential_sum blocks.blocks (fun b : VertexSubset n => b.order-1) F (n-1) zero add blocks.vertex_budget)
    (mono _ _ blocks.vertex_budget (Nat.le_refl _)))

/-- The budget is on the real induced exterior of the original colour
graph, and cycle avoidance comes from the master exact-cycle predicate. -/
theorem actual_exterior_budget {N k : Nat} (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (cycleFree : ¬ Erdos556.MonochromaticCycle k colour)
    (F : Nat → Nat) (zero : F 0=0) (one : 1 ≤ F 1)
    (mono : ∀ a b,a ≤ b → b ≤ exterior.length-1 → F a ≤ F b)
    (add : ∀ a b,a+b ≤ exterior.length-1 → F a+F b ≤ F (a+b))
    (localBound : ∀ p,p ≤ exterior.length → ∀ H : Graph p,H.IsTwoConnected →
      ¬ ContainsExact H k → H.edgeCount ≤ F (p-1)) :
    (colourGraph colour symmetric c).edgeCountIn exterior ≤ F (exterior.length-1) := by
  let G := colourGraph colour symmetric c
  let labels : Fin exterior.length → Fin N := fun i => exterior[i.val]
  have injective : Function.Injective labels := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  have avoids : ¬ ContainsExact (G.induced labels) k := by
    intro cycle
    obtain ⟨vertices,vertexDistinct,edges⟩ := exact_cycle_of_induced G labels injective cycle
    exact cycleFree ⟨vertices,vertexDistinct,c,fun i => (edges i).2⟩
  have bound := edge_bound_from_two_connected (G.induced labels) avoids F zero one mono add localBound
  have enumerated : (List.finRange exterior.length).map labels=exterior := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,labels]
      rfl
  rwa [← Graph.edgeCountIn_finRange,G.edgeCountIn_induced,enumerated] at bound

#check exact_cycle_of_induced
#print axioms exact_cycle_of_induced
#check edge_bound_from_two_connected
#print axioms edge_bound_from_two_connected
#check actual_exterior_budget
#print axioms actual_exterior_budget

end Erdos556External.ExteriorBlockReduction
