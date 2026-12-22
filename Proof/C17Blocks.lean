module
import all FibreDecomposition
import all C17Local
namespace Erdos556External.C17Blocks
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Anchored {n : Nat} (G : Graph n) (B : VertexSubset n) : Prop :=
  let U := (List.finRange B.order).map B.vertex
  ∃ f : Fin n → Fin n, (∀ x,x∉U→∀ y,y∉U→G.Adj x y→f x=f y) ∧
    (∀ x,x∉U→∀ a∈U,G.Adj x a→a=f x)

theorem to_local {n : Nat} {G : Graph n} {B : VertexSubset n}
    (strong : G.Anchoring B) : Anchored G B := by
  obtain ⟨f,fixed,flat⟩ := strong
  let U := (List.finRange B.order).map B.vertex
  have out (v : Fin n) (h : v∉U) (i) : B.vertex i≠v := fun e=>
    h (List.mem_map.mpr ⟨i,by simp,e⟩)
  refine ⟨B.vertex ∘ f,fun x hx y _ e=>congrArg B.vertex (flat x y (out _ hx) e),?_⟩
  intro x hx a ha edge
  have same := flat x a (out _ hx) edge
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  rw [fixed] at same
  exact congrArg B.vertex same.symm

private theorem sum_perm {a b : List Nat} (permutation : a.Perm b) : a.sum=b.sum := by
  induction permutation with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y rest => simp only [List.sum_cons,Nat.add_left_comm]
  | trans _ _ first second => exact first.trans second

theorem large {G : Graph 65} (dense : 690≤G.edgeCount) (free : ¬ContainsExact G 17)
    : ∃ B : VertexSubset 65,48≤B.order ∧ (G.induced B.vertex).IsTwoConnected ∧
      G.edgeCount≤(G.induced B.vertex).edgeCount+cost B.order ∧ Anchored G B := by
  classical
  obtain ⟨decomposition⟩ := G.exists_fibreDecomposition
  let cost (B : VertexSubset 65) := B.order-1
  let value (B : VertexSubset 65) := (G.induced B.vertex).edgeCount
  let blocks := decomposition.blocks
  have noLocal (B : VertexSubset 65) : ¬ContainsExact (G.induced B.vertex) 17 :=
    fun cycle=>free (exact_cycle_of_induced G B.vertex B.injective cycle)
  have values (B : VertexSubset 65) (member : B∈blocks) : value B≤oddCap B.order := by
    rcases decomposition.connected B member with two | connected
    · have crossed := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      rw [show cycleFreeEdgeBound B.order=1 by rw [two];rfl] at crossed
      have over : oddCap B.order=1 := by rw [two];decide
      exact over.symm ▸ crossed
    exact local_bound B.order B.order_le _ connected (noLocal B)
  have costBounds (B : VertexSubset 65) (member : B∈blocks) : 1≤cost B := by
    have h := decomposition.order_ge_two B member
    dsimp [cost]
    omega
  have precise (B : VertexSubset 65) (member : B∈blocks) : cost B+1=B.order := by
    have h := decomposition.order_ge_two B member
    dsimp [cost];omega
  have whole : (blocks.map value).sum=G.edgeCount := decomposition.edge_sum.symm
  have room : (blocks.map cost).sum≤64 := decomposition.vertex_budget
  have existsBig : ∃ B∈blocks,48≤B.order := by
    by_cases has : ∃ B∈blocks,48≤B.order
    · exact has
    exfalso
    have packed := packing 47 (Or.inl rfl) blocks cost value room (fun B member=>by
      have h : ¬48≤B.order := fun enough=>has ⟨B,member,enough⟩
      rw [precise B member]
      exact ⟨costBounds B member,by omega,values B member⟩)
    rw [whole] at packed
    have limit := monotone47 ⟨(blocks.map cost).sum,by omega⟩ ⟨64,by decide⟩ room
    change allowance 47 (blocks.map cost).sum≤allowance 47 64 at limit
    rw [full47] at limit
    omega
  obtain ⟨B,member,large⟩ := existsBig
  let other := blocks.erase B
  have apart : (B::other).Perm blocks := (List.perm_cons_erase member).symm
  have costSum := sum_perm (apart.map cost)
  have valueSum := sum_perm (apart.map value)
  simp only [List.map_cons,List.sum_cons] at costSum valueSum
  have otherRoom : (other.map cost).sum≤65-B.order := by
    have booked := precise B member
    omega
  have leftBound := packing 65 (Or.inr rfl) other cost value (by omega) (fun C memberC=>by
    have actual := List.mem_of_mem_erase memberC
    rw [precise C actual]
    exact ⟨costBounds C actual,C.order_le,values C actual⟩)
  have bUpper := B.order_le
  have numeric := monotone65 ⟨(other.map cost).sum,by omega⟩ ⟨65-B.order,by omega⟩ otherRoom
  change allowance 65 (other.map cost).sum≤allowance 65 (65-B.order) at numeric
  have exterior := Nat.le_trans leftBound numeric
  have exactly := targets ⟨B.order,by omega⟩ large
  change allowance 65 (65-B.order)=C17Blocks.cost B.order at exactly
  have connected := (decomposition.connected B member).resolve_left (by omega)
  exact ⟨B,large,connected,by change G.edgeCount≤value B+C17Blocks.cost B.order;omega,
    to_local (decomposition.outside_attachment _ member)⟩

#print axioms large
end Erdos556External.C17Blocks
