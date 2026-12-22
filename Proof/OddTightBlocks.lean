module
import all FibreDecomposition
import all OddTightLocal
namespace Erdos556External.OddTightBlocks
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

theorem large {m : Nat} (lo : 10≤m) (hi : m≤15) {G : Graph (8*m+1)} (dense : floor m≤G.edgeCount) (free : ¬ContainsExact G (2*m+1))
    : ∃ B : VertexSubset (8*m+1),width m≤B.order ∧ (G.induced B.vertex).IsTwoConnected ∧
      G.edgeCount≤(G.induced B.vertex).edgeCount+cost m B.order ∧ Anchored G B := by
  classical
  obtain ⟨decomposition⟩ := G.exists_fibreDecomposition
  let cost (B : VertexSubset (8*m+1)) := B.order-1
  let value (B : VertexSubset (8*m+1)) := (G.induced B.vertex).edgeCount
  let blocks := decomposition.blocks
  have noLocal (B : VertexSubset (8*m+1)) : ¬ContainsExact (G.induced B.vertex) (2*m+1) :=
    fun cycle=>free (exact_cycle_of_induced G B.vertex B.injective cycle)
  have values (B : VertexSubset (8*m+1)) (member : B∈blocks) : value B≤oddCap m B.order := by
    rcases decomposition.connected B member with two | connected
    · have crossed := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      rw [show cycleFreeEdgeBound B.order=1 by rw [two];rfl] at crossed
      have over : oddCap m B.order=1 := by rw [two,oddCap,if_pos (by omega)];decide
      exact over.symm ▸ crossed
    exact local_bound lo _ connected (noLocal B)
  have costBounds (B : VertexSubset (8*m+1)) (member : B∈blocks) : 1≤cost B := by
    have h := decomposition.order_ge_two B member
    dsimp [cost]
    omega
  have precise (B : VertexSubset (8*m+1)) (member : B∈blocks) : cost B+1=B.order := by
    have h := decomposition.order_ge_two B member
    dsimp [cost];omega
  have whole : (blocks.map value).sum=G.edgeCount := decomposition.edge_sum.symm
  have room : (blocks.map cost).sum≤8*m := decomposition.vertex_budget
  have existsBig : ∃ B∈blocks,width m≤B.order := by
    by_cases has : ∃ B∈blocks,width m≤B.order
    · exact has
    exfalso
    have packed := packing m lo hi true blocks cost value room (fun B member=>by
      have h : ¬width m≤B.order := fun enough=>has ⟨B,member,enough⟩
      rw [precise B member]
      exact ⟨costBounds B member,by change B.order≤width m-1;omega,values B member⟩)
    rw [whole] at packed
    have limit := monotone m lo hi true ⟨(blocks.map cost).sum,by change _<8*m+1;omega⟩
      ⟨8*m,by change _<8*m+1;omega⟩ room
    change allowance m true (blocks.map cost).sum≤allowance m true (8*m) at limit
    exact Nat.not_lt_of_le dense ((packed.trans limit).trans_lt (targets m lo hi).1)
  obtain ⟨B,member,large⟩ := existsBig
  let other := blocks.erase B
  have apart : (B::other).Perm blocks := (List.perm_cons_erase member).symm
  have costSum := sum_perm (apart.map cost)
  have valueSum := sum_perm (apart.map value)
  simp only [List.map_cons,List.sum_cons] at costSum valueSum
  have otherRoom : (other.map cost).sum≤8*m+1-B.order := by
    have booked := precise B member
    omega
  have lower : 6*m-1≤width m := by unfold width;split <;> omega
  have upper : 8*m+1-B.order≤2*m+2 := by omega
  have leftBound := packing m lo hi false other cost value (otherRoom.trans upper) (fun C memberC=>by
    have actual := List.mem_of_mem_erase memberC
    rw [precise C actual]
    exact ⟨costBounds C actual,C.order_le,values C actual⟩)
  have bUpper := B.order_le
  have numeric := monotone m lo hi false ⟨(other.map cost).sum,by change _<2*m+2+1;omega⟩
    ⟨8*m+1-B.order,by change _<2*m+2+1;omega⟩ otherRoom
  change allowance m false (other.map cost).sum≤allowance m false (8*m+1-B.order) at numeric
  have exterior := Nat.le_trans leftBound numeric
  have exactly := (targets m lo hi).2 ⟨B.order,by omega⟩ large
  change allowance m false (8*m+1-B.order)=OddTightBlocks.cost m B.order at exactly
  have connected := (decomposition.connected B member).resolve_left (by omega)
  exact ⟨B,large,connected,by change G.edgeCount≤value B+OddTightBlocks.cost m B.order;omega,
    to_local (decomposition.outside_attachment _ member)⟩

#print axioms large
end Erdos556External.OddTightBlocks
