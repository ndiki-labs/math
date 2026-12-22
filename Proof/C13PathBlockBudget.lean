module
public meta import Lean.PrivateName
import all C13DenseColourExact
import all C13PathBlockDecomposition

/-! Christian Hissibini, private. Keep membership of the recruited
block in the original block decomposition, which gives the outside
attachment bound on that same physical block. -/
namespace Erdos556External.C13PathBlockBudget

open RamseyC9 ExteriorBlockReduction C13BlockBudget
set_option autoImplicit false
set_option maxHeartbeats 0

macro "blockBudgetFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BlockBudget name.getId))

private theorem recruit (G : Graph 49) (decomposition : G.BlockDecomposition) (dense : 392≤G.edgeCount) (avoid : ¬ContainsExact G 13)
    (localBound : ∀ s≤49,∀ H : Graph s,H.IsTwoConnected →
      ¬ContainsExact H 13 → H.edgeCount≤oddCap s) :
    ∃ B : VertexSubset 49,B∈decomposition.blocks ∧ 36≤B.order ∧ (G.induced B.vertex).IsTwoConnected ∧
      ¬ContainsExact (G.induced B.vertex) 13 ∧ target B.order≤(G.induced B.vertex).edgeCount := by
  classical
  let cost (B : VertexSubset 49) := B.order-1
  let value (B : VertexSubset 49) := (G.induced B.vertex).edgeCount
  let blocks := decomposition.blocks
  have noLocal (B : VertexSubset 49) : ¬ContainsExact (G.induced B.vertex) 13 :=
    fun cycle=>avoid (exact_cycle_of_induced G B.vertex B.injective cycle)
  have values (B : VertexSubset 49) (member : B∈blocks) : value B≤oddCap B.order := by
    rcases decomposition.connected B member with two | connected
    · have crossed := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      rw [show cycleFreeEdgeBound B.order=1 by rw [two];rfl] at crossed
      have over : oddCap B.order=1 := by rw [two];decide
      exact over.symm ▸ crossed
    exact localBound B.order B.order_le _ connected (noLocal B)
  have costBounds (B : VertexSubset 49) (member : B∈blocks) : 1≤cost B := by
    have h := decomposition.order_ge_two B member
    dsimp [cost]
    omega
  have precise (B : VertexSubset 49) (member : B∈blocks) : cost B+1=B.order := by
    have h := decomposition.order_ge_two B member
    dsimp [cost];omega
  have whole : (blocks.map value).sum=G.edgeCount := decomposition.edge_sum.symm
  have room : (blocks.map cost).sum≤48 := decomposition.vertex_budget
  have existsBig : ∃ B∈blocks,36≤B.order := by
    by_cases has : ∃ B∈blocks,36≤B.order
    · exact has
    exfalso
    have packed := (blockBudgetFact% Erdos556External.C13BlockBudget.packing) 35 (Or.inl rfl) blocks cost value room (fun B member=>by
      have h : ¬36≤B.order := fun enough=>has ⟨B,member,enough⟩
      rw [precise B member]
      exact ⟨costBounds B member,by omega,values B member⟩)
    rw [whole] at packed
    have limit := (blockBudgetFact% Erdos556External.C13BlockBudget.monotone35) ⟨(blocks.map cost).sum,by omega⟩ ⟨48,by decide⟩ room
    change allowance 35 (blocks.map cost).sum≤allowance 35 48 at limit
    rw [(blockBudgetFact% Erdos556External.C13BlockBudget.full35)] at limit
    omega
  obtain ⟨B,member,large⟩ := existsBig
  let other := blocks.erase B
  have apart : (B::other).Perm blocks := (List.perm_cons_erase member).symm
  have costSum := (blockBudgetFact% Erdos556External.C13BlockBudget.sum_perm) (apart.map cost)
  have valueSum := (blockBudgetFact% Erdos556External.C13BlockBudget.sum_perm) (apart.map value)
  simp only [List.map_cons,List.sum_cons] at costSum valueSum
  have otherRoom : (other.map cost).sum≤49-B.order := by
    have booked := precise B member
    omega
  have leftBound := (blockBudgetFact% Erdos556External.C13BlockBudget.packing) 49 (Or.inr rfl) other cost value (by omega) (fun C memberC=>by
    have actual := List.mem_of_mem_erase memberC
    rw [precise C actual]
    exact ⟨costBounds C actual,C.order_le,values C actual⟩)
  have bUpper := B.order_le
  have numeric := (blockBudgetFact% Erdos556External.C13BlockBudget.monotone49) ⟨(other.map cost).sum,by omega⟩ ⟨49-B.order,by omega⟩ otherRoom
  change allowance 49 (other.map cost).sum≤allowance 49 (49-B.order) at numeric
  have exterior := Nat.le_trans leftBound numeric
  have exactly := (blockBudgetFact% Erdos556External.C13BlockBudget.targets) ⟨B.order,by omega⟩ large
  change 392-allowance 49 (49-B.order)=target B.order at exactly
  have connected := (decomposition.connected B member).resolve_left (by omega)
  exact ⟨B,member,large,connected,noLocal B,by change target B.order≤value B;omega⟩


theorem of_colouring (colour : Erdos556.EdgeColouring 49)
    (symm : ∀ u v,colour u v=colour v u) (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ c : Fin 3,
      let H := colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : VertexSubset 49,B∈D.decomposition.blocks ∧ 36≤B.order ∧
      (H.induced B.vertex).IsTwoConnected ∧ ¬ContainsExact (H.induced B.vertex) 13 ∧
      target B.order≤(H.induced B.vertex).edgeCount := by
  obtain ⟨c,dense⟩ := C13DenseColour.dense_colour colour symm
  have free : ¬ContainsExact (colourGraph colour symm c) 13 := by
    rintro ⟨f,once,links⟩
    exact avoid ⟨f,once,c,fun i=>(links i).2⟩
  obtain ⟨D⟩ := C13PathBlockDecomposition.exists_blocks (colourGraph colour symm c)
  exact ⟨c,D,recruit _ D.decomposition dense free C13DenseColourExact.local_bound⟩

#print axioms of_colouring
end Erdos556External.C13PathBlockBudget
