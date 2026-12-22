module
public meta import Lean.PrivateName
import all RamseyC9.BlockDecomposition
import all RamseyC9.DegreePeeling
import all Erdos556External.ExteriorLargeBlocks
import Lean

/-! Private selected producer, Christian Hissibini. Alternative to the
end-block extraction in r85 threshold116: recruit a genuine dense
two-connected induced block from the exact accepted C9 block decomposition.
This does not yet recruit prescribed-endpoint paths within that block.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.DenseExteriorBlock26
open RamseyC9
set_option autoImplicit false
macro "exteriorCompleteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorLargeBlocks name.getId))

private theorem sum_scaled {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    (xs.map (fun x=>k*f x)).sum=k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_compare {A : Type} (xs : List A) (f g : A → Nat)
    (bound : ∀ x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head:=bound x (by simp)
    have tail:=ih (fun y member=>bound y (List.mem_cons_of_mem x member))
    simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add head tail

/-- Exact block edge sum and vertex budget produce an actual induced
block; no block witness or two-connected extremal theorem is supplied. -/
theorem recruit_dense_block {n : Nat} (G : Graph n)
    (dense : 25*(n-1)<2*G.edgeCount) :
    ∃ b : VertexSubset n,26≤b.order ∧ (G.induced b.vertex).IsTwoConnected ∧
      25*(b.order-1)<2*(G.induced b.vertex).edgeCount := by
  classical
  obtain ⟨D⟩:=G.exists_blockDecomposition
  have existsDense : ∃ b∈D.blocks,25*(b.order-1)<2*(G.induced b.vertex).edgeCount := by
    by_contra absent
    have each : ∀ b∈D.blocks,2*(G.induced b.vertex).edgeCount≤25*(b.order-1) := by
      intro b member
      by_contra large
      exact absent ⟨b,member,by omega⟩
    have total:=sum_compare D.blocks (fun b=>2*(G.induced b.vertex).edgeCount)
      (fun b=>25*(b.order-1)) each
    rw [sum_scaled,sum_scaled,←D.edge_sum] at total
    have budget:=Nat.mul_le_mul_left 25 D.vertex_budget
    omega
  obtain ⟨b,member,positive⟩:=existsDense
  have lower:=D.order_ge_two b member
  have cap : (G.induced b.vertex).edgeCount≤Nat.choose b.order 2 :=
    (exteriorCompleteFact% Erdos556External.ExteriorLargeBlocks.complete_bound) (G.induced b.vertex)
  have chooseTwice : 2*Nat.choose b.order 2=b.order*(b.order-1) := by
    have base:=(Nat.add_one_mul_choose_eq (b.order-1) 1).symm
    have predecessor : b.order-1+1=b.order := by omega
    simpa only [predecessor,Nat.choose_one_right,Nat.mul_comm] using base
  have doubled:=Nat.mul_le_mul_left 2 cap
  rw [chooseTwice] at doubled
  have size : 26≤b.order := by
    by_contra small
    have product:=Nat.mul_le_mul_right (b.order-1) (show b.order≤25 by omega)
    omega
  have connected : (G.induced b.vertex).IsTwoConnected := by
    rcases D.connected b member with small|connected
    · omega
    · exact connected
  exact ⟨b,size,connected,positive⟩

/-- A nonempty actual minimum-degree25 graph satisfies the strict block
density budget. This is a producer from the graph, not a supplied bound. -/
theorem recruit_from_minimum {n : Nat} (positive : 1≤n) (G : Graph n)
    (minimum : ∀ v,25≤G.degreeIn (List.finRange n) v) :
    ∃ b : VertexSubset n,26≤b.order ∧ (G.induced b.vertex).IsTwoConnected ∧
      25*(b.order-1)<2*(G.induced b.vertex).edgeCount := by
  have sumFloor : ∀ xs : List (Fin n),25*xs.length≤(xs.map (G.degreeIn (List.finRange n))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have atX:=minimum x
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have total:=sumFloor (List.finRange n)
  rw [G.degree_sum] at total
  simp only [List.length_finRange,G.edgeCountIn_finRange] at total
  apply recruit_dense_block G
  omega

#check recruit_from_minimum
#print axioms recruit_from_minimum
end Erdos556External.DenseExteriorBlock26
