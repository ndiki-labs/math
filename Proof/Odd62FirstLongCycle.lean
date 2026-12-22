module
import all Erdos556External.KopylovOdd
import all Erdos556External.InitialHereditaryCore

/-! The circumference half of the exceptional first order. A linear
bound on each block is sufficient at this order. The interpolation
from this long cycle to the required odd length remains separate. -/
namespace Erdos556External.Odd62FirstLongCycle

open RamseyC9 KopylovBudget
set_option autoImplicit false

private theorem two_connected_bound {m p : Nat} (two : 2≤m) (large : 2*m+1≤p)
    (G : Graph p) (connected : G.IsTwoConnected) (avoid : ¬G.HasCycleAtLeast (2*m+1)) :
    G.edgeCount≤m*(p-1) := by
  have kopylov := KopylovOdd.kopylov_odd G two large connected avoid
  rw [show p-2*m+1=p-(2*m-1) by omega] at kopylov
  change G.edgeCount≤max (value p m m) (value p (2*m-1) 2) at kopylov
  apply kopylov.trans
  apply Nat.max_le.mpr
  constructor
  · unfold value
    have c := InitialHereditaryCore.choose_twice m
    have rem : p-m+(m-1)=p-1 := by omega
    have mul := congrArg (m*·) rem
    rw [Nat.mul_add] at mul
    have avail : m*(m-1)≤2*(m*(m-1)) := by omega
    omega
  · unfold value
    have c := InitialHereditaryCore.choose_twice (2*m-1)
    have d : 2*m-1-1=2*(m-1) := by omega
    have rem : p-(2*m-1)+(2*m-2)=p-1 := by omega
    have paid := congrArg (m*·) rem
    rw [Nat.mul_add] at paid
    have twice : 2*(p-(2*m-1))≤m*(p-(2*m-1)) :=
      Nat.mul_le_mul_right _ two
    have stock : (2*m-1)*(m-1)≤m*(2*m-2) := by
      rw [show 2*m-2=2*(m-1) by omega,←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have c' : Nat.choose (2*m-1) 2=(2*m-1)*(m-1) := by
      rw [d,show (2*m-1)*(2*(m-1))=2*((2*m-1)*(m-1)) by ring] at c
      omega
    rw [c']
    omega

theorem edge_count_of_short_circumference {m p : Nat} (two : 2≤m) (G : Graph p)
    (avoid : ¬G.HasCycleAtLeast (2*m+1)) : G.edgeCount≤m*(p-1) := by
  classical
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (b : VertexSubset p) (member : b∈blocks.blocks) :
      (G.induced b.vertex).edgeCount≤m*(b.order-1) := by
    by_cases small : b.order≤2*m
    · have complete := InitialHereditaryCore.complete_bound (G.induced b.vertex) (List.finRange b.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
      have twice := InitialHereditaryCore.choose_twice b.order
      have area := Nat.mul_le_mul_right (b.order-1) small
      rw [Nat.mul_assoc] at area
      omega
    · have connected := (blocks.connected b member).resolve_left (by omega : b.order≠2)
      have noLong : ¬(G.induced b.vertex).HasCycleAtLeast (2*m+1) := by
        rintro ⟨len,large,vertices,distinct,edges⟩
        exact avoid ⟨len,large,b.vertex ∘ vertices,b.injective.comp distinct,edges⟩
      exact two_connected_bound two (by omega) _ connected noLong
  have many : ∀ bs : List (VertexSubset p),
      (∀ b∈bs,(G.induced b.vertex).edgeCount≤m*(b.order-1)) →
      (bs.map fun b=>(G.induced b.vertex).edgeCount).sum≤m*(bs.map fun b=>b.order-1).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      intro bound
      have head := bound b (by simp)
      have tail := ih (fun d h=>bound d (List.mem_cons_of_mem b h))
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  rw [blocks.edge_sum]
  exact (many blocks.blocks each).trans (Nat.mul_le_mul_left _ blocks.vertex_budget)

theorem long_cycle {m : Nat} (lo : 62≤m) (G : Graph (4*m+1))
    (enough : 4*m*m+2≤G.edgeCount) : G.HasCycleAtLeast (2*m+1) := by
  by_contra absent
  have cap := edge_count_of_short_circumference (by omega : 2≤m) G absent
  rw [show 4*m+1-1=4*m by omega,show m*(4*m)=4*m*m by ring] at cap
  omega

#print axioms long_cycle
end Erdos556External.Odd62FirstLongCycle
