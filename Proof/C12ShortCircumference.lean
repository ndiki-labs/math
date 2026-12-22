module
public meta import Lean.PrivateName
import all Erdos556External.WoodallEven
import all RamseyC12.Bounds

/-! Christian Hissibini, private. The exact circumference ceiling
through order 45 from true blocks and even Kopylov at length twelve. -/
namespace Erdos556External.C12ShortCircumference

open RamseyC9 ExteriorPotential KopylovBudget
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "c12BlockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorBlockReduction name.getId))

def room (t : Nat) : Nat := (t/10)*55+triangle (t%10)

private theorem add_room :
    ∀ a b : Fin 45,a.val+b.val ≤ 44 → room a.val+room b.val ≤ room (a.val+b.val) := by decide +kernel

private theorem monotone_room :
    ∀ a b : Fin 45,a.val ≤ b.val → room a.val ≤ room b.val := by decide +kernel

private theorem test_small :
    ∀ q : Fin 46,1 ≤ q.val → q.val ≤ 11 → Nat.choose q.val 2 ≤ room (q.val-1) := by decide +kernel

private theorem test_long :
    ∀ q : Fin 46,12 ≤ q.val → max (value q.val 7 5) (value q.val 10 2) ≤ room (q.val-1) := by decide +kernel

private theorem exact_room :
    ∀ q : Fin 46,1 ≤ q.val → room (q.val-1)=RamseyC12.shortCap q.val := by decide +kernel

theorem bound {n : Nat} (G : RamseyC9.Graph n) (top : n ≤ 45) (avoid : ¬G.HasCycleAtLeast 12) :
    G.edgeCount ≤ RamseyC12.shortCap n := by
  classical
  by_cases empty : n=0
  · subst n
    simp [RamseyC9.Graph.edgeCount,RamseyC12.shortCap]
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (b : VertexSubset n) (member : b∈blocks.blocks) :
      (G.induced b.vertex).edgeCount ≤ room (b.order-1) := by
    let q : Fin 46 := ⟨b.order,by have h:=b.order_le;omega⟩
    by_cases tiny : b.order ≤ 11
    · have complete := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound)
        (G.induced b.vertex) (List.finRange b.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
      have positive := blocks.order_ge_two b member
      exact complete.trans (test_small q (by dsimp [q];omega) tiny)
    have connected : (G.induced b.vertex).IsTwoConnected :=
      (blocks.connected b member).resolve_left (by omega)
    have noLong : ¬(G.induced b.vertex).HasCycleAtLeast 12 := by
      rintro ⟨len,lower,vertices,distinct,edges⟩
      exact avoid ⟨len,lower,b.vertex ∘ vertices,b.injective.comp distinct,edges⟩
    have hinge := KopylovEven.kopylov_even (m:=6) (G.induced b.vertex)
      (by decide) (by omega) connected noLong
    have translate1 : b.order-6-1=b.order-7 := by omega
    have translate2 : b.order-2*6+2=b.order-10 := by omega
    rw [translate1,translate2] at hinge
    exact hinge.trans (test_long q (by dsimp [q];omega))
  have sums : ∀ xs : List (VertexSubset n),
      (∀ b∈xs,(G.induced b.vertex).edgeCount ≤ room (b.order-1)) →
      (xs.map (fun b=>(G.induced b.vertex).edgeCount)).sum ≤ (xs.map (fun b=>room (b.order-1))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons b bs ih =>
      intro bounds
      have head:=bounds b (by simp)
      have tail:=ih (fun a ha=>bounds a (List.mem_cons_of_mem b ha))
      simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add head tail
  have add (a b : Nat) (fit : a+b ≤ n-1) : room a+room b ≤ room (a+b) :=
    add_room ⟨a,by omega⟩ ⟨b,by omega⟩ (by change a+b ≤ 44;omega)
  have counted := (c12BlockFact% Erdos556External.ExteriorBlockReduction.potential_sum)
    blocks.blocks (fun b : VertexSubset n=>b.order-1) room (n-1) (by decide) add blocks.vertex_budget
  have finish := monotone_room ⟨(blocks.blocks.map fun b=>b.order-1).sum,by have h:=blocks.vertex_budget;omega⟩
    ⟨n-1,by omega⟩ blocks.vertex_budget
  rw [blocks.edge_sum,←exact_room ⟨n,by omega⟩ (by change 1 ≤ n;omega)]
  exact (sums blocks.blocks each).trans (counted.trans finish)

def relation {n : Nat} (H : RamseyC12.Graph n) : RamseyC9.Graph n where
  Adj x y := H.adj x y = true
  symmetric := fun {x y} h => (H.symm y x).trans h
  loopless x := by simp [H.loopless]

theorem edge_count {n : Nat} (H : RamseyC12.Graph n) : (relation H).edgeCount = H.edgeCount := by
  classical
  unfold RamseyC9.Graph.edgeCount RamseyC12.Graph.edgeCount
  rw [List.countP_eq_length_filter]
  have tested : (fun e : Fin n × Fin n => decide ((relation H).Adj e.1 e.2)) =
      fun e => H.adj e.1 e.2 := by
    funext e
    cases h : H.adj e.1 e.2 <;> simp [relation,h]
  rw [tested]
  rfl

theorem physical {n : Nat} (H : RamseyC12.Graph n) (upper : n ≤ 45)
    (avoid : ¬(relation H).HasCycleAtLeast 12) : H.edgeCount ≤ RamseyC12.shortCap n :=
  (edge_count H) ▸ bound (relation H) upper avoid

set_option pp.fullNames true in
#check @physical
#print axioms physical

end Erdos556External.C12ShortCircumference
