module
import all C7TwoColourLongCycle

/-! The sharp short-circumference edge budget at the small orders of
the C7 extremal argument. The certificate checks only block sizes. -/
namespace Erdos556External.C7SmallCircumference

open RamseyC9
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def room (r : Nat) : Nat := 15*(r/5)+Nat.choose (r%5+1) 2

private theorem add_room :
    ∀ a b : Fin 13,a.val+b.val≤12 → room a.val+room b.val≤room (a.val+b.val) := by decide +kernel

private theorem monotone_room :
    ∀ a b : Fin 13,a.val≤b.val → room a.val≤room b.val := by decide +kernel

private theorem small :
    ∀ n : Fin 14,n.val≤6 → Nat.choose n.val 2≤room (n.val-1) := by decide +kernel

private theorem large :
    ∀ n : Fin 14,7≤n.val → max (Nat.choose 3 2+3*(n.val-3))
      (Nat.choose (2*3-1) 2+2*(n.val-2*3+1))≤room (n.val-1) := by decide +kernel

theorem below_seven {n : Nat} (G : Graph n) (fit : n≤13) (absent : ¬G.HasCycleAtLeast 7) :
    G.edgeCount≤room (n-1) := by
  classical
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let actual (B : VertexSubset n) := (G.induced B.vertex).edgeCount
  let tax (B : VertexSubset n) := B.order-1
  have each (B : VertexSubset n) (mem : B∈D.blocks) : actual B≤room (tax B) := by
    let k : Fin 14 := ⟨B.order,by have := B.order_le;omega⟩
    by_cases tiny : B.order≤6
    · have complete := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound)
        (G.induced B.vertex) (List.finRange B.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
      exact complete.trans (small k tiny)
    have connected := (D.connected B mem).resolve_left (by omega)
    have free : ¬(G.induced B.vertex).HasCycleAtLeast 7 := by
      rintro ⟨l,lo,v,inj,step⟩
      exact absent ⟨l,lo,B.vertex∘v,B.injective.comp inj,step⟩
    exact (Erdos556External.KopylovOdd.kopylov_odd (m:=3) (G.induced B.vertex)
      (by decide) (by omega) connected free).trans (large k (by change 7≤B.order;omega))
  have sums (L : List (VertexSubset n)) (subset : ∀ B∈L,B∈D.blocks) :
      (L.map actual).sum≤(L.map (fun B=>room (tax B))).sum := by
    induction L with
    | nil => rfl
    | cons head tail ih =>
      exact Nat.add_le_add (each head (subset head (List.mem_cons_self ..)))
        (ih (fun b hb=>subset b (List.mem_cons_of_mem _ hb)))
  have add (a b : Nat) (fits : a+b≤n-1) : room a+room b≤room (a+b) :=
    add_room ⟨a,by omega⟩ ⟨b,by omega⟩ (by change a+b≤12;omega)
  have pot := (c12BlockFact% Erdos556External.ExteriorBlockReduction.potential_sum)
    D.blocks tax room (n-1) (by decide) add D.vertex_budget
  have budget := D.vertex_budget
  change (D.blocks.map tax).sum≤n-1 at budget
  have finish := monotone_room ⟨(D.blocks.map tax).sum,by omega⟩
    ⟨n-1,by omega⟩ budget
  rw [D.edge_sum]
  exact (sums _ (fun _ h=>h)).trans (pot.trans finish)

#print axioms below_seven
end Erdos556External.C7SmallCircumference
