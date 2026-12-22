module
import all C13CliqueEightShortBudget

/-! Christian Hissibini, private. Short circumference ceilings used
when there is no five-edge exterior return at a seven-clique. -/
namespace Erdos556External.C13CliqueSevenCircumference

open RamseyC9
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem combine {n : Nat} (G : Graph n) (k weight : Nat)
    (avoid : ¬G.HasCycleAtLeast k) (bridge : 3≤k)
    (small : ∀ q : Fin k,2*(edgePairs q.val).length≤weight*(q.val-1))
    (bound : ∀ {s : Nat} (H : Graph s),k≤s→H.IsTwoConnected→
      ¬H.HasCycleAtLeast k→2*H.edgeCount≤weight*(s-1)) :
    2*G.edgeCount≤weight*(n-1) := by
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (B : VertexSubset n) (mem : B∈blocks.blocks) :
      2*(G.induced B.vertex).edgeCount≤weight*(B.order-1) := by
    by_cases few : B.order < k
    · exact (Nat.mul_le_mul_left 2 List.countP_le_length).trans (small ⟨B.order,few⟩)
    have connected := (blocks.connected B mem).resolve_left (by omega)
    have absent : ¬(G.induced B.vertex).HasCycleAtLeast k := by
      rintro ⟨s,large,f,one,rim⟩
      exact avoid ⟨s,large,B.vertex∘f,B.injective.comp one,rim⟩
    exact bound _ (by omega) connected absent
  have paid := List.sum_le_sum (fun B mem=>each B mem)
  have factor (L : List (VertexSubset n)) (f : VertexSubset n→Nat) (w : Nat) :
      (L.map (fun B=>w*f B)).sum=w*(L.map f).sum := by
    induction L with
    | nil => simp
    | cons B L ih => simp [ih,Nat.mul_add]
  change (blocks.blocks.map (fun B=>2*(G.induced B.vertex).edgeCount)).sum ≤
    (blocks.blocks.map (fun B=>weight*(B.order-1))).sum at paid
  rw [factor,factor,←blocks.edge_sum] at paid
  exact paid.trans (Nat.mul_le_mul_left _ blocks.vertex_budget)

theorem at_eight {n : Nat} (G : Graph n) (avoid : ¬G.HasCycleAtLeast 8) :
    2*G.edgeCount≤7*(n-1) := by
  have small : ∀ q : Fin 8,2*(edgePairs q.val).length≤7*(q.val-1) := by decide +kernel
  apply combine G 8 7 avoid (by decide) small
  intro s H body connected short
  have cap := KopylovEven.kopylov_even (m:=4) H (by decide) body connected short
  have five : Nat.choose 5 2=10 := by decide
  have six : Nat.choose 6 2=15 := by decide
  norm_num [five,six] at cap
  omega

theorem at_nine {n : Nat} (G : Graph n) (avoid : ¬G.HasCycleAtLeast 9) :
    2*G.edgeCount≤8*(n-1) := by
  have small : ∀ q : Fin 9,2*(edgePairs q.val).length≤8*(q.val-1) := by decide +kernel
  apply combine G 9 8 avoid (by decide) small
  intro s H body connected short
  have cap := KopylovOdd.kopylov_odd (m:=4) H (by decide) body connected short
  have four : Nat.choose 4 2=6 := by decide
  have seven : Nat.choose 7 2=21 := by decide
  norm_num [four,seven] at cap
  omega

#print axioms at_eight
#print axioms at_nine
end Erdos556External.C13CliqueSevenCircumference
