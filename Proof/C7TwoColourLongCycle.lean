module
import all C12ShortCircumference
import all Erdos556External.KopylovOdd

/-! A colour with at least half of the edges of K13 contains a cycle
of length at least seven. Use the block budget and the exact Kopylov bound. -/
namespace Erdos556External.C7TwoColourLongCycle

open RamseyC9
set_option autoImplicit false
set_option maxHeartbeats 0

theorem short (G : Graph 13) (avoid : ¬G.HasCycleAtLeast 7) : G.edgeCount≤36 := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let cost (B : VertexSubset 13) := B.order-1
  let actual (B : VertexSubset 13) := (G.induced B.vertex).edgeCount
  have pay (B : VertexSubset 13) (mem : B∈D.blocks) : actual B≤3*cost B := by
    by_cases small : B.order≤6
    · have dense := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound)
        (G.induced B.vertex) (List.finRange B.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at dense
      have numeric : ∀ k : Fin 7,Nat.choose k.val 2≤3*(k.val-1) := by decide +kernel
      exact dense.trans (numeric ⟨B.order,by omega⟩)
    have two := (D.connected B mem).resolve_left (by omega)
    have free : ¬(G.induced B.vertex).HasCycleAtLeast 7 := by
      rintro ⟨l,lo,v,inj,step⟩
      exact avoid ⟨l,lo,B.vertex∘v,B.injective.comp inj,step⟩
    have cap := Erdos556External.KopylovOdd.kopylov_odd (m:=3) (G.induced B.vertex)
      (by decide) (by omega) two free
    have numeric (n : Nat) (lo : 7≤n) :
        max (Nat.choose 3 2+3*(n-3)) (Nat.choose (2*3-1) 2+2*(n-2*3+1))≤3*(n-1) := by
      rw [show Nat.choose 3 2=3 by decide,show Nat.choose (2*3-1) 2=10 by decide]
      exact max_le (by omega) (by omega)
    exact cap.trans (numeric B.order (by omega))
  have sum_le (L : List (VertexSubset 13)) (sub : ∀ B∈L,B∈D.blocks) :
      (L.map actual).sum ≤ (L.map (fun B=>3*cost B)).sum := by
    induction L with
    | nil => rfl
    | cons head tail ih =>
      have one := pay head (sub _ (List.mem_cons_self ..))
      have others := ih (fun v hv=>sub v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons,List.sum_cons]
      omega
  have total := sum_le D.blocks (fun _ h=>h)
  rw [←D.edge_sum] at total
  have sum_mul : ∀ L : List (VertexSubset 13),
      (L.map (fun B=>3*cost B)).sum=3*(L.map cost).sum := by
    intro L
    induction L with
    | nil => simp
    | cons head rest ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  rw [sum_mul] at total
  have budget := D.vertex_budget
  change (D.blocks.map cost).sum≤12 at budget
  omega

def graph (c : Fin 13→Fin 13→Bool) (sym : ∀ x y,c x y=c y x) (b : Bool) : Graph 13 where
  Adj x y := x≠y ∧ c x y=b
  symmetric := fun ⟨ne,h⟩=>⟨ne.symm,(sym _ _).symm.trans h⟩
  loopless := fun _ h=>h.1 rfl

theorem recruited (c : Fin 13→Fin 13→Bool) (sym : ∀ x y,c x y=c y x) :
    ∃ b,(graph c sym b).HasCycleAtLeast 7 := by
  classical
  by_contra! absence
  have a := short (graph c sym false) (absence false)
  have b := short (graph c sym true) (absence true)
  change (edgePairs 13).countP (fun e=>decide ((graph c sym false).Adj e.1 e.2))≤36 at a
  change (edgePairs 13).countP (fun e=>decide ((graph c sym true).Adj e.1 e.2))≤36 at b
  have sum (xs : List (Fin 13 × Fin 13)) (distinct : ∀ q∈xs,q.1≠q.2) :
      xs.countP (fun e=>decide ((graph c sym false).Adj e.1 e.2))+
      xs.countP (fun e=>decide ((graph c sym true).Adj e.1 e.2))=xs.length := by
    induction xs with
    | nil => rfl
    | cons q tail ih =>
      have ne := distinct q (by simp)
      have tailCount := ih (fun v hv=>distinct v (List.mem_cons_of_mem _ hv))
      have aFalse : (graph c sym false).Adj q.1 q.2 ↔ c q.1 q.2=false :=
        ⟨And.right,fun h=>⟨ne,h⟩⟩
      have aTrue : (graph c sym true).Adj q.1 q.2 ↔ c q.1 q.2=true :=
        ⟨And.right,fun h=>⟨ne,h⟩⟩
      rw [List.countP_cons,List.countP_cons,List.length_cons]
      cases h : c q.1 q.2
      · have f := aFalse.mpr h
        have t : ¬(graph c sym true).Adj q.1 q.2 := fun proof=>by have := aTrue.mp proof; simp_all
        simp only [f,t,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
        omega
      · have t := aTrue.mpr h
        have f : ¬(graph c sym false).Adj q.1 q.2 := fun proof=>by have := aFalse.mp proof; simp_all
        simp only [f,t,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
        omega
  have contradiction := sum (edgePairs 13) (fun _ h eq=>Fin.ne_of_lt (edgePairs_lt_of_mem h) eq)
  rw [show (edgePairs 13).length=78 by decide] at contradiction
  omega

#print axioms recruited
end Erdos556External.C7TwoColourLongCycle
