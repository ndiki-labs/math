module
public meta import Lean.PrivateName
import all C8OrderTwenty

/-! Christian Hissibini, private. The explicit outstanding C8 input
may be restricted to two-connected graphs of order twenty-one to twenty-nine. -/
namespace Erdos556External.C8ConnectedReduction
open Erdos556 RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

macro "c8BlockSumFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamC42BlockSum name.getId))

def ConnectedCoreGoal : Prop :=
  ∀ (n : Nat) (G : Graph n),21≤n → n≤29 → G.IsTwoConnected →
    (∀ v,5≤G.degreeIn (List.finRange n) v) → 4*n+20≤G.edgeCount → ContainsExact G 8

private theorem small_block {n : Nat} (G : Graph n) (small : n≤15)
    (avoid : ¬ContainsExact G 8) : G.edgeCount≤4*(n-1) := by
  by_contra! over
  have arithmetic : ∀ s : Fin 16,s.val*s.val<4*(4*(s.val-1)+1) := by decide +kernel
  have bound := arithmetic ⟨n,by omega⟩
  change n*n<4*(4*(n-1)+1) at bound
  exact avoid (C8StrictQuarterCore.contains_of_dense G over (by omega))

private theorem bounded_sum {T : Type} (xs : List T) (cost edges : T → Nat)
    (budget : (xs.map cost).sum≤28)
    (standard : ∀ x∈xs, edges x≤4*cost x+23)
    (short : ∀ x∈xs, cost x≤14 → edges x≤4*cost x) :
    (xs.map edges).sum≤4*(xs.map cost).sum+23 := by
  have membership_bound : ∀ (ys : List T) (y : T), y∈ys → cost y≤(ys.map cost).sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons x tail ih =>
      intro y hit
      rw [List.mem_cons] at hit
      rcases hit with rfl|hit
      · simp
      have paid := ih y hit
      simp
      omega
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons,List.sum_cons] at budget ⊢
    by_cases small : cost x≤14
    · have first := short x (by simp) small
      have rest := ih (by omega) (fun y hit=>standard y (List.mem_cons_of_mem _ hit))
        (fun y hit bound=>short y (List.mem_cons_of_mem _ hit) bound)
      omega
    have first := standard x (by simp)
    have each (y : T) (hit : y∈tail) : edges y≤4*cost y := by
      have row := membership_bound tail y hit
      exact short y (List.mem_cons_of_mem _ hit) (by omega)
    have rest := (c8BlockSumFact% Erdos556External.TeamC42BlockSum.map_sum_le)
      tail edges (fun y=>4*cost y) each
    rw [(c8BlockSumFact% Erdos556External.TeamC42BlockSum.sum_scale)] at rest
    omega

private theorem dense_block {n : Nat} (G : Graph n) (positive : 1≤n) (room : n≤29)
    (density : 4*n+20≤G.edgeCount) (avoid : ¬ContainsExact G 8) :
    ∃ B : VertexSubset n, (G.induced B.vertex).IsTwoConnected ∧
      4*B.order+20≤(G.induced B.vertex).edgeCount := by
  classical
  obtain ⟨decomposition⟩ := G.exists_blockDecomposition
  have someDense : ∃ B∈decomposition.blocks,4*B.order+20≤(G.induced B.vertex).edgeCount := by
    by_contra! none
    let cost (B : VertexSubset n) := B.order-1
    let edges (B : VertexSubset n) := (G.induced B.vertex).edgeCount
    have budget : (decomposition.blocks.map cost).sum≤n-1 := decomposition.vertex_budget
    have pay := bounded_sum decomposition.blocks cost edges (by omega)
      (fun B hit=> by have limit := none B hit; dsimp only [cost,edges]; omega)
      (fun B _ limit=>small_block (G.induced B.vertex) (by dsimp only [cost] at limit; omega)
        (fun h=>avoid (exact_cycle_of_induced G B.vertex B.injective h)))
    rw [decomposition.edge_sum] at density
    change 4*n+20≤(decomposition.blocks.map edges).sum at density
    omega
  obtain ⟨B,hit,pay⟩ := someDense
  rcases decomposition.connected B hit with small|connected
  · have capped := (G.induced B.vertex).edge_count_le_small_bound (by omega)
    have value : cycleFreeEdgeBound B.order=1 := by rw [small];rfl
    rw [value] at capped
    omega
  exact ⟨B,connected,pay⟩

theorem contains_from_connected (remaining : ConnectedCoreGoal) :
    ∀ n, n≤29 → ∀ G : Graph n,4*n+20≤G.edgeCount → ContainsExact G 8 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n previous =>
    intro roof G density
    classical
    by_cases short : n<20
    · have arithmetic : ∀ s : Fin 20,s.val*s.val<4*(4*s.val+20) := by decide +kernel
      have bound := arithmetic ⟨n,short⟩
      change n*n<4*(4*n+20) at bound
      exact C8StrictQuarterCore.contains_of_dense G (by omega) (by omega)
    by_cases border : n=20
    · subst n
      exact C8OrderTwenty.contains (by omega)
    by_contra avoid
    let all := List.finRange n
    by_cases low : ∃ v,G.degreeIn all v≤4
    · obtain ⟨v,small⟩ := low
      let rest := all.erase v
      have member : v∈all := List.mem_finRange v
      have length : rest.length=n-1 := by
        dsimp only [rest,all]
        rw [List.length_erase_of_mem member,List.length_finRange]
      have sorted : rest.Nodup := (List.nodup_finRange n).erase v
      let label (i : Fin rest.length) : Fin n := rest[i.val]
      have once : Function.Injective label :=
        fun i j same=>Fin.ext (sorted.eq_of_getElem_eq i.isLt j.isLt same)
      have listed : (List.finRange rest.length).map label=rest := by
        apply List.ext_getElem
        · simp
        intro i first last
        simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
      have records : (G.induced label).edgeCount=G.edgeCountIn rest := by
        rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced,listed]
      have deleted := G.edgeCountIn_erase member
      change G.edgeCountIn all=G.edgeCountIn rest+G.degreeIn all v at deleted
      rw [Graph.edgeCountIn_finRange] at deleted
      have nextDensity : 4*rest.length+20≤(G.induced label).edgeCount := by rw [records,length];omega
      exact avoid (exact_cycle_of_induced G label once
        (previous _ (by omega) (by omega) (G.induced label) nextDensity))
    obtain ⟨B,connected,pay⟩ := dense_block G (by omega) roof density avoid
    have size := B.order_le
    by_cases smaller : B.order<n
    · exact avoid (exact_cycle_of_induced G B.vertex B.injective
        (previous _ smaller (by omega) (G.induced B.vertex) pay))
    have full : B.order=n := by omega
    have onto : Function.Surjective B.vertex :=
      ((Fintype.bijective_iff_injective_and_card B.vertex).mpr ⟨B.injective,by simp [full]⟩).2
    have labels : ((List.finRange B.order).map B.vertex).Perm all := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange B.order).map B.injective) (List.nodup_finRange n)).mpr
      intro x
      simp only [List.mem_finRange,iff_true]
      obtain ⟨i,same⟩ := onto x
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,same⟩
    have minimum (v : Fin B.order) : 5≤(G.induced B.vertex).degreeIn (List.finRange B.order) v := by
      have transport := G.degreeIn_induced B.vertex (List.finRange B.order) v
      have counts := labels.countP_eq (fun x=>decide (G.Adj (B.vertex v) x))
      change G.degreeIn ((List.finRange B.order).map B.vertex) (B.vertex v)=
        G.degreeIn all (B.vertex v) at counts
      rw [transport,counts]
      by_contra! small
      exact low ⟨B.vertex v,by omega⟩
    exact avoid (exact_cycle_of_induced G B.vertex B.injective
      (remaining B.order (G.induced B.vertex) (by omega) (by omega) connected minimum pay))

theorem ramsey_of_connected (remaining : ConnectedCoreGoal) : RamseyProperty 8 29 := by
  apply SmallEvenExtremalRamsey.ramsey8
  intro G avoid
  by_contra! rich
  exact avoid (contains_from_connected remaining 29 (by decide) G (by omega))

#print axioms contains_from_connected
#print axioms ramsey_of_connected
end Erdos556External.C8ConnectedReduction
