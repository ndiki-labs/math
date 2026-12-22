module
import all C13CliqueOmission
import all C13SixThreeDeletionBudget

/-! Christian Hissibini, private. A short circumference must pay
each block on the same vertex budget, with the clique restriction
applied inside every block. -/
namespace Erdos556External.C13SixLightCircumference

open RamseyC9
open C13ColourBlockFrontier (booleanView relation_view)
open C12ShortCircumference (relation edge_count)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def NoSeven {n : Nat} (G : Graph n) : Prop :=
  ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j)

def shortCap (n : Nat) : Nat :=
  max (5*(n-1)+5*((n-1)/11)) (6*(n-1)-13)

def cap (n : Nat) : Nat := max (((n-1)*(n-1))/4+1) (shortCap n)

private theorem sum_add {α : Type*} (L : List α) (f g : α→Nat) :
    (L.map (fun x=>f x+g x)).sum=(L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih];omega

private theorem sum_mul {α : Type*} (L : List α) (f : α→Nat) (c : Nat) :
    (L.map (fun x=>c*f x)).sum=c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih,Nat.mul_add]

private theorem sum_member {α : Type*} (L : List α) (f : α→Nat)
    {x : α} (mem : x∈L) : f x≤(L.map f).sum := by
  induction L with
  | nil => simp at mem
  | cons y L ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|mem
    · omega
    have := ih mem
    omega

private theorem block_small {n : Nat} (G : Graph n) (size : n≤12) (noSeven : NoSeven G) :
    G.edgeCount≤5*(n-1)+(if n=12 then 5 else 0) := by
  classical
  let F := booleanView G
  have real : F.edgeCount=G.edgeCount := by rw [←edge_count,relation_view]
  have noClique : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→F.adj (f i) (f j)=true := by
    rintro ⟨f,clique⟩
    apply noSeven
    refine ⟨f,fun i j diff=>?_⟩
    have edge : (relation F).Adj (f i) (f j) := clique i j diff
    rwa [relation_view] at edge
  have edges := C13CliqueOmission.edge_cap F noClique
  rw [real] at edges
  have table : ∀ n : Fin 13,(RamseyC12.pairs n.val).length-(n.val-6) ≤
      5*(n.val-1)+(if n.val=12 then 5 else 0) := by decide +kernel
  exact edges.trans (table ⟨n,by omega⟩)

theorem short {n : Nat} (G : Graph n) (noSeven : NoSeven G) (noLong : ¬G.HasCycleAtLeast 13) :
    G.edgeCount≤shortCap n := by
  classical
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let cost (B : VertexSubset n) := B.order-1
  let e (B : VertexSubset n) := (G.induced B.vertex).edgeCount
  let cutSmall (B : VertexSubset n) := if B.order=12 then 1 else 0
  let cutLarge (B : VertexSubset n) := if 13≤B.order then 1 else 0
  have sizeBudget : (D.blocks.map cost).sum≤n-1 := D.vertex_budget
  have pieces : (D.blocks.map e).sum=G.edgeCount := D.edge_sum.symm
  have small (B : VertexSubset n) (room : B.order≤12) :
      e B≤5*cost B+5*cutSmall B := by
    have noClique : NoSeven (G.induced B.vertex) := by
      rintro ⟨f,clique⟩
      exact noSeven ⟨f.trans ⟨B.vertex,B.injective⟩,clique⟩
    have dense := block_small (G.induced B.vertex) room noClique
    by_cases size : B.order=12 <;> simpa [e,cost,cutSmall,size] using dense
  have blockPaid (B : VertexSubset n) (mem : B∈D.blocks) : e B+13*cutLarge B≤6*cost B := by
    by_cases size : 13≤B.order
    · have conn := (D.connected B mem).resolve_left (by omega)
      have noSize : ¬(G.induced B.vertex).HasCycleAtLeast 13 := by
        rintro ⟨s,large,w,once,edges⟩
        exact noLong ⟨s,large,B.vertex∘w,B.injective.comp once,edges⟩
      have edges := KopylovOdd.kopylov_odd (m:=6) (G.induced B.vertex) (by decide) size conn noSize
      have six : Nat.choose 6 2=15 := by decide
      have eleven : Nat.choose 11 2=55 := by decide
      norm_num [six,eleven] at edges
      unfold cutLarge cost e
      rw [ite_eq_left size]
      omega
    have cap := small B (by omega)
    by_cases twelve : B.order=12
    · simp [cutSmall,cutLarge,cost,twelve] at cap ⊢
      omega
    have room : B.order-1=cost B := rfl
    simp only [cutLarge,ite_eq_right size,Nat.mul_zero,Nat.add_zero]
    simp [cutSmall,twelve] at cap
    omega
  by_cases large : ∃ B∈D.blocks,13≤B.order
  · obtain ⟨B,mem,size⟩ := large
    have some : 1≤(D.blocks.map cutLarge).sum := by
      have g := sum_member D.blocks cutLarge mem
      simpa [cutLarge,size] using g
    have all := List.sum_le_sum (fun B mem=>blockPaid B mem)
    change (D.blocks.map (fun B=>e B+13*cutLarge B)).sum≤
      (D.blocks.map (fun B=>6*cost B)).sum at all
    rw [sum_add,sum_mul,sum_mul,pieces] at all
    have cap : G.edgeCount≤6*(n-1)-13 := by omega
    exact cap.trans (le_max_right _ _)
  push Not at large
  have all := List.sum_le_sum (fun B mem=>small B (by have := large B mem;omega))
  change (D.blocks.map e).sum≤(D.blocks.map (fun B=>5*cost B+5*cutSmall B)).sum at all
  rw [sum_add,sum_mul,sum_mul,pieces] at all
  have counts (B : VertexSubset n) : 11*cutSmall B≤cost B := by
    by_cases size : B.order=12 <;> simp [cutSmall,cost,size]
  have pay := List.sum_le_sum (l:=D.blocks) (fun B _=>counts B)
  change (D.blocks.map (fun B=>11*cutSmall B)).sum≤(D.blocks.map cost).sum at pay
  rw [sum_mul] at pay
  have num : (D.blocks.map cutSmall).sum≤(n-1)/11 := by omega
  have cap : G.edgeCount≤5*(n-1)+5*((n-1)/11) := by omega
  exact cap.trans (le_max_left _ _)

theorem nonBipartite {n : Nat} (G : RamseyC12.Graph n) (lo : 13≤n) (hi : n≤49)
    (noSeven : NoSeven (relation G)) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) : G.edgeCount≤cap n := by
  by_contra! dense
  have long : (relation G).HasCycleAtLeast 13 := by
    by_contra missing
    have bound := short (relation G) noSeven missing
    rw [edge_count] at bound
    exact (Nat.not_lt_of_ge bound) ((le_max_right _ _).trans_lt dense)
  have left : (n-1)*(n-1)/4+1<G.edgeCount := (le_max_left _ _).trans_lt dense
  have density : (n-1)*(n-1)+4<4*G.edgeCount := by omega
  obtain ⟨k,large,w,distinct,edges⟩ := long
  exact avoid (C13BrandtOutsideDegree.exact C13HamiltonianTarget.exact G lo hi odd density
    ⟨k,large,(C12RimSplice.exact_iff G).mp ⟨w,distinct,edges⟩⟩)

#print axioms nonBipartite
end Erdos556External.C13SixLightCircumference

