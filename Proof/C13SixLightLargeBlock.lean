module
import all C13ColourSixMarkedFourToSevenFrontier

/-! Christian Hissibini, private. The block allocation is a bounded
arithmetic certificate. Every block uses its actual induced edges. -/
namespace Erdos556External.C13SixLightLargeBlock

open RamseyC9
open C13ColourBlockFrontier (booleanView relation_view)
open C12ShortCircumference (relation edge_count)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SixThirtyFastArithmetic (fastCap fastCap_exact)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def blockCap (s : Nat) : Nat := if s=12 then 60 else fastCap s

private def table : Array (Array Nat) := #[
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],
    #[0,1,3,4,6,7,9,10,12,13,15,16,18,19,21,22,24,25,27,28,30,31,33,34,36,37,39],
    #[0,1,3,6,7,9,12,13,15,18,19,21,24,25,27,30,31,33,36,37,39,42,43,45,48,49,51],
    #[0,1,3,6,10,11,13,16,20,21,23,26,30,31,33,36,40,41,43,46,50,51,53,56,60,61,63],
    #[0,1,3,6,10,15,16,18,21,25,30,31,33,36,40,45,46,48,51,55,60,61,63,66,70,75,76],
    #[0,1,3,6,10,15,21,22,24,27,31,36,42,43,45,48,52,57,63,64,66,69,73,78,84,85,87],
    #[0,1,3,6,10,15,21,28,29,31,34,38,43,49,56,57,59,62,66,71,77,84,85,87,90,94,99],
    #[0,1,3,6,10,15,21,28,36,37,39,42,46,51,57,64,72,73,75,78,82,87,93,100,108,109,111],
    #[0,1,3,6,10,15,21,28,36,45,46,48,51,55,60,66,73,81,90,91,93,96,100,105,111,118,126],
    #[0,1,3,6,10,15,21,28,36,45,55,56,58,61,65,70,76,83,91,100,110,111,113,116,120,125,131],
    #[0,1,3,6,10,15,21,28,36,45,55,60,61,63,66,70,76,83,91,100,110,115,120,121,123,126,131],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,68,70,73,77,83,91,100,110,115,122,127,134,135,137],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,70,73,77,83,91,100,110,115,122,127,134,136,138],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,73,77,83,91,100,110,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,77,83,91,100,110,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,83,91,100,110,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,91,100,110,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,100,110,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,110,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,111,115,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,111,121,122,127,134,136,139],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,111,121,132,133,135,138,142],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,111,121,132,144,145,147,150],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,111,121,132,144,156,157,159],
    #[0,1,3,6,10,15,21,28,36,45,55,60,67,69,72,76,81,87,94,102,111,121,132,144,156,169,170]
  ]

def budget (limit stock : Nat) : Nat :=
  ((table[limit]?.getD #[])[stock]?.getD 0)

private theorem zero : ∀ b : Fin 27,budget b.val 0=0 := by decide +kernel

private theorem step : ∀ b stock : Fin 27,∀ s : Fin 27,2≤s.val→s.val≤b.val→s.val-1≤stock.val→
    blockCap s.val+budget b.val (stock.val-(s.val-1))≤budget b.val stock.val := by decide +kernel

private theorem pay_blocks (limit stock : Nat) (limitFit : limit≤26) (stockFit : stock≤26)
    (L : List Nat) (shape : ∀ s∈L,2≤s ∧ s≤limit)
    (fit : (L.map (·-1)).sum≤stock) : (L.map blockCap).sum≤budget limit stock := by
  induction L generalizing stock with
  | nil =>
    simp
  | cons front tail ih =>
    obtain ⟨low,high⟩ := shape front (by simp)
    have rest (s : Nat) (mem : s∈tail) : 2≤s ∧ s≤limit :=
      shape s (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons,List.sum_cons] at fit ⊢
    have fitTail : (tail.map (·-1)).sum≤stock-(front-1) := by omega
    have paid := ih _ (by omega) rest fitTail
    have next := step ⟨limit,by omega⟩ ⟨stock,by omega⟩ ⟨front,by omega⟩ low high (show front-1≤stock by omega)
    change blockCap front+budget limit (stock-(front-1))≤budget limit stock at next
    omega

structure Chunk {n : Nat} (G : RamseyC12.Graph n) (L : Finset (Fin n)) where
  order : Nat
  label : Fin order ↪ Fin n
  within : ∀ i,label i∈L
  connected : (relation (G.induced label label.injective)).IsTwoConnected

theorem recruit {n : Nat} (G : RamseyC12.Graph n) (L : Finset (Fin n)) (room : L.card≤27)
    (avoid : ¬G.ContainsCycle 13) (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true)
    (target : Nat) (big : 3≤target) (fit : target≤L.card)
    (dense : budget (target-1) (L.card-1)<G.edgeCountIn L.toList) :
    ∃ B : Chunk G L,target≤B.order := by
  classical
  let F := relation (inducedExterior G L)
  let tag := exteriorEmbedding L
  have fEdges : F.edgeCount=G.edgeCountIn L.toList := (edge_count _).trans ((oldExteriorEdges%) G L)
  obtain ⟨D⟩ := F.exists_blockDecomposition
  by_cases large : ∃ B∈D.blocks,target≤B.order
  · obtain ⟨B,mem,hB⟩ := large
    let e : Fin B.order ↪ Fin L.card := ⟨B.vertex,B.injective⟩
    let lift := e.trans tag
    have connected := (D.connected B mem).resolve_left (by omega)
    have exact : relation (G.induced lift lift.injective)=F.induced B.vertex := rfl
    refine ⟨⟨B.order,lift,fun i=>(L.equivFin.symm (B.vertex i)).property,?_⟩,hB⟩
    rw [exact]
    exact connected
  push Not at large
  let R := D.blocks.map (fun B=>B.order)
  have piece (s : Nat) (h : s∈R) : 2≤s ∧ s≤target-1 := by
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
    exact ⟨D.order_ge_two B hB,by have := large B hB;omega⟩
  have allocation : (R.map (·-1)).sum≤L.card-1 := by simpa only [R,List.map_map,Function.comp_def] using D.vertex_budget
  have paid := pay_blocks (target-1) (L.card-1) (by omega) (by omega) R piece allocation
  have cap (B : VertexSubset L.card) (hB : B∈D.blocks) : (F.induced B.vertex).edgeCount≤blockCap B.order := by
    let Q := booleanView (F.induced B.vertex)
    have eQ : Q.edgeCount=(F.induced B.vertex).edgeCount := by rw [←edge_count,relation_view]
    let e : Fin B.order ↪ Fin L.card := ⟨B.vertex,B.injective⟩
    let lift := e.trans tag
    have graph : relation Q=relation (G.induced lift lift.injective) := by
      rw [relation_view]
      rfl
    have avoidQ : ¬Q.ContainsCycle 13 := by
      rintro ⟨g,gInj,gEdges⟩
      apply avoid
      refine ⟨lift∘g,lift.injective.comp gInj,?_⟩
      intro i j next
      have edge : (relation Q).Adj (g i) (g j) := gEdges i j next
      rw [graph] at edge
      exact edge
    have noSevenQ : ¬∃ f : Fin 7 ↪ Fin B.order,∀ i j,i≠j→Q.adj (f i) (f j)=true := by
      rintro ⟨g,gEdges⟩
      apply noSeven
      refine ⟨g.trans lift,?_⟩
      intro i j ne
      have edge : (relation Q).Adj (g i) (g j) := gEdges i j ne
      rw [graph] at edge
      exact edge
    have roomQ : B.order≤31 := by have := large B hB;omega
    rw [←eQ]
    unfold blockCap
    split
    · rename_i twelve
      rw [←RamseyC12.Graph.edgeCountIn_finRange]
      have set : (Finset.univ : Finset (Fin B.order)).card=12 := by simp [twelve]
      have cost := C13TwelveWithoutSeven.paid Q Finset.univ set noSevenQ
      have order : (List.finRange B.order).Perm (Finset.univ : Finset (Fin B.order)).toList := by
        apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
        simp
      rwa [Q.edgeCountIn_perm order]
    let univ : Finset (Fin B.order) := Finset.univ
    have nV : univ.card=B.order := by simp [univ]
    have cost := C13CliqueSixRemainder.paid Q univ (by omega) avoidQ
    have order : (List.finRange B.order).Perm univ.toList := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
      simp [univ]
    have eq := fastCap_exact ⟨B.order,by omega⟩
    change C13CliqueSixRemainder.cap B.order=fastCap B.order at eq
    rw [nV,eq,←Q.edgeCountIn_perm order,RamseyC12.Graph.edgeCountIn_finRange] at cost
    exact cost
  have all := List.sum_le_sum (fun B inD=>cap B inD)
  change (D.blocks.map (fun B=>(F.induced B.vertex).edgeCount)).sum≤
    (D.blocks.map (fun B=>blockCap B.order)).sum at all
  rw [←D.edge_sum,fEdges] at all
  simp only [R,List.map_map,Function.comp_def] at paid
  exact False.elim ((Nat.not_le_of_lt dense) (all.trans paid))

#print axioms recruit
end Erdos556External.C13SixLightLargeBlock

