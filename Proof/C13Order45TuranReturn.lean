module
public meta import Lean.PrivateName
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import all C13Order44CrownLedger
import all C13StabilityOnColourBlocks

/-! Christian Hissibini, private. The ten-vertex equality case of
the triangle budget supplies a seven-edge path at prescribed ends. -/
namespace Erdos556External.C13Order45TuranReturn

open C13PathsOnDisjointSets RamseyC12
open C12ShortCircumference (relation edge_count)
open C12CliqueExteriorPaths (attachments distinct_labels)
open C13StabilityOnColourBlocks (actual)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def witnesses : Array (Array (Array Nat)) := #[
  #[#[0, 0, 0, 0, 0, 0, 0, 0],#[0, 2, 3, 4, 5, 6, 8, 1],#[0, 1, 3, 4, 5, 6, 7, 2],#[0, 1, 2, 4, 5, 6, 7, 3],#[0, 1, 2, 3, 5, 6, 8, 4],#[0, 1, 2, 3, 4, 6, 7, 5],#[0, 1, 2, 3, 4, 5, 7, 6],#[0, 1, 2, 3, 4, 5, 6, 7],#[0, 1, 2, 3, 4, 5, 6, 8],#[0, 1, 2, 3, 4, 5, 7, 9]],
  #[#[1, 2, 3, 4, 5, 6, 7, 0],#[0, 0, 0, 0, 0, 0, 0, 0],#[1, 0, 4, 3, 5, 6, 7, 2],#[1, 0, 2, 4, 5, 6, 7, 3],#[1, 0, 2, 3, 5, 6, 8, 4],#[1, 0, 2, 3, 4, 6, 7, 5],#[1, 0, 2, 3, 4, 5, 7, 6],#[1, 0, 2, 3, 4, 5, 6, 7],#[1, 0, 2, 3, 4, 5, 6, 8],#[1, 0, 2, 3, 4, 5, 7, 9]],
  #[#[2, 1, 3, 4, 5, 6, 7, 0],#[2, 0, 4, 3, 5, 6, 8, 1],#[0, 0, 0, 0, 0, 0, 0, 0],#[2, 0, 1, 5, 4, 6, 7, 3],#[2, 0, 1, 3, 5, 6, 8, 4],#[2, 0, 1, 3, 4, 6, 7, 5],#[2, 0, 1, 3, 4, 5, 7, 6],#[2, 0, 1, 3, 4, 5, 6, 7],#[2, 0, 1, 3, 4, 5, 6, 8],#[2, 0, 1, 3, 4, 5, 7, 9]],
  #[#[3, 1, 2, 4, 5, 6, 7, 0],#[3, 2, 0, 4, 5, 6, 8, 1],#[3, 1, 0, 4, 5, 6, 7, 2],#[0, 0, 0, 0, 0, 0, 0, 0],#[3, 1, 0, 2, 6, 5, 9, 4],#[3, 1, 0, 2, 4, 6, 7, 5],#[3, 1, 0, 2, 4, 5, 7, 6],#[3, 1, 0, 2, 4, 5, 6, 7],#[3, 1, 0, 2, 4, 5, 6, 8],#[3, 1, 0, 2, 4, 5, 7, 9]],
  #[#[4, 2, 1, 3, 5, 6, 7, 0],#[4, 0, 2, 3, 5, 6, 8, 1],#[4, 0, 1, 3, 5, 6, 7, 2],#[4, 0, 1, 2, 6, 5, 7, 3],#[0, 0, 0, 0, 0, 0, 0, 0],#[4, 0, 1, 2, 3, 7, 6, 5],#[4, 0, 1, 2, 3, 5, 7, 6],#[4, 0, 1, 2, 3, 5, 6, 7],#[4, 0, 1, 2, 3, 5, 6, 8],#[4, 0, 1, 2, 3, 5, 7, 9]],
  #[#[5, 1, 2, 3, 4, 6, 7, 0],#[5, 0, 2, 3, 4, 6, 8, 1],#[5, 0, 1, 3, 4, 6, 7, 2],#[5, 0, 1, 2, 4, 6, 7, 3],#[5, 0, 1, 2, 3, 7, 6, 4],#[0, 0, 0, 0, 0, 0, 0, 0],#[5, 0, 1, 2, 3, 4, 8, 6],#[5, 0, 1, 2, 3, 4, 6, 7],#[5, 0, 1, 2, 3, 4, 6, 8],#[5, 0, 1, 2, 3, 4, 8, 9]],
  #[#[6, 1, 2, 3, 4, 5, 7, 0],#[6, 2, 0, 4, 3, 5, 9, 1],#[6, 1, 0, 4, 3, 5, 7, 2],#[6, 1, 0, 2, 4, 5, 7, 3],#[6, 1, 0, 2, 3, 5, 9, 4],#[6, 1, 0, 2, 3, 4, 9, 5],#[0, 0, 0, 0, 0, 0, 0, 0],#[6, 1, 0, 2, 3, 4, 5, 7],#[6, 1, 0, 2, 3, 4, 9, 8],#[6, 1, 0, 2, 3, 4, 5, 9]],
  #[#[7, 2, 1, 3, 4, 6, 5, 0],#[7, 0, 2, 3, 4, 5, 6, 1],#[7, 0, 1, 3, 4, 5, 6, 2],#[7, 0, 1, 2, 4, 6, 5, 3],#[7, 0, 1, 2, 3, 5, 6, 4],#[7, 0, 1, 2, 3, 4, 6, 5],#[7, 0, 1, 2, 3, 4, 5, 6],#[0, 0, 0, 0, 0, 0, 0, 0],#[7, 0, 1, 2, 3, 4, 6, 8],#[7, 0, 1, 2, 3, 4, 5, 9]],
  #[#[8, 1, 2, 3, 4, 5, 7, 0],#[8, 0, 2, 3, 4, 5, 6, 1],#[8, 0, 1, 3, 4, 5, 6, 2],#[8, 0, 1, 2, 4, 5, 7, 3],#[8, 0, 1, 2, 3, 5, 6, 4],#[8, 0, 1, 2, 3, 4, 6, 5],#[8, 0, 1, 2, 3, 4, 5, 6],#[8, 0, 1, 2, 3, 4, 5, 7],#[0, 0, 0, 0, 0, 0, 0, 0],#[8, 0, 1, 2, 3, 4, 5, 9]],
  #[#[9, 1, 2, 3, 4, 5, 7, 0],#[9, 2, 0, 4, 3, 5, 6, 1],#[9, 1, 0, 4, 3, 5, 6, 2],#[9, 1, 0, 2, 4, 5, 7, 3],#[9, 1, 0, 2, 3, 5, 6, 4],#[9, 1, 0, 2, 3, 4, 6, 5],#[9, 1, 0, 2, 3, 4, 5, 6],#[9, 1, 0, 2, 3, 4, 5, 7],#[9, 1, 0, 2, 3, 4, 6, 8],#[0, 0, 0, 0, 0, 0, 0, 0]]
]

private def witness (x y : Fin 10) (i : Fin 8) : Fin 10 :=
  ⟨((witnesses[x.val]?.getD #[])[y.val]?.getD #[])[i.val]?.getD 0 % 10, Nat.mod_lt _ (by decide)⟩

private theorem verified : ∀ x y : Fin 10, x≠y →
    witness x y 0=x ∧ witness x y (Fin.last 7)=y ∧
    (∀ i j : Fin 8,witness x y i=witness x y j→i=j) ∧
    (∀ i : Fin 7, (witness x y i.castSucc).val%3≠(witness x y i.succ).val%3) := by
  decide +kernel

theorem seven (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (noFour : H.CliqueFree 4) (many : 33≤H.edgeFinset.card) (x y : Fin 10) (ne : x≠y) :
    ∃ f : Fin 8→Fin 10, Function.Injective f ∧ f 0=x ∧ f (Fin.last 7)=y ∧
      ∀ i : Fin 7,H.Adj (f i.castSucc) (f i.succ) := by
  have upper (F : SimpleGraph (Fin 10)) [DecidableRel F.Adj] (cf : F.CliqueFree 4) :
      F.edgeFinset.card≤33 := by
    have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=3) cf
    simpa [SimpleGraph.turanNumber_three] using h
  have extremal : H.IsTuranMaximal 3 := ⟨noFour,fun F _ cf=>(upper F cf).trans many⟩
  obtain ⟨iso⟩ := extremal.nonempty_iso_turanGraph
  obtain ⟨first,last,once,edges⟩ := verified (iso x) (iso y) (fun eq=>ne (iso.injective eq))
  let f (i : Fin 8) : Fin 10 := iso.symm (witness (iso x) (iso y) i)
  refine ⟨f,iso.symm.injective.comp once,?_,?_,?_⟩
  · simp [f,first]
  · change iso.symm (witness (iso x) (iso y) (Fin.last 7))=y
    rw [last]
    exact iso.symm_apply_apply _
  intro i
  apply iso.symm.map_rel_iff.mpr
  exact edges i

macro "priorTuran%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

theorem inducedCap {n r : Nat} (G : Graph n) (S : Finset (Fin n))
    (avoid : ¬∃ K : Fin (r+1) ↪ Fin n,∀ i j,i≠j→G.adj (K i) (K j)=true) :
    G.edgeCountIn S.toList ≤ SimpleGraph.turanNumber S.card r := by
  classical
  let E := C13SixNearCutBudget.exteriorEmbedding S
  let J := relation (C13SixNearCutBudget.inducedExterior G S)
  let H := actual J
  have noClique : H.CliqueFree (r+1) := by
    rw [SimpleGraph.cliqueFree_iff_isEmpty_copy_top_fin]
    refine ⟨fun f=>avoid ?_⟩
    exact ⟨⟨E∘f,E.injective.comp f.injective⟩,fun i j ne=>f.toHom.map_adj ne⟩
  have actualCount := (priorTuran% C13StabilityOnColourBlocks Erdos556External.C13StabilityOnColourBlocks.density) J
  change H.edgeSet.ncard=J.edgeCount at actualCount
  have actualEdges : H.edgeFinset.card=G.edgeCountIn S.toList := by
    rw [show H.edgeFinset.card=H.edgeSet.ncard from (Set.ncard_eq_toFinset_card' _).symm,
      actualCount,show J.edgeCount=(C13SixNearCutBudget.inducedExterior G S).edgeCount from edge_count _,
      (oldExteriorEdges%) G S]
  have bound := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=r) noClique
  rwa [Fintype.card_fin,actualEdges] at bound

theorem live {n : Nat} (G : Graph n) (F : Fin 10 ↪ Fin n)
    (noFour : ¬∃ K : Fin 4 ↪ Fin n,∀ i j,i≠j→G.adj (K i) (K j)=true)
    (count : 33≤(G.induced F F.injective).edgeCount)
    (x y : Fin 10) (ne : x≠y) :
    Nonempty (On (relation G) 7 (F x) (F y) (Set.range F)) := by
  classical
  let J := relation (G.induced F F.injective)
  let H := actual J
  have noClique : H.CliqueFree 4 := by
    rw [SimpleGraph.cliqueFree_iff_isEmpty_copy_top_fin]
    refine ⟨fun f=>noFour ?_⟩
    refine ⟨⟨F∘f,F.injective.comp f.injective⟩,?_⟩
    intro i j different
    exact f.toHom.map_adj different
  have actualCount := (priorTuran% C13StabilityOnColourBlocks Erdos556External.C13StabilityOnColourBlocks.density) J
  have card : 33≤H.edgeFinset.card := by
    change H.edgeSet.ncard=J.edgeCount at actualCount
    rw [show H.edgeFinset.card=H.edgeSet.ncard from (Set.ncard_eq_toFinset_card' _).symm,
      actualCount,show J.edgeCount=(G.induced F F.injective).edgeCount from edge_count _]
    exact count
  obtain ⟨f,once,first,last,edges⟩ := seven H noClique card x y ne
  exact ⟨⟨F∘f,F.injective.comp once,congrArg F first,congrArg F last,edges⟩,fun i=>⟨f i,rfl⟩⟩

theorem disjointEdges {n : Nat} (G : Graph n) (M L : Finset (Fin n))
    (many : M.card+L.card<directed G M L) :
    ∃ u∈M,∃ v∈M,∃ x∈L,∃ y∈L,
      u≠v ∧ x≠y ∧ (relation G).Adj u x ∧ (relation G).Adj v y := by
  classical
  rw [directed_rows] at many
  have exists_edge : ∃ u∈M,∃ x∈L,(relation G).Adj u x := by
    by_contra! empty
    have zero : (∑ u∈M,(row G L u).card)=0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨xL,near⟩ := Finset.mem_filter.mp hx
      exact empty u hu x xL near
    omega
  obtain ⟨u,hu,x,hx,edge⟩ := exists_edge
  have second : ∃ v∈M.erase u,∃ y∈L.erase x,(relation G).Adj v y := by
    by_contra! empty
    have each (v : Fin n) (hv : v∈M.erase u) : (row G L v).card≤1 := by
      apply Finset.card_le_one.mpr
      intro z hz w hw
      have all {r : Fin n} (hr : r∈row G L v) : r=x := by
        obtain ⟨atL,near⟩ := Finset.mem_filter.mp hr
        by_contra different
        exact empty v hv r (Finset.mem_erase.mpr ⟨different,atL⟩) near
      exact (all hz).trans (all hw).symm
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
    have restore := Finset.sum_erase_add M (fun v=>(row G L v).card) hu
    have hSize : (M.erase u).card≤M.card := Finset.card_le_card (Finset.erase_subset _ _)
    have rowSize : (row G L u).card≤L.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  obtain ⟨v,hv,y,hy,last⟩ := second
  exact ⟨u,hu,v,Finset.mem_of_mem_erase hv,x,hx,y,Finset.mem_of_mem_erase hy,
    (Finset.mem_erase.mp hv).1.symm,(Finset.mem_erase.mp hy).1.symm,edge,last⟩

theorem markedReturn {n : Nat} (G : Graph n) (K : Fin 3 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (K i) (K j)=true)
    (F : Fin 10 ↪ Fin n) (mark : Finset (Fin n))
    (away : Disjoint (Set.range F) (Set.range K))
    (fresh : ∀ z∈mark,z∉Set.range F ∧ z∉Set.range K)
    (anchors : ∀ z∈mark,2≤(attachments G K z).card)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true)
    (count : 33≤(G.induced F F.injective).edgeCount)
    (many : mark.card+10<directed G mark (Finset.univ.map F)) :
    G.ContainsCycle 13 := by
  classical
  let L := Finset.univ.map F
  have hi : L.card=10 := by simp [L]
  obtain ⟨u,hu,v,hv,r,hr,s,hs,uv,rs,lead,tail⟩ :=
    disjointEdges G mark L (by rw [hi];exact many)
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hr
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨P⟩ := live G F noFour count x y (fun eq=>rs (congrArg F eq))
  let S := insert u L
  have uS : u∈S := Finset.mem_insert_self _ _
  have fit (i : Fin 8) : P.path.vertex i∈S := by
    obtain ⟨j,hj⟩ := P.contained i
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
  let Q : On (relation G) 7 (F y) (F x) (↑S : Set (Fin n)) :=
    ⟨P.path.reverse,fun i=>fit (Fin.rev i)⟩
  have uFresh (i : Fin 8) : Q.path.vertex i≠u := by
    intro eq
    change P.path.vertex (Fin.rev i)=u at eq
    exact (fresh u hu).1 (eq ▸ P.contained (Fin.rev i))
  let R := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.onSet)
    S Q uFresh uS ((relation G).symmetric lead)
  let R' : On (relation G) 8 u (F y) (↑(insert v S) : Set (Fin n)) :=
    ⟨R.path.reverse,fun i=>Finset.mem_insert_of_mem (R.contained (Fin.rev i))⟩
  have clean (i : Fin 9) : R'.path.vertex i≠v := by
    have here : R'.path.vertex i∈S := R.contained (Fin.rev i)
    intro eq
    rcases Finset.mem_insert.mp (eq ▸ here) with same|hit
    · exact uv same.symm
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hit
    exact (fresh v hv).1 ⟨j,hj⟩
  let P' := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.onSet)
    (insert v S) R' clean (Finset.mem_insert_self _ _) ((relation G).symmetric tail)
  obtain ⟨a,b,ab,first,last⟩ := distinct_labels (anchors u hu) (show 0<(attachments G K v).card from
    (by have := anchors v hv;omega))
  apply C13CliqueRestrictedEar.forbidden_length G K clique (p:=9) (by decide) (by decide)
  refine ⟨u,v,a,b,ab,first,last,P'.path,?_⟩
  intro i goes
  have inside : P'.path.vertex i∈insert v S := P'.contained i
  rcases Finset.mem_insert.mp inside with eq|inS
  · exact (fresh v hv).2 (eq ▸ goes)
  rcases Finset.mem_insert.mp inS with eq|inL
  · exact (fresh u hu).2 (eq ▸ goes)
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp inL
  exact Set.disjoint_left.mp away ⟨j,hj⟩ goes

theorem excludes_last {n : Nat} {G : Graph n} (T : C13ColourSmallCliqueReturns.Triangular G)
    (triangle : T.a=0)
    (twenty : (C13SmallCliquePhysicalCut.marked T).card=20)
    (ten : (C13SmallCliquePhysicalCut.light T).card=10)
    (inside : G.edgeCountIn (C13SmallCliquePhysicalCut.light T).toList=33)
    (cross : directed G (C13SmallCliquePhysicalCut.marked T) (C13SmallCliquePhysicalCut.light T)=104) :
    G.ContainsCycle 13 := by
  classical
  let M := C13SmallCliquePhysicalCut.marked T
  let L := C13SmallCliquePhysicalCut.light T
  have size : C13SmallCliqueMarkedBlocks.clique T.a=3 := by rw [triangle];decide
  let K : Fin 3 ↪ Fin n := (finCongr size.symm).toEmbedding.trans T.vertices
  let F : Fin 10 ↪ Fin n :=
    (finCongr ten.symm).toEmbedding.trans (C13SixNearCutBudget.exteriorEmbedding L)
  have mapF : Finset.univ.map F=L := by
    ext v
    constructor
    · intro here
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp here
      exact (priorTuran% C13SixNearCutBudget Erdos556External.C13SixNearCutBudget.embeds_mem)
        L (finCongr ten.symm i)
    intro here
    obtain ⟨i,rfl⟩ :=
      (priorTuran% C13SixNearCutBudget Erdos556External.C13SixNearCutBudget.embeds_onto) L v here
    exact Finset.mem_map.mpr ⟨finCongr ten i,Finset.mem_univ _,by simp [F]⟩
  have off (z : Fin n) (hz : z∈C13SmallCliquePhysicalCut.exterior T) : z∉Set.range K := by
    intro here
    obtain ⟨i,rfl⟩ := here
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
      hz ⟨finCongr size.symm i,rfl⟩
  have count : (G.induced F F.injective).edgeCount=33 := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced F F.injective,←inside]
    apply G.edgeCountIn_perm
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map F.injective) L.nodup_toList).mpr
    intro z
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    rw [←mapF]
    simp
  apply markedReturn G K (fun i j h=>T.complete _ _ (fun eq=>h ((finCongr size.symm).injective eq))) F M
  · apply Set.disjoint_left.mpr
    intro z insideF
    obtain ⟨i,rfl⟩ := insideF
    have atL : F i∈L := by rw [←mapF];exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact off (F i) (Finset.sdiff_subset atL)
  · intro z hz
    refine ⟨?_,off z (Finset.mem_filter.mp hz).1⟩
    rintro ⟨i,rfl⟩
    have hit : F i∈L := by rw [←mapF];exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact (Finset.mem_sdiff.mp hit).2 hz
  · intro z hz
    have many : 2≤(attachments G T.vertices z).card := (Finset.mem_filter.mp hz).2
    have equiv : (attachments G K z).map (finCongr size.symm).toEmbedding=attachments G T.vertices z := by
      ext i
      simp only [Finset.mem_map,attachments,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,near,rfl⟩
        exact near
      intro near
      refine ⟨finCongr size i,?_,by simp⟩
      simpa [K] using near
    rw [←equiv,Finset.card_map] at many
    exact many
  · have no := T.maximal
    rwa [size] at no
  · exact count.ge
  rw [mapF,show M.card=20 from twenty,show directed G M L=104 from cross]
  decide

#print axioms seven
#print axioms markedReturn
#print axioms excludes_last
end Erdos556External.C13Order45TuranReturn
