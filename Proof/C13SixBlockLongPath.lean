module
public meta import Lean.PrivateName
import all C13SixBlockEndpointPath
import all C13SixLightLargeBlock

/-! Christian Hissibini, private. A dense light block retains a cycle
after deletion of two prescribed vertices. -/
namespace Erdos556External.C13SixBlockLongPath

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13CliqueTenRowLedger (row)
open C12ShortCircumference (relation edge_count)
open SimpleGraph
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384

macro "denseBlockEdgeCount%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityOnColourBlocks
    `Erdos556External.C13StabilityOnColourBlocks.density))

theorem deletion_cost {n : Nat} (G : Graph n) (W S : Finset (Fin n)) (sub : S⊆W) :
    G.edgeCountIn W.toList≤G.edgeCountIn S.toList+W.card*(W.card-S.card) := by
  classical
  revert sub
  refine Finset.strongInductionOn (p:=fun U=>S⊆U→
    G.edgeCountIn U.toList≤G.edgeCountIn S.toList+U.card*(U.card-S.card)) W ?_
  intro U ih sub
  by_cases same : S=U
  · simp [same]
  have someVertex : ∃ z∈U,z∉S := by
    by_contra! all
    exact same (Finset.Subset.antisymm sub all)
  obtain ⟨z,hz,zS⟩ := someVertex
  let R := U.erase z
  have keep : S⊆R := fun x h=>Finset.mem_erase.mpr ⟨fun e=>zS (e ▸ h),sub h⟩
  have count : R.card+1=U.card := Finset.card_erase_add_one hz
  have fit := Finset.card_le_card keep
  have cost := ih R (Finset.erase_ssubset hz) keep
  have cut := (lowerDelete%) G U hz
  change G.edgeCountIn U.toList=G.edgeCountIn R.toList+(row G U z).card at cut
  have deg := Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) U)
  change (row G U z).card≤U.card at deg
  have mix := Nat.mul_le_mul_right (R.card-S.card) (show R.card≤U.card by omega)
  have width : U.card-S.card=R.card-S.card+1 := by omega
  rw [width,Nat.mul_add,Nat.mul_one]
  omega

private theorem found_cycle {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (dense : S.card<G.edgeCountIn S.toList) :
    ∃ (c : Nat) (R : Rim G c),3≤c ∧ ∀ i,R.vertices i∈S := by
  classical
  let F := inducedExterior G S
  let tag := exteriorEmbedding S
  let H := C13StabilityOnColourBlocks.actual (relation F)
  have density : H.edgeSet.ncard=G.edgeCountIn S.toList :=
    (denseBlockEdgeCount%) (relation F) |>.trans ((edge_count F).trans ((oldExteriorEdges%) G S))
  have big : 0<S.card := by
    by_contra! no
    have empty := Finset.card_eq_zero.mp (by omega : S.card=0)
    simp [empty,Graph.edgeCountIn] at dense
  let _ : Nonempty (Fin S.card) := ⟨⟨0,big⟩⟩
  have has : ¬H.IsAcyclic := by
    intro no
    obtain ⟨T,sub,_,tree⟩ := (SimpleGraph.connected_top (V:=Fin S.card)).exists_isTree_le_of_le_of_isAcyclic
      (show H≤⊤ from le_top) no
    have cap := tree.card_edgeFinset
    have pay := Finset.card_le_card (SimpleGraph.edgeFinset_mono sub)
    rw [Fintype.card_fin] at cap
    rw [←SimpleGraph.coe_edgeFinset,Set.ncard_coe_finset] at density
    omega
  unfold SimpleGraph.IsAcyclic at has
  push Not at has
  obtain ⟨z,w,cycle⟩ := has
  let word (i : Fin w.length) : Fin n := tag (w.getVert i.val)
  have cycleInj : Function.Injective word := by
    intro i j eq
    have ai : i.val∈{s | s≤w.length-1} := by have := i.isLt;simp;omega
    have aj : j.val∈{s | s≤w.length-1} := by have := j.isLt;simp;omega
    exact Fin.ext (cycle.getVert_injOn' ai aj (tag.injective eq))
  let R : Rim G w.length := ⟨⟨word,cycleInj⟩,by
    intro i j next
    change j.val=(i.val+1)%w.length at next
    change G.adj (word i) (word j)=true
    have edge : G.adj (tag (w.getVert i.val)) (tag (w.getVert (i.val+1)))=true := w.adj_getVert_succ i.isLt
    by_cases before : i.val+1<w.length
    · rw [Nat.mod_eq_of_lt before] at next
      simpa only [word,next] using edge
    have last : i.val+1=w.length := by have := i.isLt;omega
    have zero : j.val=0 := by rw [last,Nat.mod_self] at next;exact next
    have wrap : w.getVert (i.val+1)=w.getVert 0 :=
      (congrArg w.getVert last).trans (w.getVert_length.trans w.getVert_zero.symm)
    rw [wrap] at edge
    simpa only [word,zero] using edge⟩
  exact ⟨w.length,R,cycle.three_le_length,fun i=>(S.equivFin.symm (w.getVert i.val)).property⟩

theorem paid {n : Nat} (G : Graph n) (conn : (relation G).IsTwoConnected)
    (dense : 3*n<G.edgeCount) {x y : Fin n} (distinct : x≠y) :
    ∃ k,4≤k ∧ Nonempty ((relation G).SimplePath k x y) := by
  classical
  let U : Finset (Fin n) := Finset.univ
  let A := U.erase x
  let S := A.erase y
  have cardU : U.card=n := by simp [U]
  have xU : x∈U := Finset.mem_univ _
  have yA : y∈A := Finset.mem_erase.mpr ⟨distinct.symm,Finset.mem_univ _⟩
  have size : S.card+2=n := by
    have h := Finset.card_erase_add_one xU
    have j := Finset.card_erase_add_one yA
    change A.card+1=U.card at h
    change S.card+1=A.card at j
    omega
  have cost := deletion_cost G U S (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
  have perm : U.toList.Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup U.nodup_toList (List.nodup_finRange _)).mpr
    simp [U]
  rw [G.edgeCountIn_perm perm,Graph.edgeCountIn_finRange,cardU,show n-S.card=2 by omega] at cost
  obtain ⟨_,R,len,mem⟩ := found_cycle G S (by omega)
  have stay (i : Fin _) : (R.vertices i≠x ∧ R.vertices i≠y) := by
    have p := Finset.mem_erase.mp (mem i)
    exact ⟨(Finset.mem_erase.mp p.2).1,p.1⟩
  exact C13SixBlockEndpointPath.fromRim G conn distinct R len stay

#print axioms paid
end Erdos556External.C13SixBlockLongPath

