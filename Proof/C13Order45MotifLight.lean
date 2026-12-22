module
import all C13Order45CutBound
import all C13Order45TuranReturn

/-! Christian Hissibini, private. An exterior vertex with at most
one clique contact projects to a light row of the fixed clique and ear. -/
namespace Erdos556External.C13Order45MotifLight

open RamseyC12 C13PathsOnDisjointSets C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13Order43MotifEmbedding (ModeOf embedding put crown imagesCrown cliqueMap)
open C13Order43MotifModel (V len connects)
open C13Order43MotifPaid (support)
open C13Order49AnchorWindows (contacts contact_iff)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev allowed := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed)
private def ordinary (mode : Fin 6) (S : List (V mode)) : Bool := (S.filter (fun i => Nat.blt (len mode) i.val)).length.ble 1
def candidates (mode : Fin 6) (k : Nat) := (allowed mode k).filter (ordinary mode)

theorem realizedRow {n : Nat} {G : Graph n} {T : Triangular G} {mode : Fin 6} (view : ModeOf T mode)
    {z : Fin n} (lightRow : z∈light T) {S : List (V mode)} (sub : S.Sublist (support view z))
    (avoid : ¬G.ContainsCycle 13) : S∈candidates mode S.length := by
  classical
  have atW := Finset.sdiff_subset lightRow
  have eligible := (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted)
    view atW sub avoid
  have small : (attachments G T.vertices z).card≤1 := by
    by_contra! many
    exact (Finset.mem_sdiff.mp lightRow).2 (Finset.mem_filter.mpr ⟨atW,many⟩)
  let tag : Fin (clique T.a) ↪ V mode :=
    (cliqueMap view).symm.toEmbedding.trans ⟨crown,fun i j eq=>Fin.ext (by
      have same := congrArg Fin.val eq
      change len mode+1+i.val=len mode+1+j.val at same
      omega)⟩
  let right := S.filter (fun i => Nat.blt (len mode) i.val)
  have within : right.toFinset⊆(attachments G T.vertices z).map tag := by
    intro j hj
    obtain ⟨mem,large⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    have fit : len mode < j.val := Nat.blt_eq.mp large
    let idx : Fin (C13Order43MotifModel.clique mode) := ⟨j.val-(len mode+1),by
      have c := j.isLt
      change j.val<len mode+1+C13Order43MotifModel.clique mode at c
      omega⟩
    have eq : crown idx=j := Fin.ext (by change len mode+1+(j.val-(len mode+1))=j.val;omega)
    refine Finset.mem_map.mpr ⟨cliqueMap view idx,?_,?_⟩
    · have adj := (List.mem_filter.mp (sub.subset mem)).2
      change G.adj z (embedding view j)=true at adj
      rw [←eq] at adj
      change G.adj z (put view (crown idx))=true at adj
      rw [imagesCrown] at adj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
    change crown ((cliqueMap view).symm (cliqueMap view idx))=j
    rw [Equiv.symm_apply_apply,eq]
  have fit : S.Sublist (List.finRange (C13Order43MotifModel.width mode)) := sub.trans List.filter_sublist
  have once : right.Nodup := (fit.nodup (List.nodup_finRange _)).filter _
  have smallRight := Finset.card_le_card within
  rw [List.toFinset_card_of_nodup once,Finset.card_map] at smallRight
  exact List.mem_filter.mpr ⟨(priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member)
    mode fit rfl eligible,Nat.ble_eq.mpr (smallRight.trans small)⟩

theorem cap {n : Nat} {G : Graph n} {T : Triangular G} {mode : Fin 6}
    (view : ModeOf T mode) {z : Fin n} (inside : z∈light T) (avoid : ¬G.ContainsCycle 13)
    {k : Nat} (checked : (candidates mode (k+1)).isEmpty=true) : (support view z).length≤k := by
  by_contra! big
  let S := (support view z).take (k+1)
  have h := realizedRow view inside (List.take_sublist (k+1) (support view z)) avoid
  have lenS : S.length=k+1 := by simp [S,show k+1≤(support view z).length by omega]
  change S∈candidates mode S.length at h
  rw [lenS,List.isEmpty_iff.mp checked] at h
  exact List.not_mem_nil h

private def witnesses (mode : Fin 6) (s : Fin 2) : List (List Nat) :=
  if mode=3 then if s=0 then [[12,11,10,9,8,7,6,5,4,3,2],[1,2,3,4,5,6,7,8,9,10,11],[11,12,13,15,16,17,14,0,1,2,3],[2,1,0,14,16,17,15,13,12,11,10],[10,11,12,13,15,16,14,0,1,2,3],[3,2,1,0,14,16,15,13,12,11,10]] else [[11,10,9,8,7,6,5,4,3,2],[2,1,0,14,16,17,15,13,12,11],[11,12,13,15,16,14,0,1,2,3],[10,11,12,13,15,16,14,0,1,2]]
  else if s=0 then [[10,11,12,14,15,16,17,13,0,1,2]] else [[10,11,12,14,15,16,13,0,1,2]]

private def start (mode : Fin 6) : V mode :=
  ⟨0,(by decide +kernel : ∀ m : Fin 6,0<C13Order43MotifModel.width m) mode⟩

private def labels (mode : Fin 6) (w : List Nat) : List (V mode) :=
  w.map (fun i=>⟨i%C13Order43MotifModel.width mode,Nat.mod_lt _ (by
    exact (by decide +kernel : ∀ m : Fin 6,0<C13Order43MotifModel.width m) mode)⟩)

private def fits (mode : Fin 6) (s : Fin 2) (w : List (V mode)) : Prop :=
  w.length=11-s.val ∧ w.Nodup ∧
    ∀ i : Fin (10-s.val),
      C13Order43MotifModel.edge mode (w.getD i.val (start mode)) (w.getD (i.val+1) (start mode))=true

private instance (mode : Fin 6) (s : Fin 2) (w : List (V mode)) : Decidable (fits mode s w) := by
  unfold fits
  infer_instance

private def covers (mode : Fin 6) (s : Fin 2) (S R : List (V mode)) : Bool :=
  (witnesses mode s).any (fun w=> (S.contains ((labels mode w).getD 0 (start mode))) &&
    (R.contains ((labels mode w).getD (10-s.val) (start mode))) && decide (fits mode s (labels mode w)))

private theorem checked (mode : Fin 6) (shape : mode=3 ∨ mode=4) (s : Fin 2) :
    (candidates mode 5).all (fun A=>(candidates mode 5).all (covers mode s A))=true := by
  rcases shape with rfl|rfl
  · exact (by decide +kernel : ∀ s : Fin 2,
      (candidates 3 5).all (fun A=>(candidates 3 5).all (covers 3 s A))=true) s
  exact (by decide +kernel : ∀ s : Fin 2,
    (candidates 4 5).all (fun A=>(candidates 4 5).all (covers 4 s A))=true) s

private def path (mode : Fin 6) (s : Fin 2) (w : List (V mode)) (valid : fits mode s w) :
    (C13Order43MotifModel.graph mode).SimplePath (10-s.val) (w.getD 0 (start mode)) (w.getD (10-s.val) (start mode)) := by
  obtain ⟨size,once,edges⟩ := valid
  refine ⟨fun i=>w.getD i.val (start mode),?_,rfl,rfl,edges⟩
  intro i j eq
  have hi : i.val<w.length := by have := i.isLt;have := s.isLt;omega
  have hj : j.val<w.length := by have := j.isLt;have := s.isLt;omega
  exact Fin.ext ((once.getD_inj hi hj).mp eq)

theorem forbidden {n : Nat} {G : Graph n} {T : Triangular G} {mode : Fin 6}
    (view : ModeOf T mode) (shape : mode=3 ∨ mode=4) (avoid : ¬G.ContainsCycle 13) (s : Fin 2)
    {x y : Fin n} (atX : x∈light T) (atY : y∈light T)
    (dX : 5≤(support view x).length) (dY : 5≤(support view y).length)
    (P : On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support view x).take 5
  let B := (support view y).take 5
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := realizedRow view atX subA avoid
  have fitsB := realizedRow view atY subB avoid
  rw [show A.length=5 by simp [A,dX]] at fitsA
  rw [show B.length=5 by simp [B,dY]] at fitsB
  have cover := List.all_eq_true.mp (List.all_eq_true.mp (checked mode shape s) A fitsA) B fitsB
  obtain ⟨raw,_,valid⟩ := List.any_eq_true.mp cover
  obtain ⟨hits,checkedPath⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨hitA,hitB⟩ := Bool.and_eq_true_iff.mp hits
  let w := labels mode raw
  have hitA : w.getD 0 (start mode)∈A := List.contains_iff_mem.mp hitA
  have hitB : w.getD (10-s.val) (start mode)∈B := List.contains_iff_mem.mp hitB
  have hA : G.adj x (embedding view (w.getD 0 (start mode)))=true := (List.mem_filter.mp (subA.subset hitA)).2
  have hB : G.adj y (embedding view (w.getD (10-s.val) (start mode)))=true := (List.mem_filter.mp (subB.subset hitB)).2
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G (C13Order43MotifModel.graph mode) (embedding view)
    (fun e=>C13Order43MotifEmbedding.edges view e) (path mode s w (of_decide_eq_true checkedPath))
  have apart : Disjoint (Set.range (embedding view)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ hits out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) view out hits)
  let Q : On (relation G) (s.val+1) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  let joined := connect C Q apart ((relation G).symmetric hB)
  have cycle := closes G joined hA
  have size : (10-s.val)+1+(s.val+1)+1=13 := by have := s.isLt;omega
  exact avoid (size ▸ cycle)

end Erdos556External.C13Order45MotifLight
