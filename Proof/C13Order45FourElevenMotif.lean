module
import all C13Order45MotifLight

/-! Christian Hissibini, private. In the four-clique and eleven-edge
motif, a marked row pays at most five, and the light rows of fee at
least five have separated neighbourhoods. -/
namespace Erdos556External.C13Order45FourElevenMotif

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf embedding put crown imagesCrown cliqueMap)
open C13Order43MotifModel (V len connects width graph)
open C13Order43MotifPaid (support)
open C13Order45MotifLight (candidates realizedRow)
open C13Order49AnchorWindows (contacts contact_iff)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem exactSix :
    ((priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 2 6).all
      (fun S=>((S.filter (fun i=>Nat.blt (len 2) i.val)).length).ble 1)=true := by decide +kernel

theorem markFee {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    {z : Fin n} (hz : z∈marked T) (avoid : ¬G.ContainsCycle 13) : (support view z).length≤5 := by
  classical
  obtain ⟨inside,many⟩ := Finset.mem_filter.mp hz
  by_contra! high
  let S := support view z
  have top : S.length≤6 := C13Order43MotifPaid.row_le view inside avoid
  have sz : S.length=6 := by change 5<S.length at high;omega
  have ordered : S.Sublist (List.finRange (width 2)) := List.filter_sublist
  have valid := (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted)
    view inside (List.Sublist.refl S) avoid
  have inTable := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member) 2 ordered sz valid
  have smaller := Nat.ble_eq.mp (List.all_eq_true.mp exactSix S inTable)
  let right := S.filter (fun i=>Nat.blt (len 2) i.val)
  let tag : Fin (clique T.a) ↪ V 2 :=
    (cliqueMap view).symm.toEmbedding.trans ⟨crown,fun i j eq=>Fin.ext (by
      have same := congrArg Fin.val eq
      change len 2+1+i.val=len 2+1+j.val at same
      omega)⟩
  have whole : (attachments G T.vertices z).map tag⊆right.toFinset := by
    intro i hi
    obtain ⟨j,adj,rfl⟩ := Finset.mem_map.mp hi
    let k := (cliqueMap view).symm j
    change crown k∈right.toFinset
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨by simp,?_⟩,?_⟩
    · change G.adj z (put view (crown k))=true
      rw [imagesCrown,show cliqueMap view k=j from (cliqueMap view).apply_symm_apply j]
      exact attached adj
    apply Nat.blt_eq.mpr
    change len 2<len 2+1+k.val
    omega
  have once := (ordered.nodup (List.nodup_finRange _)).filter (fun i=>Nat.blt (len 2) i.val)
  have counted := Finset.card_le_card whole
  rw [Finset.card_map,List.toFinset_card_of_nodup once] at counted
  change right.length≤1 at smaller
  change (attachments G T.vertices z).card ≤ right.length at counted
  omega

private theorem edgeCoverage : (candidates 2 5).all (fun A=>(candidates 2 4).all
    (fun B=>A.any (fun i=>B.any (connects 2 10 i))))=true := by decide +kernel

theorem noEdge {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈light T) (atY : y∈light T)
    (dX : 5≤(support view x).length) (dY : 4≤(support view y).length) :
    ¬(relation G).Adj x y := by
  intro edge
  let A := (support view x).take 5
  let B := (support view y).take 4
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := realizedRow view atX subA avoid
  have fitsB := realizedRow view atY subB avoid
  rw [show A.length=5 by simp [A,dX]] at fitsA
  rw [show B.length=4 by simp [B,dY]] at fitsB
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp edgeCoverage A fitsA) B fitsB)
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp found
  let P := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
    (Finset.sdiff_subset atX : x∈exterior T) (Finset.sdiff_subset atY : y∈exterior T) edge
  exact (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.conflictOn)
    view P (by decide) (by decide) (by decide) avoid
    ((contact_iff G _ _ _).mpr (List.mem_filter.mp (subA.subset ha)).2)
    ((contact_iff G _ _ _).mpr (List.mem_filter.mp (subB.subset hb)).2) link

private def origin : V 2 := (0 : Fin 16)

private def witnesses : List (List (Fin 16)) := [
  [10,9,8,7,6,5,4,3,2,1],[9,10,11,13,14,15,12,0,1,2],[3,2,1,0,12,14,15,13,11,10],
  [0,1,2,3,4,5,6,7,8,9],[8,9,10,11,13,12,0,1,2,3],[2,1,0,12,14,13,11,10,9,8],
  [2,3,4,5,6,7,8,9,10,11],[12,0,1,2,3,4,5,6,7,8],[3,2,1,0,12,14,13,11,10,9],
  [11,13,14,15,12,0,1,2,3,4],[9,8,7,6,5,4,3,2,1,0],[12,13,11,10,9,8,7,6,5,4],
  [13,12,0,1,2,3,4,5,6,7]]

private def spans (A B : List (V 2)) (w : List (V 2)) : Bool :=
    A.contains (w.getD 0 origin) && B.contains (w.getD 9 origin)

private theorem twoCoverage : (candidates 2 5).all (fun A=>(candidates 2 5).all
    (fun B=>witnesses.any (spans A B)))=true := by decide +kernel

private abbrev fits := (priorTuran% C13Order45MotifLight Erdos556External.C13Order45MotifLight.fits)

private def validates (w : List (V 2)) : Bool :=
  decide (w.length=10) && decide w.Nodup &&
    (List.range 9).all (fun i=>C13Order43MotifModel.edge 2
      (w.getD i origin) (w.getD (i+1) origin))

private theorem checked (w : List (V 2)) (hit : w∈witnesses) : fits 2 1 w := by
  have all : witnesses.all validates=true := by decide +kernel
  obtain ⟨info,step⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all w hit)
  obtain ⟨len,once⟩ := Bool.and_eq_true_iff.mp info
  change w.length=10 ∧ w.Nodup ∧
    ∀ i : Fin 9,C13Order43MotifModel.edge 2 (w.getD i.val origin) (w.getD (i.val+1) origin)=true
  exact ⟨of_decide_eq_true len,of_decide_eq_true once,fun i=>
    List.all_eq_true.mp step i.val (List.mem_range.mpr i.isLt)⟩

theorem noTwo {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈light T) (atY : y∈light T)
    (dX : 5≤(support view x).length) (dY : 5≤(support view y).length)
    (P : On (relation G) 2 x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support view x).take 5
  let B := (support view y).take 5
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := realizedRow view atX subA avoid
  have fitsB := realizedRow view atY subB avoid
  rw [show A.length=5 by simp [A,dX]] at fitsA
  rw [show B.length=5 by simp [B,dY]] at fitsB
  obtain ⟨w,inSet,fit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp twoCoverage A fitsA) B fitsB)
  obtain ⟨atA,atB⟩ := Bool.and_eq_true_iff.mp fit
  have first : G.adj x (embedding view (w.getD 0 origin))=true :=
    (List.mem_filter.mp (subA.subset (List.contains_iff_mem.mp atA))).2
  have last : G.adj y (embedding view (w.getD 9 origin))=true :=
    (List.mem_filter.mp (subB.subset (List.contains_iff_mem.mp atB))).2
  let Q := (priorTuran% C13Order45MotifLight Erdos556External.C13Order45MotifLight.path) 2 1 w (checked w inSet)
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G (graph 2) (embedding view) (fun e=>C13Order43MotifEmbedding.edges view e) Q
  have apart : Disjoint (Set.range (embedding view)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ hits out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) view out hits)
  let W : On (relation G) 2 y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  let joined := connect C W apart ((relation G).symmetric last)
  exact avoid (closes G joined first)

#print axioms markFee
#print axioms noEdge
#print axioms noTwo
end Erdos556External.C13Order45FourElevenMotif
