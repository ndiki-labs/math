module
import all C13Order45MotifLight

/-! Christian Hissibini, private. Actual five-contact rows have
no mutual edges, and a six-contact row shares no exterior neighbour
with any five-contact row of the twelve-edge triangular return. -/
namespace Erdos556External.C13Order45TriangleTwelveMotif

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf embedding put crown imagesCrown cliqueMap)
open C13Order43MotifModel (V len connects width graph)
open C13Order43MotifPaid (support)
open C13Order49AnchorWindows (contacts contact_iff)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0


private abbrev candidates := (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed)

private theorem actual {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 1)
    {z : Fin n} (inside : z∈exterior T) {S : List (V 1)} (sub : S.Sublist (support view z))
    (avoid : ¬G.ContainsCycle 13) : S∈candidates 1 S.length :=
  (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member) 1
    (sub.trans List.filter_sublist) rfl
    ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) view inside sub avoid)

private theorem edgeCoverage : (candidates 1 5).all (fun A=>(candidates 1 5).all
    (fun B=>A.any (fun i=>B.any (connects 1 10 i))))=true := by decide +kernel

theorem noEdge {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈exterior T) (atY : y∈exterior T)
    (dX : 5≤(support view x).length) (dY : 5≤(support view y).length) :
    ¬(relation G).Adj x y := by
  intro edge
  let A := (support view x).take 5
  let B := (support view y).take 5
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := actual view atX subA avoid
  have fitsB := actual view atY subB avoid
  rw [show A.length=5 by simp [A,dX]] at fitsA
  rw [show B.length=5 by simp [B,dY]] at fitsB
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp edgeCoverage A fitsA) B fitsB)
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp found
  let P := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
    atX atY edge
  exact (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.conflictOn)
    view P (by decide) (by decide) (by decide) avoid
    ((contact_iff G _ _ _).mpr (List.mem_filter.mp (subA.subset ha)).2)
    ((contact_iff G _ _ _).mpr (List.mem_filter.mp (subB.subset hb)).2) link

theorem noEdgeWithFour {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈exterior T) (atY : y∈exterior T)
    (dX : 6≤(support view x).length) (dY : 4≤(support view y).length) :
    ¬(relation G).Adj x y := by
  intro edge
  let P := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
    atX atY edge
  exact C13Order43MotifPaid.no_exterior_path view .triangle12 atX atY avoid dX dY P (by decide)

private def origin : V 1 := (0 : Fin 16)

private def witnesses : List (List (Fin 16)) := [[10,9,8,7,6,5,4,3,2,1],[3,4,5,6,7,8,9,10,11,12],[9,8,7,6,5,4,3,2,1,0],[9,10,11,12,14,13,0,1,2,3],[3,2,1,0,13,14,12,11,10,9],[8,7,6,5,4,3,2,1,0,13],[12,14,13,0,1,2,3,4,5,6],[2,3,4,5,6,7,8,9,10,11],[4,3,2,1,0,13,15,14,12,11],[0,13,14,12,11,10,9,8,7,6],[1,2,3,4,5,6,7,8,9,10],[14,13,0,1,2,3,4,5,6,7],[11,12,14,13,0,1,2,3,4,5],[11,10,9,8,7,6,5,4,3,2],[13,14,12,11,10,9,8,7,6,5]]

private def spans (A B : List (V 1)) (w : List (V 1)) : Bool :=
    A.contains (w.getD 0 origin) && B.contains (w.getD 9 origin)

private theorem twoCoverage : (candidates 1 6).all (fun A=>(candidates 1 5).all
    (fun B=>witnesses.any (spans A B)))=true := by decide +kernel

private abbrev fits := (priorTuran% C13Order45MotifLight Erdos556External.C13Order45MotifLight.fits)

private def validates (w : List (V 1)) : Bool :=
  decide (w.length=10) && decide w.Nodup &&
    (List.range 9).all (fun i=>C13Order43MotifModel.edge 1
      (w.getD i origin) (w.getD (i+1) origin))

private theorem checked (w : List (V 1)) (hit : w∈witnesses) : fits 1 1 w := by
  have all : witnesses.all validates=true := by decide +kernel
  obtain ⟨info,step⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all w hit)
  obtain ⟨len,once⟩ := Bool.and_eq_true_iff.mp info
  change w.length=10 ∧ w.Nodup ∧
    ∀ i : Fin 9,C13Order43MotifModel.edge 1 (w.getD i.val origin) (w.getD (i.val+1) origin)=true
  exact ⟨of_decide_eq_true len,of_decide_eq_true once,fun i=>
    List.all_eq_true.mp step i.val (List.mem_range.mpr i.isLt)⟩

theorem noTwo {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈exterior T) (atY : y∈exterior T)
    (dX : 6≤(support view x).length) (dY : 5≤(support view y).length)
    (P : On (relation G) 2 x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support view x).take 6
  let B := (support view y).take 5
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := actual view atX subA avoid
  have fitsB := actual view atY subB avoid
  rw [show A.length=6 by simp [A,dX]] at fitsA
  rw [show B.length=5 by simp [B,dY]] at fitsB
  obtain ⟨w,inSet,fit⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp twoCoverage A fitsA) B fitsB)
  obtain ⟨atA,atB⟩ := Bool.and_eq_true_iff.mp fit
  have first : G.adj x (embedding view (w.getD 0 origin))=true :=
    (List.mem_filter.mp (subA.subset (List.contains_iff_mem.mp atA))).2
  have last : G.adj y (embedding view (w.getD 9 origin))=true :=
    (List.mem_filter.mp (subB.subset (List.contains_iff_mem.mp atB))).2
  let Q := (priorTuran% C13Order45MotifLight Erdos556External.C13Order45MotifLight.path) 1 1 w (checked w inSet)
  let C := (priorTuran% C13Order49AnchorWindows Erdos556External.C13Order49AnchorWindows.lift_core)
    G (graph 1) (embedding view) (fun e=>C13Order43MotifEmbedding.edges view e) Q
  have apart : Disjoint (Set.range (embedding view)) (↑(exterior T) : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun _ hits out=>
      (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) view out hits)
  let W : On (relation G) 2 y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  let joined := connect C W apart ((relation G).symmetric last)
  exact avoid (closes G joined first)

#print axioms noEdge
#print axioms noTwo
end Erdos556External.C13Order45TriangleTwelveMotif
