module
import all C13Order45CrownLight

/-! Christian Hissibini, private. The triangle and thirteen-edge
return restricts the largest marked and light rows of the exterior. -/
namespace Erdos556External.C13Order45TriangleThirteenMotif

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order44CrownEmbedding (ModeOf embedding put crown imagesCrown cliqueMap)
open C13Order44CrownModel (V len connects width graph)
open C13Order44CrownPaid (support)
open C13Order45CrownLight (candidates realizedRow)
open C13Order49AnchorWindows (contacts contact_iff)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem exactSix :
    ((priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 2 6).all
      (fun S=>((S.filter (fun i=>Nat.blt (len 2) i.val)).length).ble 1)=true := by decide +kernel

theorem markFee {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    {z : Fin n} (hz : z∈marked T) (avoid : ¬G.ContainsCycle 13) : (support view z).length≤5 := by
  classical
  obtain ⟨inside,many⟩ := Finset.mem_filter.mp hz
  by_contra! high
  let S := support view z
  have top : S.length≤6 := C13Order44CrownPaid.row_le view inside avoid
  have sz : S.length=6 := by change 5<S.length at high;omega
  have ordered : S.Sublist (List.finRange (width 2)) := List.filter_sublist
  have valid := (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.permitted)
    view inside (List.Sublist.refl S) avoid
  have inTable := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.member) 2 ordered sz valid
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


theorem noFiveEdge {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈light T) (atY : y∈light T)
    (dX : 5≤(support view x).length) (dY : 5≤(support view y).length) :
    ¬(relation G).Adj x y := by
  intro edge
  let P := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
    (Finset.sdiff_subset atX : x∈exterior T) (Finset.sdiff_subset atY : y∈exterior T) edge
  have cover : (candidates 2 5).all (fun A=>(candidates 2 5).all
    (fun B=>A.any (fun i=>B.any (connects 2 10 i))))=true := by decide +kernel
  exact C13Order45CrownLight.forbidden view avoid 0 cover atX atY dX dY P

theorem noSixTwo {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 2)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (atX : x∈light T) (atY : y∈light T)
    (dX : 6≤(support view x).length) (dY : 6≤(support view y).length)
    (P : On (relation G) 2 x y (↑(exterior T) : Set (Fin n))) : False := by
  have cover : (candidates 2 6).all (fun A=>(candidates 2 6).all
    (fun B=>A.any (fun i=>B.any (connects 2 9 i))))=true := by decide +kernel
  exact C13Order45CrownLight.forbidden view avoid 1 cover atX atY dX dY P

#print axioms markFee
#print axioms noFiveEdge
#print axioms noSixTwo
end Erdos556External.C13Order45TriangleThirteenMotif
