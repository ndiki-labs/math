module
import all C13Order45CutBound
import all C13Order45TuranReturn

/-! Christian Hissibini, private. An exterior vertex with at most
one clique contact projects to a light row of the fixed clique and ear. -/
namespace Erdos556External.C13Order45CrownLight

open RamseyC12 C13PathsOnDisjointSets C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13Order44CrownEmbedding (ModeOf embedding put crown imagesCrown cliqueMap)
open C13Order44CrownModel (V len connects)
open C13Order44CrownPaid (support)
open C13Order49AnchorWindows (contacts contact_iff)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private abbrev allowed := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed)
private def ordinary (mode : Fin 4) (S : List (V mode)) : Bool := (S.filter (fun i => Nat.blt (len mode) i.val)).length.ble 1
def candidates (mode : Fin 4) (k : Nat) := (allowed mode k).filter (ordinary mode)

theorem realizedRow {n : Nat} {G : Graph n} {T : Triangular G} {mode : Fin 4} (view : ModeOf T mode)
    {z : Fin n} (lightRow : z∈light T) {S : List (V mode)} (sub : S.Sublist (support view z))
    (avoid : ¬G.ContainsCycle 13) : S∈candidates mode S.length := by
  classical
  have atW := Finset.sdiff_subset lightRow
  have eligible := (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.permitted)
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
    let idx : Fin (C13Order44CrownModel.clique mode) := ⟨j.val-(len mode+1),by
      have c := j.isLt
      change j.val<len mode+1+C13Order44CrownModel.clique mode at c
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
  have fit : S.Sublist (List.finRange (C13Order44CrownModel.width mode)) := sub.trans List.filter_sublist
  have once : right.Nodup := (fit.nodup (List.nodup_finRange _)).filter _
  have smallRight := Finset.card_le_card within
  rw [List.toFinset_card_of_nodup once,Finset.card_map] at smallRight
  exact List.mem_filter.mpr ⟨(priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.member)
    mode fit rfl eligible,Nat.ble_eq.mpr (smallRight.trans small)⟩

theorem cap {n : Nat} {G : Graph n} {T : Triangular G} {mode : Fin 4}
    (view : ModeOf T mode) {z : Fin n} (inside : z∈light T) (avoid : ¬G.ContainsCycle 13)
    {k : Nat} (checked : (candidates mode (k+1)).isEmpty=true) : (support view z).length≤k := by
  by_contra! big
  let S := (support view z).take (k+1)
  have h := realizedRow view inside (List.take_sublist (k+1) (support view z)) avoid
  have lenS : S.length=k+1 := by simp [S,show k+1≤(support view z).length by omega]
  change S∈candidates mode S.length at h
  rw [lenS,List.isEmpty_iff.mp checked] at h
  exact List.not_mem_nil h

theorem forbidden {n : Nat} {G : Graph n} {T : Triangular G} {mode : Fin 4}
    (view : ModeOf T mode) (avoid : ¬G.ContainsCycle 13)
    {k : Nat} (s : Fin 2)
    (covered : (candidates mode k).all (fun A=>(candidates mode k).all
      (fun B=>A.any (fun i=>B.any (connects mode (10-s.val) i))))=true)
    {x y : Fin n} (atX : x∈light T) (atY : y∈light T)
    (dX : k≤(support view x).length) (dY : k≤(support view y).length)
    (P : On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support view x).take k
  let B := (support view y).take k
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := realizedRow view atX subA avoid
  have fitsB := realizedRow view atY subB avoid
  rw [show A.length=k by simp [A,dX]] at fitsA
  rw [show B.length=k by simp [B,dY]] at fitsB
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp covered A fitsA) B fitsB)
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp found
  have hA : a∈contacts G (embedding view) x :=
    (contact_iff G _ _ _).mpr (List.mem_filter.mp (subA.subset ha)).2
  have hB : b∈contacts G (embedding view) y :=
    (contact_iff G _ _ _).mpr (List.mem_filter.mp (subB.subset hb)).2
  exact (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.conflictOn)
    view P (by have := s.isLt;omega) (by omega) (by have := s.isLt;omega) avoid hA hB link

end Erdos556External.C13Order45CrownLight
