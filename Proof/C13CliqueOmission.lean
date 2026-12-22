module
import all C13TwelveWithoutSeven

/-! Christian Hissibini, private. The complement of a clique-free
block pays one missing edge for each vertex above order six. -/
namespace Erdos556External.C13CliqueOmission

open RamseyC12
set_option autoImplicit false

theorem edge_cap {n : Nat} (F : Graph n)
    (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→F.adj (f i) (f j)=true) :
    F.edgeCount≤(pairs n).length-(n-6) := by
  classical
  by_contra! tooDense
  let missing := (pairs n).filter (fun e=> !F.adj e.1 e.2)
  let deleted := missing.toFinset.image Prod.fst
  let left := (Finset.univ : Finset (Fin n))\deleted
  have total : F.edgeCount+missing.length=(pairs n).length := by
    have split := List.length_eq_countP_add_countP (fun e : Fin n×Fin n=>F.adj e.1 e.2) (l:=pairs n)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at split
    have test : (fun e : Fin n×Fin n=>decide (¬F.adj e.1 e.2=true))=(fun e=> !F.adj e.1 e.2) := by
      funext e
      cases F.adj e.1 e.2 <;> decide
    rw [test] at split
    exact split.symm
  have lost : deleted.card≤missing.length := Finset.card_image_le.trans (List.toFinset_card_le _)
  have remainder : left.card=n-deleted.card := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have enough : 7≤left.card := by omega
  obtain ⟨V,sub,card⟩ := Finset.exists_subset_card_eq enough
  let lab := (finCongr card.symm).trans V.equivFin.symm
  let w : Fin 7 ↪ Fin n := ⟨fun i=>(lab i).val,fun _ _ e=>lab.injective (Subtype.ext e)⟩
  have within (i : Fin 7) : w i∈left := sub (lab i).property
  have complete (i j : Fin 7) (order : w i < w j) : F.adj (w i) (w j)=true := by
    by_contra miss
    have pair : (w i,w j)∈pairs n := by
      exact List.mem_flatMap.mpr ⟨w i,List.mem_finRange _,List.mem_map.mpr
        ⟨w j,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true order⟩,rfl⟩⟩
    have off : (w i,w j)∈missing :=
      List.mem_filter.mpr ⟨pair,by simp [Bool.eq_false_of_ne_true miss]⟩
    have removed : w i∈deleted := Finset.mem_image.mpr ⟨(w i,w j),List.mem_toFinset.mpr off,rfl⟩
    exact (Finset.mem_sdiff.mp (within i)).2 removed
  apply noSeven
  refine ⟨w,?_⟩
  intro i j different
  change F.adj (w i) (w j)=true
  rcases lt_or_gt_of_ne (fun eq=>different (w.injective eq)) with order|order
  · exact complete i j order
  exact (F.symm _ _).trans (complete j i order)

#print axioms edge_cap
end Erdos556External.C13CliqueOmission
