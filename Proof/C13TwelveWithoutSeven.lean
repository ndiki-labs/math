module
import all C13CliqueSixShortBudget

/-! Christian Hissibini, private. Among twelve vertices without a
seven-clique there are at least six missing edges. Deleting the first
endpoint of each missing edge leaves a clique. -/
namespace Erdos556External.C13TwelveWithoutSeven

open RamseyC12
set_option autoImplicit false
set_option maxRecDepth 16384

theorem paid {n : Nat} (G : Graph n) (S : Finset (Fin n)) (size : S.card=12)
    (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true) :
    G.edgeCountIn S.toList≤60 := by
  classical
  by_contra! tooDense
  let tag : Fin S.card ↪ Fin n :=
    ⟨fun i=>(S.equivFin.symm i).val,fun _ _ eq=>S.equivFin.symm.injective (Subtype.ext eq)⟩
  have memTag (i : Fin S.card) : tag i∈S := (S.equivFin.symm i).property
  let F := G.induced tag tag.injective
  have labelOrder : ((List.finRange S.card).map tag).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) S.nodup_toList).mpr
    intro x
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    constructor
    · rintro ⟨i,rfl⟩
      exact memTag i
    intro hx
    exact ⟨S.equivFin ⟨x,hx⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)⟩
  have eq : F.edgeCount=G.edgeCountIn S.toList := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced tag tag.injective,G.edgeCountIn_perm labelOrder]
  let missing := (pairs S.card).filter (fun e=> !F.adj e.1 e.2)
  let deleted := missing.toFinset.image Prod.fst
  let left := (Finset.univ : Finset (Fin S.card))\deleted
  have total : F.edgeCount+missing.length=(pairs S.card).length := by
    have split := List.length_eq_countP_add_countP (fun e : Fin S.card×Fin S.card=>F.adj e.1 e.2) (l:=pairs S.card)
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter] at split
    have test : (fun e : Fin S.card×Fin S.card=>decide (¬F.adj e.1 e.2=true))=(fun e=> !F.adj e.1 e.2) := by
      funext e
      cases F.adj e.1 e.2 <;> decide
    rw [test] at split
    exact split.symm
  have full : (pairs S.card).length=66 := by rw [size];decide +kernel
  have lost : deleted.card≤missing.length := Finset.card_image_le.trans (List.toFinset_card_le _)
  have remainder : left.card=S.card-deleted.card := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have enough : 7≤left.card := by omega
  obtain ⟨V,sub,card⟩ := Finset.exists_subset_card_eq enough
  let lab := (finCongr card.symm).trans V.equivFin.symm
  let w : Fin 7 ↪ Fin S.card := ⟨fun i=>(lab i).val,fun _ _ e=>lab.injective (Subtype.ext e)⟩
  have within (i : Fin 7) : w i∈left := sub (lab i).property
  have complete (i j : Fin 7) (order : w i < w j) : F.adj (w i) (w j)=true := by
    by_contra miss
    have pair : (w i,w j)∈pairs S.card := by
      exact List.mem_flatMap.mpr ⟨w i,List.mem_finRange _,List.mem_map.mpr
        ⟨w j,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true order⟩,rfl⟩⟩
    have off : (w i,w j)∈missing :=
      List.mem_filter.mpr ⟨pair,by simp [Bool.eq_false_of_ne_true miss]⟩
    have removed : w i∈deleted := Finset.mem_image.mpr ⟨(w i,w j),List.mem_toFinset.mpr off,rfl⟩
    exact (Finset.mem_sdiff.mp (within i)).2 removed
  apply noSeven
  refine ⟨w.trans tag,?_⟩
  intro i j different
  change F.adj (w i) (w j)=true
  rcases lt_or_gt_of_ne (fun eq=>different (w.injective eq)) with order|order
  · exact complete i j order
  exact (F.symm _ _).trans (complete j i order)

#print axioms paid
end Erdos556External.C13TwelveWithoutSeven
