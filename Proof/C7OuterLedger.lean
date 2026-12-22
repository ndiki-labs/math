module
import all C7OuterGift
import all C7SmallOrderExtremal
namespace Erdos556External.C7OuterLedger
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
open scoped Classical BigOperators
variable {G : Graph 25} {A B : Finset (Fin 25)}

noncomputable def edges (G : Graph 25) (A : Finset (Fin 25)) := G.edgeCountIn A.toList

theorem all_edges (G : Graph 25) : edges G Finset.univ=G.edgeCount := by
  have perm : (Finset.univ : Finset (Fin 25)).toList.Perm (List.finRange 25) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    simp
  exact (G.edgeCountIn_perm perm).trans G.edgeCountIn_finRange

theorem join (G : Graph 25) (dis : Disjoint A B) :
    edges G (A∪B)=edges G A+edges G B+∑ x∈A,(contacts G B x).card := by
  have perm : (A.toList++B.toList).Perm (A∪B).toList := by
    have separate : ∀ x∈A.toList,∀ y∈B.toList,x≠y := by
      intro x hx y hy hit
      exact Finset.disjoint_left.mp dis (Finset.mem_toList.mp hx) (hit.symm ▸ Finset.mem_toList.mp hy)
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨A.nodup_toList,B.nodup_toList,separate⟩) (Finset.nodup_toList _)).mpr
    simp
  have total := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_append] at total
  have same : (∑ x∈A,(contacts G B x).card)=(A.toList.map (G.degreeIn B.toList)).sum := by
    have each (x : Fin 25) : (contacts G B x).card=G.degreeIn B.toList x := (degree_set G B x).symm
    simp_rw [each]
    simp [←List.sum_toFinset (G.degreeIn B.toList) A.nodup_toList]
  unfold edges
  rw [same]
  omega

theorem stable_zero (st : Stable G A) : edges G A=0 :=
  absent_edges G A.toList (fun _ hx _ hy=>st _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy))

theorem biBound (sa : Stable G A) (sb : Stable G B) (dis : Disjoint A B) :
    edges G (A∪B)≤A.card*B.card := by
  rw [join G dis,stable_zero sa,stable_zero sb,Nat.zero_add]
  have count (x : Fin 25) (_ : x∈A) : (contacts G B x).card≤B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa using Finset.sum_le_sum (s:=A) count

def price (n : Nat) := match n with
  | 7 => 16
  | 8 => 18
  | 9 => 21
  | 10 => 25
  | 11 => 30
  | 12 => 36
  | 13 => 42
  | k => k*(k-1)/2

private theorem smallNumeric : ∀ n : Fin 13,7≤n.val →
    C7SmallCircumference.room (n.val-1)≤price n.val := by decide +kernel
private theorem bipNumeric : ∀ n a b : Fin 14,a.val+b.val=n.val→a.val*b.val≤price n.val :=
  by decide +kernel

theorem bip {n : Nat} (F : Graph n) (cap : n≤13) (sp : F.Bipartite) :
    F.edgeCount≤price n := by
  obtain ⟨p,h⟩ := sp
  let U := Finset.univ.filter (fun x=>p x=true)
  have dis : Disjoint U Uᶜ := Finset.disjoint_left.mpr (fun {_} hu hv=>(Finset.mem_compl.mp hv) hu)
  have left : ∀ x∈U,∀ y∈U,¬F.Adj x y := by
    intro x hx y hy adj
    exact h _ _ adj (((Finset.mem_filter.mp hx).2 : p x=true).trans (Finset.mem_filter.mp hy).2.symm)
  have right : ∀ x∈Uᶜ,∀ y∈Uᶜ,¬F.Adj x y := by
    intro x hx y hy adj
    have ne := h x y adj
    simp [U] at hx hy
    exact ne (hx.trans hy.symm)
  have tally := budget_identity F U Uᶜ dis (Finset.union_compl _) left right
  have size : U.card+Uᶜ.card=n := by simp
  have bound : U.card*Uᶜ.card≤price n := bipNumeric
    ⟨n,by omega⟩ ⟨U.card,by omega⟩ ⟨Uᶜ.card,by omega⟩ size
  omega

theorem upper {n : Nat} (F : Graph n) (cap : n≤13) (no : ¬ContainsExact F 7) :
    F.edgeCount≤price n := by
  by_cases lo : 7≤n
  case neg =>
    have complete := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound) F (List.finRange n)
    rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
    have compare : ∀ k : Fin 7,Nat.choose k.val 2≤price k.val := by decide +kernel
    exact complete.trans (compare ⟨n,by omega⟩)
  by_cases sp : F.Bipartite
  · exact bip F cap sp
  by_cases eq : n=13
  · subst n
    exact (C7OrderThirteenExtremal.nonbipartite_cap F sp no).trans (by decide)
  exact (C7SmallOrderExtremal.nonbipartite_cap F lo (by omega) sp no).trans
    (smallNumeric ⟨n,by omega⟩ lo)

theorem cap (absent : ¬ContainsExact G 7) (hi : A.card≤13) :
    edges G A≤price A.card := by
  let f : Fin A.card ↪ Fin 25 :=
    (Finset.equivFin A).symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have perm : A.toList.Perm ((List.finRange A.card).map f) := by
    apply (List.perm_ext_iff_of_nodup A.nodup_toList ((List.nodup_finRange _).map f.injective)).mpr
    intro x
    simp only [Finset.mem_toList,List.mem_map,List.mem_finRange,true_and]
    constructor
    · intro hx
      let y : A := ⟨x,hx⟩
      exact ⟨Finset.equivFin A y,congrArg Subtype.val ((Finset.equivFin A).symm_apply_apply y)⟩
    rintro ⟨i,rfl⟩
    exact ((Finset.equivFin A).symm i).property
  have paid := G.edgeCountIn_induced f (List.finRange A.card)
  rw [Graph.edgeCountIn_finRange,←G.edgeCountIn_perm perm] at paid
  have no : ¬ContainsExact (G.induced f) 7 := by
    rintro ⟨g,inj,e⟩
    exact absent ⟨f∘g,f.injective.comp inj,e⟩
  unfold edges
  rw [←paid]
  exact upper _ hi no
#print axioms cap
end Erdos556External.C7OuterLedger
