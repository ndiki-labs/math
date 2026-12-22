module
import all C7CorePeel
namespace Erdos556External.C7CoreSides
open RamseyC9 ExteriorBlockReduction C7CorePeel
open C7OrderFourteenMinimum (degree)
open C7DenseBipartiteFivePaths (defects defect)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

theorem degree_set {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    G.degreeIn S.toList x=(S.filter (fun y=>G.Adj x y)).card := by
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup S.nodup_toList)]
  congr
  ext y
  simp

theorem absent_edges {n : Nat} (G : Graph n) (xs : List (Fin n))
    (independent : ∀ x∈xs,∀ y∈xs,¬G.Adj x y) : G.edgeCountIn xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have zero : G.degreeIn xs x=0 := List.countP_eq_zero.mpr
      (fun y hy test=>independent _ (by simp) _ (List.mem_cons_of_mem x hy) (of_decide_eq_true test))
    have remaining := ih (fun x' hx' y hy=>independent _ (List.mem_cons_of_mem x hx')
      _ (List.mem_cons_of_mem x hy))
    change G.degreeIn xs x+G.edgeCountIn xs=0
    omega

theorem directed_count {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    ((A ×ˢ B).filter (fun p=>G.Adj p.1 p.2)).card=∑ x∈A,G.degreeIn B.toList x := by
  rw [Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [degree_set,Finset.card_filter]

theorem budget_identity {n : Nat} (G : Graph n) (A B : Finset (Fin n))
    (apart : Disjoint A B) (cover : A∪B=Finset.univ)
    (noA : ∀ x∈A,∀ y∈A,¬G.Adj x y) (noB : ∀ x∈B,∀ y∈B,¬G.Adj x y) :
    (defects G A B).card+G.edgeCount = A.card*B.card := by
  have flatten : (A.toList++B.toList).Perm (List.finRange n) := by
    have separate : ∀ x∈A.toList,∀ y∈B.toList,x≠y := by
      intro x hx y hy hit
      exact Finset.disjoint_left.mp apart (Finset.mem_toList.mp hx) (hit.symm ▸ Finset.mem_toList.mp hy)
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨A.nodup_toList,B.nodup_toList,separate⟩) (List.nodup_finRange n)).mpr
    intro x
    simp only [List.mem_append,Finset.mem_toList,List.mem_finRange,iff_true]
    exact Finset.mem_union.mp (cover ▸ Finset.mem_univ x)
  have sum := G.edgeCountIn_perm flatten
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append,
    absent_edges G A.toList (fun _ hx _ hy=>noA _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy)),
    absent_edges G B.toList (fun _ hx _ hy=>noB _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy)),
    Nat.zero_add] at sum
  have repr : (∑ x∈A,G.degreeIn B.toList x)=(A.toList.map (G.degreeIn B.toList)).sum := by
    simp [←List.sum_toFinset (G.degreeIn B.toList) A.nodup_toList]
  have total := Finset.card_filter_add_card_filter_not
    (s:=A ×ˢ B) (fun p=>G.Adj p.1 p.2)
  rw [directed_count,repr,sum,Finset.card_product] at total
  have reversed := total
  rw [Nat.add_comm] at reversed
  exact reversed


noncomputable def contacts {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :=
  A.filter (G.Adj x)

structure Shore {m : Nat} (G : Graph m) (A B : Finset (Fin m)) : Prop where
  size : 12≤m
  total : target m≤G.edgeCount
  high : ∀ x,cutoff m≤degree G x
  apart : Disjoint A B
  cover : A∪B=Finset.univ
  left : ∀ x∈A,∀ y∈A,¬G.Adj x y
  right : ∀ x∈B,∀ y∈B,¬G.Adj x y

variable {m : Nat} {G : Graph m} {A B : Finset (Fin m)}

theorem shores (hd : Dense G) : ∃ A B,Shore G A B := by
  obtain ⟨p,h⟩ := hd.split
  let J := Finset.univ.filter (fun x=>p x=true)
  refine ⟨J,Jᶜ,hd.size,hd.total,hd.high,(Finset.disjoint_left.mpr (fun {u} hj hc=>(Finset.mem_compl.mp hc) hj)),Finset.union_compl _,?_,?_⟩
  · intro x hx y hy adj
    exact h _ _ adj (((Finset.mem_filter.mp hx).2 : p x=true).trans (Finset.mem_filter.mp hy).2.symm)
  intro x hx y hy adj
  have ne := h x y adj
  simp [J] at hx hy
  exact ne (hx.trans hy.symm)

theorem flip (s : Shore G A B) : Shore G B A :=
  ⟨s.size,s.total,s.high,s.apart.symm,(Finset.union_comm _ _).trans s.cover,s.right,s.left⟩

theorem sizes (s : Shore G A B) : A.card+B.card=m := by
  rw [←Finset.card_union_of_disjoint s.apart,s.cover,Finset.card_univ,Fintype.card_fin]

theorem bill (s : Shore G A B) : (defects G A B).card+G.edgeCount=A.card*B.card :=
  budget_identity G A B s.apart s.cover s.left s.right

theorem degree_contacts (s : Shore G A B) {x : Fin m} (hx : x∈A) :
    (contacts G B x).card=degree G x := by
  have same : contacts G B x=Finset.univ.filter (fun y=>G.Adj x y) := by
    ext y
    constructor
    · intro e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp e).2⟩
    intro e
    have edge := (Finset.mem_filter.mp e).2
    have both : y∈A∪B := s.cover ▸ Finset.mem_univ y
    have mem : y∈B := (Finset.mem_union.mp both).resolve_left (fun u=>s.left _ hx _ u edge)
    exact Finset.mem_filter.mpr ⟨mem,edge⟩
  have reorder : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    simp
  rw [same,←degree_set,degree]
  exact reorder.countP_eq _

theorem minSide (s : Shore G A B) : cutoff m≤A.card := by
  by_cases empty : B=∅
  · have zero : A.card*B.card=0 := by simp [empty]
    have price := bill s
    have total := s.total
    have size := s.size
    unfold target at total
    split_ifs at total <;> omega
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have part : contacts G A x ⊆ A := Finset.filter_subset _ _
  have up := Finset.card_le_card part
  rw [degree_contacts (flip s) hx] at up
  exact (s.high x).trans up

theorem small_order (s : Shore G A B) (eq : m=12) :
    5≤A.card ∧ 5≤B.card ∧ (defects G A B).card+3≤B.card := by
  have arith : ∀ a b : Fin 13,a.val+b.val=12→33≤a.val*b.val→
      5≤a.val ∧ 5≤b.val ∧ a.val*b.val+3≤b.val+33 := by decide +kernel
  have bound := sizes s
  have cost := bill s
  have low := s.total
  have price : target m=33 := by rw [eq];decide
  have h := arith ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by simp;omega) (by simp;omega)
  simp only at h
  omega

#print axioms small_order
end Erdos556External.C7CoreSides
