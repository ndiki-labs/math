module
import all C7TenReturn
import all C7NoGift

namespace Erdos556External.C7TenGift
open Erdos556 RamseyC9 C7TenReturn
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem degreeBound (H : Graph 13) (ys : List (Fin 13)) (x : Fin 13) :
    H.degreeIn ys x ≤ ys.length := by
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter]
  exact List.length_filter_le _ _

private theorem three (H : Graph 13) (xs : List (Fin 13)) (small : xs.length≤3) :
    H.edgeCountIn xs≤3 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons y xs =>
      cases xs with
      | nil =>
        change H.degreeIn [y] x + 0 ≤ 3
        exact Nat.le_trans (degreeBound H [y] x) (by simp)
      | cons z xs =>
        cases xs with
        | nil =>
          change H.degreeIn [y,z] x + (H.degreeIn [z] y + 0) ≤ 3
          have a : H.degreeIn [y,z] x≤2 := degreeBound H [y,z] x
          have b : H.degreeIn [z] y≤1 := degreeBound H [z] y
          omega
        | cons w ws => simp at small; omega

private theorem empty (H : Graph 13) (xs : List (Fin 13))
    (free : ∀ x∈xs,∀ y∈xs,¬H.Adj x y) : H.edgeCountIn xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have before : H.degreeIn xs x=0 := by
      unfold Graph.degreeIn
      rw [List.countP_eq_length_filter,List.length_eq_zero_iff]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y inside
      obtain ⟨mem,adj⟩ := List.mem_filter.mp inside
      exact free _ (List.mem_cons_self) _ (List.mem_cons_of_mem _ mem) (of_decide_eq_true adj)
    change H.degreeIn xs x+H.edgeCountIn xs=0
    rw [before,ih (by
      intro u hu v hv
      exact free u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv))]
 
private theorem sparse (colour : Erdos556.EdgeColouring 25) (symm : ∀ x y,colour x y=colour y x)
    (red : Fin 3) (z : Fin 13 ↪ Fin 25) {A B : Finset (Fin 25)}
    (domain : ∀ i,z i∈A∪B) (size : B.card=3)
    (indep : Independent (colourGraph colour symm red) A)
    (thin : Thin (colourGraph colour symm red) A B) :
    (colourGraph (fun u v=>colour (z u) (z v)) (fun u v=>symm (z u) (z v)) red).edgeCount≤11 := by
  let G := colourGraph colour symm red
  let H := colourGraph (fun u v=>colour (z u) (z v)) (fun u v=>symm (z u) (z v)) red
  let X := (Finset.univ.filter fun i=>z i∉A).toList
  let Y := (Finset.univ.filter fun i=>z i∈A).toList
  have small : X.length≤3 := by simpa only [X,Finset.length_toList] using outside z domain size
  have onY (i) (h : i∈Y) : z i∈A := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
  have offX (i) (h : i∈X) : z i∉A := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
  have ndX : X.Nodup := Finset.nodup_toList _
  have ndY : Y.Nodup := Finset.nodup_toList _
  have mixed : (X++Y).Nodup :=
    List.nodup_append.mpr ⟨ndX,ndY,fun i hx j hy eq=>offX i hx (onY i (eq.symm ▸ hy))⟩
  have perm : (X++Y).Perm (List.finRange 13) := by
    apply (List.perm_ext_iff_of_nodup mixed (List.nodup_finRange 13)).mpr
    intro i
    by_cases t : z i∈A <;> simp [X,Y,t]
  have transfer (i j) (edge : H.Adj i j) : G.Adj (z i) (z j) := ⟨z.injective.ne edge.1,edge.2⟩
  have iso : H.edgeCountIn Y=0 :=
    empty H Y (fun u hu v hv e=>indep _ (onY _ hu) _ (onY _ hv) (transfer u v e))
  have cost (x) (mem : x∈X) : H.degreeIn Y x≤1 := by
    have yb := (Finset.mem_union.mp (domain x)).resolve_left (offX _ mem)
    unfold Graph.degreeIn
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup ndY)]
    refine le_trans ?_ (thin _ yb)
    apply Finset.card_le_card_of_injOn z
    · intro i hi
      obtain ⟨iy,edge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_filter.mpr ⟨onY _ iy,transfer x i (of_decide_eq_true edge)⟩
    exact z.injective.injOn
  have total (l : List (Fin 13)) (sub : ∀ i∈l,i∈X) : (l.map (H.degreeIn Y)).sum≤l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have a := cost x (sub _ List.mem_cons_self)
      have b := ih (fun y hy=>sub _ (List.mem_cons_of_mem _ hy))
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  change H.edgeCount≤11
  rw [←H.edgeCountIn_finRange,←H.edgeCountIn_perm perm,H.edgeCountIn_append,iso]
  have a := three H X small
  have b := total X (fun _ hx=>hx)
  omega

theorem noGift (colour : Erdos556.EdgeColouring 25) (symm : ∀ x y,colour x y=colour y x)
    (red : Fin 3) (free : ¬MonochromaticCycle 7 colour) :
    C7NoGift.NoGift (colourGraph colour symm red) := by
  intro A B enough size apart indep thin stop
  have count : 13≤(A∪B).card := by rw [Finset.card_union_of_disjoint apart];omega
  let z := pick (A∪B) count
  have domain : ∀ i,z i∈A∪B := picked _ count
  exact free (C7ScarceColourThirteen.from_witness colour symm red z
    (sparse colour symm red z domain size indep thin)
    (returns colour symm red z domain size indep thin stop))

#print axioms noGift
end Erdos556External.C7TenGift
