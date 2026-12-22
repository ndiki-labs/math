module
import all Erdos556External.ExteriorBlockReduction
import all Erdos556External.BoolDomainTransport
import all RamseyC9.Stable15
import all RamseyC9.KopylovNine

/-! Private #556, Christian Hissibini. Necessary maximal-cycle bootstrap.
Only the sufficient bound9 is sought; no claim of the exact Ramsey number6.
Actual star leaves, matching obstruction and four-cycle orders are built.
WIP pending independent replay and admission.
-/
namespace Erdos556External.FourCycleBootstrap
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem cycle_from_four_edges {N : Nat} (G : Graph N) (q : Fin 4 → Fin N)
    (distinct : Function.Injective q) (e01 : G.Adj (q 0) (q 1)) (e12 : G.Adj (q 1) (q 2))
    (e23 : G.Adj (q 2) (q 3)) (e30 : G.Adj (q 3) (q 0)) : ContainsExact G 4 := by
  refine ⟨q,distinct,?_⟩
  intro i
  have bound := i.isLt
  by_cases first : i.val=0
  · have index : i=0 := Fin.ext first;rw [index];exact e01
  by_cases second : i.val=1
  · have index : i=1 := Fin.ext second;rw [index];exact e12
  by_cases third : i.val=2
  · have index : i=2 := Fin.ext third;rw [index];exact e23
  · have index : i=3 := Fin.ext (by omega);rw [index];exact e30

private def swap12 (i : Fin 4) : Fin 4 := if i=1 then 2 else if i=2 then 1 else i
private def swap23 (i : Fin 4) : Fin 4 := if i=2 then 3 else if i=3 then 2 else i
private def rotate123 (i : Fin 4) : Fin 4 := if i=1 then 2 else if i=2 then 3 else if i=3 then 1 else 0
-- These are fixed permutations of four POSITIONS, not graph enumeration.
private theorem swap12_injective : Function.Injective swap12 := by
  change ∀ i j : Fin 4,swap12 i=swap12 j → i=j
  decide
private theorem swap23_injective : Function.Injective swap23 := by
  change ∀ i j : Fin 4,swap23 i=swap23 j → i=j
  decide
private theorem rotate123_injective : Function.Injective rotate123 := by
  change ∀ i j : Fin 4,rotate123 i=rotate123 j → i=j
  decide

private theorem cycle_from_three_star_leaves {N : Nat} (G : Graph N) (centre : Fin N)
    (q : Fin 4 → Fin N) (distinct : Function.Injective q) (outside : ∀ i,q i≠centre)
    (star : ∀ i,G.Adj centre (q i)) (i j k : Fin 4)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (first : G.Adj (q i) (q j))
    (second : G.Adj (q i) (q k)) : ContainsExact G 4 := by
  let initial := Graph.SimplePath.one (star j)
  have freshI : ∀ p,initial.vertex p≠q i := by
    intro p equal
    change (if p.val=0 then centre else q j)=q i at equal
    split at equal
    · exact outside i equal.symm
    · exact ij (distinct equal.symm)
  let middle := initial.snoc (q i) freshI (G.symmetric first)
  have freshK : ∀ p,middle.vertex p≠q k := by
    intro p
    induction p using Fin.lastCases with
    | last =>
      change q i≠q k
      exact fun equal => ik (distinct equal)
    | cast p =>
      simp only [middle,Graph.SimplePath.snoc,Fin.lastCases_castSucc,initial,Graph.SimplePath.one]
      change (if p.val=0 then centre else q j)≠q k
      split
      · exact Ne.symm (outside k)
      · exact fun equal => jk (distinct equal)
  let full := middle.snoc (q k) freshK second
  exact ⟨full.vertex,full.injective,G.cycle_embedding_of_closed_path full (G.symmetric (star k))⟩

private theorem complement_of_matching_has_cycle {N : Nat} (G H : Graph N)
    (q : Fin 4 → Fin N) (distinct : Function.Injective q)
    (covers : ∀ i j,i≠j → G.Adj (q i) (q j) ∨ H.Adj (q i) (q j))
    (matching : ∀ i j k,i≠j → i≠k → j≠k → G.Adj (q i) (q j) → ¬G.Adj (q i) (q k)) :
    ContainsExact H 4 := by
  have force (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) (edge : G.Adj (q i) (q j)) :
      H.Adj (q i) (q k) := (covers i k ik).resolve_left (matching i j k ij ik jk edge)
  have alternate (e02 : H.Adj (q 0) (q 2)) (e21 : H.Adj (q 2) (q 1))
      (e13 : H.Adj (q 1) (q 3)) (e30 : H.Adj (q 3) (q 0)) : ContainsExact H 4 :=
    cycle_from_four_edges H (q ∘ swap12) (distinct.comp swap12_injective) e02 e21 e13 e30
  by_cases e01 : G.Adj (q 0) (q 1)
  · exact alternate (force 0 1 2 (by decide) (by decide) (by decide) e01)
      (H.symmetric (force 1 0 2 (by decide) (by decide) (by decide) (G.symmetric e01)))
      (force 1 0 3 (by decide) (by decide) (by decide) (G.symmetric e01))
      (H.symmetric (force 0 1 3 (by decide) (by decide) (by decide) e01))
  have h01 := (covers 0 1 (by decide)).resolve_left e01
  by_cases e23 : G.Adj (q 2) (q 3)
  · exact alternate (H.symmetric (force 2 3 0 (by decide) (by decide) (by decide) e23))
      (force 2 3 1 (by decide) (by decide) (by decide) e23)
      (H.symmetric (force 3 2 1 (by decide) (by decide) (by decide) (G.symmetric e23)))
      (force 3 2 0 (by decide) (by decide) (by decide) (G.symmetric e23))
  have h23 := (covers 2 3 (by decide)).resolve_left e23
  by_cases e12 : G.Adj (q 1) (q 2)
  · exact cycle_from_four_edges H (q ∘ swap23) (distinct.comp swap23_injective) h01
      (force 1 2 3 (by decide) (by decide) (by decide) e12) (H.symmetric h23)
      (force 2 1 0 (by decide) (by decide) (by decide) (G.symmetric e12))
  have h12 := (covers 1 2 (by decide)).resolve_left e12
  by_cases e03 : G.Adj (q 0) (q 3)
  · exact cycle_from_four_edges H (q ∘ rotate123) (distinct.comp rotate123_injective)
      (force 0 3 2 (by decide) (by decide) (by decide) e03) h23
      (force 3 0 1 (by decide) (by decide) (by decide) (G.symmetric e03)) (H.symmetric h01)
  have h03 := (covers 0 3 (by decide)).resolve_left e03
  exact cycle_from_four_edges H q distinct h01 h12 h23 (H.symmetric h03)

private theorem cycle_from_star {N : Nat} (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (centre : Fin N) (q : Fin 4 → Fin N) (distinct : Function.Injective q)
    (outside : ∀ i,q i≠centre) (star : ∀ i,G.Adj centre (q i)) :
    ContainsExact G 4 ∨ ContainsExact H 4 := by
  classical
  by_cases existsG : ContainsExact G 4
  · exact Or.inl existsG
  right
  apply complement_of_matching_has_cycle G H q distinct
    (fun i j different => covers _ _ (fun equal => different (distinct equal)))
  intro i j k ij ik jk first second
  exact existsG (cycle_from_three_star_leaves G centre q distinct outside star i j k ij ik jk first second)

private theorem choose_four (xs : List (Fin 8)) (distinct : xs.Nodup) (room : 4≤xs.length) :
    ∃ labels : Fin 4 → Fin 8,Function.Injective labels ∧ ∀ i,labels i∈xs := by
  let indices : Fin 4 → Fin xs.length := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt room⟩
  have indicesDistinct : Function.Injective indices := by
    intro i j equal
    have values := congrArg (fun q : Fin xs.length => q.val) equal
    exact Fin.ext values
  exact ⟨BoolDomainTransport.label xs ∘ indices,
    (BoolDomainTransport.label_injective xs distinct).comp indicesDistinct,fun i => List.getElem_mem _⟩

theorem four_cycle_from_order_at_least_nine {N : Nat} (nine : 9≤N) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ContainsExact G 4 ∨ ContainsExact H 4 := by
  classical
  let centre : Fin N := ⟨0,by omega⟩
  let leaves : Fin 8 → Fin N := fun i => ⟨i.val+1,by have := i.isLt;omega⟩
  have leavesDistinct : Function.Injective leaves := by
    intro i j equal
    have values := congrArg (fun q : Fin N => q.val) equal
    change i.val+1=j.val+1 at values
    exact Fin.ext (by omega)
  have leavesOutside (i) : leaves i≠centre := by
    intro equal
    have values := congrArg (fun q : Fin N => q.val) equal
    change i.val+1=0 at values
    omega
  let red := (List.finRange 8).filter fun i => decide (G.Adj centre (leaves i))
  let blue := (List.finRange 8).filter fun i => decide (¬G.Adj centre (leaves i))
  have redDistinct : red.Nodup := (List.nodup_finRange 8).filter _
  have blueDistinct : blue.Nodup := (List.nodup_finRange 8).filter _
  have partition : List.finRange 8⊆red++blue := by
    intro i inside
    by_cases edge : G.Adj centre (leaves i)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨inside,decide_eq_true edge⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨inside,decide_eq_true edge⟩)
  have mass := (List.nodup_finRange 8).length_le_of_subset partition
  simp only [List.length_finRange,List.length_append] at mass
  by_cases redRoom : 4≤red.length
  · obtain ⟨chosen,chosenDistinct,chosenIn⟩ := choose_four red redDistinct redRoom
    exact cycle_from_star G H covers centre (leaves ∘ chosen) (leavesDistinct.comp chosenDistinct)
      (fun i => leavesOutside _) (fun i => of_decide_eq_true (List.mem_filter.mp (chosenIn i)).2)
  · have blueRoom : 4≤blue.length := by omega
    obtain ⟨chosen,chosenDistinct,chosenIn⟩ := choose_four blue blueDistinct blueRoom
    have star : ∀ i,H.Adj centre (leaves (chosen i)) := by
      intro i
      have notRed : ¬G.Adj centre (leaves (chosen i)) := of_decide_eq_true (List.mem_filter.mp (chosenIn i)).2
      exact (covers centre _ (Ne.symm (leavesOutside _))).resolve_left notRed
    exact (cycle_from_star H G (fun x y different => (covers x y different).symm) centre
      (leaves ∘ chosen) (leavesDistinct.comp chosenDistinct) (fun i => leavesOutside _) star).symm

#check four_cycle_from_order_at_least_nine
#print axioms four_cycle_from_order_at_least_nine
end Erdos556External.FourCycleBootstrap
