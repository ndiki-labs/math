module
import all Erdos556External.CliqueInsertionAnchors
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md: t exterior vertices with2t clique
neighbours each can be inserted using globally disjoint pairs. Both empty
and nonempty leftover-clique cases are explicit. Cycle length is |R|+t.
-/
namespace Erdos556External.CliqueInsertion

open Erdos556 Erdos556Splices CommonNeighbourPools CliqueInsertionAnchors

private theorem clique_chain {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=c) :
    ∀ xs : List (Fin N),xs.Nodup → xs ⊆ vertices → Chain (fun x y => colour x y=c) xs := by
  intro xs
  induction xs with
  | nil => exact fun _ _ => .nil
  | cons x xs ih =>
    intro distinct subset
    cases xs with
    | nil => exact .single x
    | cons y ys =>
      have tailDistinct := (List.nodup_cons.mp distinct).2
      have tailSubset : y::ys ⊆ vertices := fun z hz => subset (List.mem_cons_of_mem x hz)
      exact .cons (clique x (subset (by simp)) y (subset (by simp))
        (fun same => (List.nodup_cons.mp distinct).1 (by simp [same]))) (ih tailDistinct tailSubset)

theorem clique_exact_cycle {N n : Nat} (three : 3 ≤ n)
    (vertices : List (Fin N)) (distinct : vertices.Nodup) (many : n ≤ vertices.length)
    (colour : EdgeColouring N) (c : Fin 3)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=c) :
    MonochromaticCycle n colour := by
  let chosen := vertices.take n
  have chosenDistinct : chosen.Nodup := distinct.take
  have size : chosen.length=n := by simp only [chosen,List.length_take,Nat.min_eq_left many]
  have subset : chosen ⊆ vertices := fun _ hx => List.mem_of_mem_take hx
  let path := IndexedPaths.ofList chosen
    ⟨chosenDistinct,clique_chain vertices colour c clique chosen chosenDistinct subset⟩ size
  apply UniformAlternating.close_simple_path colour c (by omega) path
  have member : ∀ i,path.vertex i ∈ vertices := fun i => subset (List.getElem_mem (by omega))
  apply clique _ (member _) _ (member _)
  intro same
  have indexSame : (⟨n-1,by omega⟩ : Fin n)=⟨0,by omega⟩ := path.injective same
  have impossible : n-1=0 := congrArg (fun i : Fin n => i.val) indexSame
  omega

theorem clique_length_lt {N n : Nat} (three : 3 ≤ n)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=c)
    (cycleFree : ¬ MonochromaticCycle n colour) : vertices.length < n := by
  apply Nat.lt_of_not_ge
  intro many
  exact cycleFree (clique_exact_cycle three vertices distinct many colour c clique)

theorem insert_cycle {N t : Nat} (positive : 0 < t)
    (vertices : List (Fin N)) (distinct : vertices.Nodup) (room : 2*t ≤ vertices.length)
    (W : Fin t → Fin N) (witnessDistinct : Function.Injective W)
    (outside : ∀ j,∀ x ∈ vertices,W j ≠ x)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=c)
    (degree : ∀ j,2*t ≤ (neighbours vertices colour c (W j)).length) :
    MonochromaticCycle (vertices.length+t) colour := by
  obtain ⟨anchors,anchorDistinct,anchorMember,attachments⟩ := recruit_pairs vertices distinct W colour c degree
  have apart : ∀ j i,W j ≠ anchors i := fun j i => outside j _ (anchorMember i)
  obtain ⟨path,same⟩ := triples_form_path vertices W anchors witnessDistinct anchorDistinct apart anchorMember
    colour symmetric c clique attachments
  let used := List.ofFn anchors
  have usedSize : used.length=2*t := List.length_ofFn
  have usedDistinct : used.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj equal
    have identical : anchors ⟨i,by omega⟩=anchors ⟨j,by omega⟩ := by
      simpa only [used,List.getElem_ofFn] using equal
    exact congrArg Fin.val (anchorDistinct identical)
  have budget := DistinctRepresentatives.available_budget vertices used distinct
  let rest := (DistinctRepresentatives.available vertices used).take (vertices.length-2*t)
  have availableDistinct : (DistinctRepresentatives.available vertices used).Nodup := distinct.filter _
  have restDistinct : rest.Nodup := availableDistinct.take
  have restSize : rest.length=vertices.length-2*t := by
    have enough : vertices.length-2*t ≤ (DistinctRepresentatives.available vertices used).length := by omega
    simp only [rest,List.length_take,Nat.min_eq_left enough]
  have restInfo : ∀ x,x ∈ rest → x ∈ vertices ∧ x ∉ used := by
    intro x hx
    exact (DistinctRepresentatives.mem_available x vertices used).mp (List.mem_of_mem_take hx)
  have restSubset : rest ⊆ vertices := fun x hx => (restInfo x hx).1
  have freshAnchor : ∀ i,∀ x ∈ rest,anchors i ≠ x := by
    intro i x hx equal
    exact (restInfo x hx).2 (List.mem_ofFn.mpr ⟨i,equal⟩)
  have first : path.vertex ⟨0,by omega⟩=anchors ⟨0,by omega⟩ :=
    (same _).trans (triples_ends positive W anchors).1
  have last : path.vertex ⟨3*t-1,by omega⟩=anchors ⟨2*t-1,by omega⟩ :=
    (same _).trans (triples_ends positive W anchors).2
  by_cases empty : rest.length=0
  · have closing : colour (path.vertex ⟨3*t-1,by omega⟩) (path.vertex ⟨0,by omega⟩)=c := by
      rw [last,first]
      apply clique _ (anchorMember _) _ (anchorMember _)
      intro equal
      have impossible : 2*t-1=0 := congrArg (fun i : Fin (2*t) => i.val) (anchorDistinct equal)
      omega
    have cycle := UniformAlternating.close_simple_path colour c (by omega) path closing
    simpa only [show 3*t=vertices.length+t by omega] using cycle
  · let tail := IndexedPaths.ofList rest ⟨restDistinct,clique_chain vertices colour c clique rest restDistinct restSubset⟩ rfl
    have tailMember : ∀ i,tail.vertex i ∈ rest := fun i => List.getElem_mem i.isLt
    have fresh : ∀ i j,path.vertex i ≠ tail.vertex j := by
      intro i j equal
      rw [same] at equal
      unfold tripleVertex at equal
      split at equal
      · exact outside _ _ (restSubset (tailMember j)) equal
      · exact freshAnchor _ _ (tailMember j) equal
    have exit : colour (path.vertex ⟨3*t-1,by omega⟩) (tail.vertex ⟨0,by omega⟩)=c := by
      rw [last]
      exact clique _ (anchorMember _) _ (restSubset (tailMember _)) (freshAnchor _ _ (tailMember _))
    have enter : colour (tail.vertex ⟨rest.length-1,by omega⟩) (path.vertex ⟨0,by omega⟩)=c := by
      rw [first]
      exact clique _ (restSubset (tailMember _)) _ (anchorMember _) (freshAnchor _ _ (tailMember _)).symm
    have cycle := OddReturn.closePaths colour c (by omega) (by omega) path tail fresh exit enter
    simpa only [show 3*t+rest.length=vertices.length+t by omega] using cycle

#check insert_cycle
#print axioms insert_cycle
#check clique_exact_cycle
#print axioms clique_exact_cycle
#check clique_length_lt
#print axioms clique_length_lt

end Erdos556External.CliqueInsertion
