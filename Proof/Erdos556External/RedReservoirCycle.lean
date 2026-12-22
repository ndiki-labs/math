module
import all Erdos556External.RedReservoirBlocks
import all Erdos556External.SplitCliquePath

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md, "Un raccord à travers T quand d≤m".
Construct the actual red cycle through D,W,X. D is a clique, D-W complete,
each X vertex has two fresh W anchors. Remaining W vertices are separated
by remaining D vertices. No internal W or X edge is used or assumed.
-/
namespace Erdos556External.RedReservoirCycle

open Erdos556 CommonNeighbourPools DistinctRepresentatives

private theorem list_injective {N : Nat} (xs : List (Fin N)) (distinct : xs.Nodup) :
    Function.Injective (fun i : Fin xs.length => xs[i.val]) := by
  intro i j same
  exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)

private theorem fresh_remainder {N : Nat} (xs used : List (Fin N)) (distinct : xs.Nodup) :
    ∃ rest : List (Fin N),rest.Nodup ∧ rest.length=xs.length-used.length ∧
      ∀ x ∈ rest,x ∈ xs ∧ x ∉ used := by
  let rest := (available xs used).take (xs.length-used.length)
  have budget := available_budget xs used distinct
  have enough : xs.length-used.length ≤ (available xs used).length := by omega
  have freeDistinct : (available xs used).Nodup := distinct.filter _
  refine ⟨rest,freeDistinct.take,?_,?_⟩
  · simp only [rest,List.length_take,Nat.min_eq_left enough]
  · intro x hx
    exact (mem_available x xs used).mp (List.mem_of_mem_take hx)

theorem cycle {N ell : Nat} (positive : 0 < ell)
    (D W : List (Fin N)) (distinctD : D.Nodup) (distinctW : W.Nodup)
    (outside : ∀ d ∈ D,∀ w ∈ W,d ≠ w)
    (dRoom : ell+1 ≤ D.length) (wRoom : 2*ell ≤ W.length)
    (balance : W.length-2*ell ≤ D.length-ell)
    (X : Fin ell → Fin N) (xi : Function.Injective X)
    (outsideD : ∀ i,∀ d ∈ D,X i ≠ d) (outsideW : ∀ i,∀ w ∈ W,X i ≠ w)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (clique : ∀ d ∈ D,∀ e ∈ D,d ≠ e → colour d e=red)
    (cut : ∀ d ∈ D,∀ w ∈ W,colour d w=red)
    (degree : ∀ i,2*ell ≤ (neighbours W colour red (X i)).length) :
    MonochromaticCycle (D.length+W.length+ell) colour := by
  let separators : Fin ell → Fin N := fun i => D[i.val]'(by omega)
  have sepIn : ∀ i,separators i ∈ D := fun i => List.getElem_mem (by omega)
  have sepDistinct : Function.Injective separators := by
    intro i j same
    exact Fin.ext (distinctD.eq_of_getElem_eq (by omega) (by omega) same)
  obtain ⟨anchors,anchorDistinct,anchorIn,attached⟩ :=
    CliqueInsertionAnchors.recruit_pairs W distinctW X colour red degree
  obtain ⟨headPath,headPathEq⟩ := RedReservoirBlocks.form_path X separators anchors xi sepDistinct anchorDistinct
    (fun i j => outsideD i _ (sepIn j)) (fun i j => outsideW i _ (anchorIn j))
    (fun i j => outside _ (sepIn i) _ (anchorIn j)) colour symmetric red
    (fun i j => cut _ (sepIn i) _ (anchorIn j)) attached
  let usedD := List.ofFn separators
  let usedW := List.ofFn anchors
  have usedDSize : usedD.length=ell := List.length_ofFn
  have usedWSize : usedW.length=2*ell := List.length_ofFn
  obtain ⟨restD,restDistinctD,restSizeD,restInfoD⟩ := fresh_remainder D usedD distinctD
  obtain ⟨restW,restDistinctW,restSizeW,restInfoW⟩ := fresh_remainder W usedW distinctW
  rw [usedDSize] at restSizeD
  rw [usedWSize] at restSizeW
  have tailPositive : 0 < restD.length := by omega
  have tailRoom : restW.length ≤ restD.length := by omega
  let rd : Fin restD.length → Fin N := fun i => restD[i.val]
  let rw' : Fin restW.length → Fin N := fun i => restW[i.val]
  have rdIn : ∀ i,rd i ∈ restD := fun i => List.getElem_mem i.isLt
  have rwIn : ∀ i,rw' i ∈ restW := fun i => List.getElem_mem i.isLt
  have tailApart : ∀ i j,rd i ≠ rw' j :=
    fun i j => outside _ (restInfoD _ (rdIn i)).1 _ (restInfoW _ (rwIn j)).1
  obtain ⟨tail,tailEq⟩ := SplitCliquePath.form_path tailRoom rd rw'
    (list_injective restD restDistinctD) (list_injective restW restDistinctW) tailApart
    colour symmetric red
    (fun i j different => clique _ (restInfoD _ (rdIn i)).1 _ (restInfoD _ (rdIn j)).1
      (fun same => different (list_injective restD restDistinctD same)))
    (fun i j => cut _ (restInfoD _ (rdIn i)).1 _ (restInfoW _ (rwIn j)).1)
  have tailInfo : ∀ i,tail.vertex i ∈ restD ∨ tail.vertex i ∈ restW := by
    intro i
    rw [tailEq]
    unfold SplitCliquePath.vertex
    split
    · split
      · exact Or.inr (rwIn _)
      · exact Or.inl (rdIn _)
    · exact Or.inl (rdIn _)
  have sepFresh : ∀ i,∀ d ∈ restD,separators i ≠ d := by
    intro i d hd same
    exact (restInfoD d hd).2 (List.mem_ofFn.mpr ⟨i,same⟩)
  have anchorFresh : ∀ i,∀ w ∈ restW,anchors i ≠ w := by
    intro i w hw same
    exact (restInfoW w hw).2 (List.mem_ofFn.mpr ⟨i,same⟩)
  have disjoint : ∀ i j,headPath.vertex i ≠ tail.vertex j := by
    intro i j same
    have info := tailInfo j
    rw [headPathEq] at same
    unfold RedReservoirBlocks.vertex at same
    split at same
    · rcases info with hd | hw
      · exact outsideD _ _ (restInfoD _ hd).1 same
      · exact outsideW _ _ (restInfoW _ hw).1 same
    · split at same
      · rcases info with hd | hw
        · exact sepFresh _ _ hd same
        · exact outside _ (sepIn _) _ (restInfoW _ hw).1 same
      · rcases info with hd | hw
        · exact outside _ (restInfoD _ hd).1 _ (anchorIn _) same.symm
        · exact anchorFresh _ _ hw same
  have first : headPath.vertex ⟨0,by omega⟩=anchors ⟨0,by omega⟩ :=
    (headPathEq _).trans (RedReservoirBlocks.ends positive X separators anchors).1
  have last : headPath.vertex ⟨4*ell-1,by omega⟩=separators ⟨ell-1,by omega⟩ :=
    (headPathEq _).trans (RedReservoirBlocks.ends positive X separators anchors).2
  have exit : colour (headPath.vertex ⟨4*ell-1,by omega⟩)
      (tail.vertex ⟨0,by omega⟩)=red := by
    rw [last]
    rcases tailInfo ⟨0,by omega⟩ with hd | hw
    · exact clique _ (sepIn _) _ (restInfoD _ hd).1 (sepFresh _ _ hd)
    · exact cut _ (sepIn _) _ (restInfoW _ hw).1
  have enter : colour (tail.vertex ⟨restD.length+restW.length-1,by omega⟩)
      (headPath.vertex ⟨0,by omega⟩)=red := by
    rw [first,tailEq,SplitCliquePath.last tailPositive tailRoom rd rw']
    exact cut _ (restInfoD _ (rdIn _)).1 _ (anchorIn _)
  have found := OddReturn.closePaths colour red (by omega) (by omega) headPath tail disjoint exit enter
  simpa only [show 4*ell+(restD.length+restW.length)=D.length+W.length+ell by omega] using found

#check cycle
#print axioms cycle

end Erdos556External.RedReservoirCycle
