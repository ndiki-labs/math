module
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-SEPARATIONS-ET-CHEMINS.md, green closure in T\X. An actual
edge u-v outside the reservoirs is closed through two distinct neighbours
in W, an order of m real vertices, and m-1 fresh common neighbours in R.
This constructs the prescribed order and all anchors; no abstract return
or already-open path is an input.
-/
namespace Erdos556External.ExteriorEdgeCycle

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives

theorem cycle_from_two_attachments {N m : Nat} (two : 2 ≤ m)
    (R family W : List (Fin N)) (distinctR : R.Nodup) (distinctFamily : family.Nodup)
    (distinctW : W.Nodup) (subset : W ⊆ family) (many : m ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (apart : ∀ w ∈ family,∀ r ∈ R,w ≠ r)
    (codegrees : ∀ w ∈ family,∀ z ∈ family,w ≠ z → m-1 ≤ (common R colour c w z).length)
    (u v : Fin N) (different : u ≠ v) (edge : colour u v=c)
    (outsideU : ∀ x ∈ family++R,u ≠ x) (outsideV : ∀ x ∈ family++R,v ≠ x)
    (degreeU : 2 ≤ (neighbours W colour c u).length)
    (degreeV : 2 ≤ (neighbours W colour c v).length) :
    MonochromaticCycle (2*m+1) colour := by
  let choices : Fin 2 → List (Fin N) :=
    fun i => if i.val=0 then neighbours W colour c u else neighbours W colour c v
  have nd : ∀ i,(choices i).Nodup := by
    intro i
    unfold choices
    split <;> exact distinctW.filter _
  have enough : ∀ i,2 ≤ (choices i).length := by
    intro i
    unfold choices
    split
    · exact degreeU
    · exact degreeV
  obtain ⟨chosen,chosenDistinct,chosenIn⟩ := select 2 choices nd enough
  have firstInfo : chosen 0 ∈ W ∧ colour u (chosen 0)=c := by
    have h := chosenIn 0
    change chosen 0 ∈ neighbours W colour c u at h
    exact ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  have lastInfo : chosen 1 ∈ W ∧ colour v (chosen 1)=c := by
    have h := chosenIn 1
    change chosen 1 ∈ neighbours W colour c v at h
    exact ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  have endsDifferent : chosen 0 ≠ chosen 1 := by
    intro same
    have impossible : (0 : Fin 2)=1 := chosenDistinct same
    have zeroOne : (0 : Nat)=1 := congrArg Fin.val impossible
    omega
  obtain ⟨order,distinct,size,orderSubset,first,last⟩ := UniformAlternating.prescribed_order family
    distinctFamily m two many (chosen 0) (chosen 1) (subset firstInfo.1) (subset lastInfo.1) endsDifferent
  obtain ⟨chain,witnessEq,anchorsIn⟩ := UniformAlternating.allocate_chain (by omega : 0 < m)
    R order distinctR distinct size colour symmetric c
    (fun w hw => apart w (orderSubset hw))
    (fun w hw z hz different => codegrees w (orderSubset hw) z (orderSubset hz) different)
  have chainFirst : chain.witness ⟨0,by omega⟩=chosen 0 := by
    rw [witnessEq]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have chainLast : chain.witness ⟨m-1,by omega⟩=chosen 1 := by
    rw [witnessEq]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size] using Option.some.inj last
  have chainInfo : ∀ i,chain.path.vertex i ∈ family++R := by
    intro i
    change OddReturn.alternatingVertex chain.witness chain.anchor i ∈ family++R
    unfold OddReturn.alternatingVertex
    split
    · rw [witnessEq]
      exact List.mem_append_left _ (orderSubset (List.getElem_mem (by omega)))
    · exact List.mem_append_right _ (anchorsIn _)
  have shortProof : Simple (fun x y => colour x y=c) [v,u] :=
    ⟨by simp [different,different.symm],.cons ((symmetric v u).trans edge) (.single u)⟩
  let short : OddWindows.Path (fun x y => colour x y=c) 2 := IndexedPaths.ofList [v,u] shortProof rfl
  have shortInfo : ∀ i,short.vertex i=v ∨ short.vertex i=u := by
    intro i
    have member : short.vertex i ∈ [v,u] := List.getElem_mem i.isLt
    simpa using member
  have disjoint : ∀ i j,chain.path.vertex i ≠ short.vertex j := by
    intro i j same
    rcases shortInfo j with vSame | uSame
    · exact outsideV _ (chainInfo i) (vSame.symm.trans same.symm)
    · exact outsideU _ (chainInfo i) (uSame.symm.trans same.symm)
  have exit : colour (chain.path.vertex ⟨2*m-1-1,by omega⟩) (short.vertex ⟨0,by omega⟩)=c := by
    have index : 2*m-1-1=2*m-2 := by omega
    simp only [index]
    rw [chain.last (by omega),chainLast]
    change colour (chosen 1) v=c
    exact (symmetric _ _).trans lastInfo.2
  have enter : colour (short.vertex ⟨2-1,by omega⟩) (chain.path.vertex ⟨0,by omega⟩)=c := by
    rw [chain.first (by omega),chainFirst]
    exact firstInfo.2
  have found := OddReturn.closePaths colour c (by omega) (by omega) chain.path short disjoint exit enter
  simpa only [show 2*m-1+2=2*m+1 by omega] using found

#check cycle_from_two_attachments
#print axioms cycle_from_two_attachments

end Erdos556External.ExteriorEdgeCycle
