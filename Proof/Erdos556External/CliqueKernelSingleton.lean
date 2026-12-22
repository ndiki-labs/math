module
import all Erdos556External.CliqueKernelWeakClass
import all Erdos556External.CliqueKernelFixedPath

/-! Private #556, Christian Hissibini.
r85 C11-STABLES, singleton-W branch, large-order variant. Recruit an
actual order beginning at w and ending at y, and all fresh right-side
anchors including the first small pool. Neither a matching nor a path
is supplied. The universal master is not asserted here.
-/
namespace Erdos556External.CliqueKernelSingleton
open Erdos556 CommonNeighbourPools CliqueKernelPreparation CliqueKernelWeakClass
set_option autoImplicit false

theorem weak_edge_cycle {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (small : W.W.length≤1) (w y : Fin N) (hw : w∈W.W) (hy : y∈P.Y)
    (edge : colour w y=red) : MonochromaticCycle (2*m+1) colour := by
  classical
  have yOrder := (W.singleton small).2
  have wIn := W.inside hw
  have yND := (List.nodup_append.mp P.partitionND).2.1
  have apartXY := (List.nodup_append.mp P.partitionND).2.2
  have wOut : w∉P.Y := by intro member;exact apartXY w wIn w member rfl
  have different : w≠y := apartXY w wIn y hy
  let family := w::P.Y
  have familyND : family.Nodup := List.nodup_cons.mpr ⟨wOut,yND⟩
  have room : m+1≤family.length := by simp only [family,List.length_cons,yOrder];omega
  obtain ⟨order,orderND,orderSize,orderInside,orderFirst,orderLast⟩ :=
    UniformAlternating.prescribed_order family familyND (m+1) (by omega) room w y
      (by simp [family]) (List.mem_cons_of_mem w hy) different
  let O := fun i : Fin (m+1) => order[i.val]'(by omega)
  have orderInjective : Function.Injective O := by
    intro i j eq
    exact Fin.ext (orderND.eq_of_getElem_eq _ _ eq)
  have firstO : O ⟨0,by omega⟩=w := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at orderFirst
    exact Option.some.inj orderFirst
  have lastO : O ⟨m,by omega⟩=y := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at orderLast
    simpa only [orderSize,Nat.add_sub_cancel] using Option.some.inj orderLast
  have inside : ∀ i,O i∈family := fun i => orderInside (List.getElem_mem _)
  have others : ∀ i : Fin (m+1),i.val≠0 → O i∈P.Y := by
    intro i nonzero
    rcases List.mem_cons.mp (inside i) with same|member
    · have sameIndex := congrArg Fin.val (orderInjective (same.trans firstO.symm))
      exact False.elim (nonzero sameIndex)
    · exact member
  have outside : ∀ i,∀ z∈P.reserves.right,O i≠z := by
    intro i z hz eq
    have inRemaining : O i∈P.reserves.remaining := by
      rcases List.mem_cons.mp (inside i) with same|member
      · exact same.symm ▸ P.xInside wIn
      · exact P.yInside member
    exact (P.reserves.remainingOutside _ inRemaining).2 (eq.symm ▸ P.reserves.rightInside hz)
  have pools : ∀ i : Fin ((m+1)-1),(if i.val=0 then 1 else (m+1)-1)≤
      (common P.reserves.right colour red (O ⟨i.val,by omega⟩) (O ⟨i.val+1,by omega⟩)).length := by
    intro i
    let nextIndex : Fin (m+1) := ⟨i.val+1,by have bound := i.isLt;omega⟩
    have nextNonzero : nextIndex.val≠0 := by change i.val+1≠0;omega
    have nextIn : O nextIndex∈P.Y := others nextIndex nextNonzero
    by_cases zero : i.val=0
    · have firstIndex : O ⟨i.val,by omega⟩=w := by
        have same : (⟨i.val,by omega⟩ : Fin (m+1))=⟨0,by omega⟩ := Fin.ext zero
        rw [same]
        exact firstO
      have bound := P.weakRight w wIn ((W.exactMembers w).mp hw).2 _ nextIn
      rw [ite_eq_left zero,firstIndex]
      change 1≤(common P.reserves.right colour red w (O nextIndex)).length
      omega
    · have bound := P.commonY _ (others ⟨i.val,by omega⟩ zero) _ nextIn
      simpa only [zero,ite_false,Nat.add_sub_cancel] using bound
  obtain ⟨chain,witnessEq,_⟩ := CliqueKernelFixedPath.allocate (by omega : 2≤m+1) colour symmetric red
    P.reserves.right P.reserves.rightND O orderInjective outside pools
  have closing : colour (chain.path.vertex ⟨(2*(m+1)-1)-1,by omega⟩)
      (chain.path.vertex ⟨0,by omega⟩)=red := by
    have tail : (2*(m+1)-1)-1=2*(m+1)-2 := by omega
    simp only [tail]
    rw [chain.last (by omega),chain.first (by omega)]
    simp only [witnessEq,Nat.add_sub_cancel,lastO,firstO]
    exact (symmetric y w).trans edge
  have actual := UniformAlternating.close_simple_path colour red (by omega) chain.path closing
  have size : 2*(m+1)-1=2*m+1 := by omega
  simpa only [size] using actual

theorem no_red_weak_to_y {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (small : W.W.length≤1) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ w∈W.W,∀ y∈P.Y,colour w y≠red := by
  intro w hw y hy edge
  exact cycleFree (weak_edge_cycle two colour symmetric red green blue A B P W small w y hw hy edge)

theorem no_red_inside_y {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (small : W.W.length≤1) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ u∈P.Y,∀ v∈P.Y,u≠v → colour u v≠red := by
  have yOrder := (W.singleton small).2
  have yND := (List.nodup_append.mp P.partitionND).2.1
  have outside : ∀ y∈P.Y,∀ z∈P.reserves.right,y≠z := by
    intro y hy z hz eq
    exact (P.reserves.remainingOutside y (P.yInside hy)).2 (eq.symm ▸ P.reserves.rightInside hz)
  exact CliqueForestRedPools.red_independent (by omega : 0<m) colour symmetric red
    P.reserves.right P.Y P.reserves.rightND yND (by omega) outside
    (fun u hu v hv _ => P.commonY u hu v hv) cycleFree

#print axioms Erdos556External.CliqueKernelSingleton.no_red_weak_to_y
#print axioms Erdos556External.CliqueKernelSingleton.no_red_inside_y
end Erdos556External.CliqueKernelSingleton
