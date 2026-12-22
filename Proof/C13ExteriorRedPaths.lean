module
import all Erdos556External.CliqueKernelPaths
import all Erdos556External.CliqueForestRedPools
import all Erdos556External.SparseWeakAllocation

/-! Christian Hissibini, private. The two asymmetric C13 kernels
use the same red exterior routes with two individually small end pools. -/
namespace Erdos556External.C13ExteriorRedPaths

open Erdos556 CommonNeighbourPools DistinctRepresentatives
set_option autoImplicit false

private theorem pool_comm {N : Nat} (B : List (Fin N)) (colour : EdgeColouring N)
    (red : Fin 3) (u v : Fin N) : common B colour red u v=common B colour red v u := by
  unfold common
  simp only [Bool.and_comm]

theorem recruit {N g : Nat} (three : 3≤g) (ceiling : g≤7)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red : Fin 3) (B Z : List (Fin N)) (bND : B.Nodup) (zND : Z.Nodup)
    (room : g≤Z.length)
    {x y : Fin N} (different : x≠y) (xOut : x∉B) (yOut : y∉B)
    (apart : ∀ z∈Z,∀ b∈B,z≠b)
    (firstPool : ∀ z∈Z,2≤(common B colour red x z).length)
    (lastPool : ∀ z∈Z,2≤(common B colour red y z).length)
    (innerPools : ∀ u∈Z,∀ v∈Z,6≤(common B colour red u v).length) :
    ∃ p : OddWindows.Path (fun x y=>colour x y=red) (2*g-1),
      p.vertex ⟨0,by omega⟩=x ∧ p.vertex ⟨2*g-2,by omega⟩=y ∧
      ∀ i,p.vertex i=x ∨ p.vertex i=y ∨ p.vertex i∈Z ∨ p.vertex i∈B := by
  classical
  let free := available Z [x,y]
  let middle := free.take (g-2)
  have budget := available_budget Z [x,y] zND
  have stock : g-2≤free.length := by simp [free] at budget ⊢;omega
  have middleSize : middle.length=g-2 := by simp [middle,Nat.min_eq_left stock]
  have middleND : middle.Nodup := (zND.filter _).take
  have middleInside (z : Fin N) (hz : z∈middle) : z∈Z ∧ z≠x ∧ z≠y := by
    have mem := (mem_available z Z [x,y]).mp (List.mem_of_mem_take hz)
    exact ⟨mem.1,fun eq=>mem.2 (by simp [eq]),fun eq=>mem.2 (by simp [eq])⟩
  let order := x::(middle++[y])
  have nd : order.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hs
      rcases List.mem_append.mp hs with hm|hy
      · exact (middleInside x hm).2.1 rfl
      exact different (List.mem_singleton.mp hy)
    apply List.nodup_append.mpr
    refine ⟨middleND,by simp,?_⟩
    intro z hz v hv eq
    exact (middleInside z hz).2.2 (eq.trans (List.mem_singleton.mp hv))
  have size : order.length=g := by simp [order,middleSize];omega
  let W (i : Fin g) : Fin N := order[i.val]'(by rw [size];exact i.isLt)
  have wND : Function.Injective W := by
    intro i j eq
    let i' : Fin order.length := ⟨i.val,by rw [size];exact i.isLt⟩
    let j' : Fin order.length := ⟨j.val,by rw [size];exact j.isLt⟩
    have same : i'=j' := BoolDomainTransport.label_injective order nd eq
    exact Fin.ext (congrArg (fun k : Fin order.length=>k.val) same)
  have atFirst : W ⟨0,by omega⟩=x := rfl
  have atLast : W ⟨g-1,by omega⟩=y := by
    have index : g-1=middle.length+1 := by omega
    simp [W,order,index,List.getElem_append_right (by omega : middle.length≤middle.length)]
  have wInside (i : Fin g) : W i=x ∨ W i=y ∨ W i∈Z := by
    have mem : W i∈order := List.getElem_mem _
    rcases List.mem_cons.mp mem with first|rest
    · exact Or.inl first
    rcases List.mem_append.mp rest with mid|last
    · exact Or.inr (Or.inr (middleInside _ mid).1)
    exact Or.inr (Or.inl (List.mem_singleton.mp last))
  have internal (i : Fin g) (positive : 0<i.val) (beforeLast : i.val<g-1) : W i∈Z := by
    rcases wInside i with first|last|ok
    · have eq := wND (first.trans atFirst.symm)
      have index := congrArg Fin.val eq
      change i.val=0 at index
      omega
    · have eq := wND (last.trans atLast.symm)
      have index := congrArg Fin.val eq
      change i.val=g-1 at index
      omega
    exact ok
  let ends (j : Fin 2) : Fin (g-1) :=
    if j.val=0 then ⟨0,by omega⟩ else ⟨g-2,by omega⟩
  have endsND : Function.Injective ends := by
    intro i j eq
    have index := congrArg Fin.val eq
    apply Fin.ext
    simp only [ends] at index
    split at index <;> split at index <;> simp only [Fin.val_mk] at index <;> omega
  let choices (i : Fin (g-1)) :=
    common B colour red (W ⟨i.val,by omega⟩) (W ⟨i.val+1,by omega⟩)
  have endsRoom (j : Fin 2) : 2≤(choices (ends j)).length := by
    by_cases zero : j.val=0
    · simp only [choices,ends,if_pos zero]
      rw [atFirst]
      exact firstPool _ (internal ⟨1,by omega⟩ (by change 0<1; decide) (by change 1<g-1; omega))
    · simp only [choices,ends,if_neg zero]
      have index : (⟨g-2+1,by omega⟩ : Fin g)=⟨g-1,by omega⟩ := Fin.ext (by change g-2+1=g-1;omega)
      rw [index,atLast,pool_comm]
      exact lastPool _ (internal ⟨g-2,by omega⟩ (by change 0<g-2;omega) (by change g-2<g-1;omega))
  have insideRoom (i : Fin (g-1)) (other : ∀ j,ends j≠i) : g-1≤(choices i).length := by
    have before : i.val<g-2 := by
      by_contra! no
      exact other 1 (Fin.ext (by change g-2=i.val;omega))
    have after : 0<i.val := by
      by_contra! no
      exact other 0 (Fin.ext (by change 0=i.val;omega))
    exact (show g-1≤6 by omega).trans (innerPools _
      (internal ⟨i.val,by have := i.isLt;omega⟩ after (by change i.val<g-1; exact i.isLt)) _
      (internal ⟨i.val+1,by have := i.isLt;omega⟩ (by change 0<i.val+1;omega)
        (by change i.val+1<g-1;omega)))
  obtain ⟨anchor,distinct,selected⟩ := SparseWeakAllocation.select_sparse ends endsND choices []
    (fun _=>common_distinct _ _ _ _ _ bND) (by simpa using endsRoom) (by simpa using insideRoom)
  have onB (i : Fin (g-1)) : anchor i∈B := ((mem_common _ _ _ _ _ _).mp (selected i).1).1
  let chain : OddReturn.ReservedChain (fun x y=>colour x y=red) g :=
    { witness := W
      anchor := anchor
      witnessesDistinct := wND
      anchorsDistinct := distinct
      disjoint := fun i j=>by
        rcases wInside i with atX|atY|inside
        · exact fun eq=>xOut ((atX.symm.trans eq) ▸ onB j)
        · exact fun eq=>yOut ((atY.symm.trans eq) ▸ onB j)
        exact apart _ inside _ (onB j)
      enter := fun i=>(common_transition _ _ symmetric _ _ _ _ (selected i).1).1
      leave := fun i=>(common_transition _ _ symmetric _ _ _ _ (selected i).1).2 }
  refine ⟨chain.path,?_,?_,?_⟩
  · exact (chain.first (by omega)).trans atFirst
  · exact (chain.last (by omega)).trans atLast
  intro i
  change OddReturn.alternatingVertex chain.witness chain.anchor i=x ∨
    OddReturn.alternatingVertex chain.witness chain.anchor i=y ∨
    OddReturn.alternatingVertex chain.witness chain.anchor i∈Z ∨
    OddReturn.alternatingVertex chain.witness chain.anchor i∈B
  unfold OddReturn.alternatingVertex
  split
  · rcases wInside _ with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h))
  exact Or.inr (Or.inr (Or.inr (onB _)))

#print axioms recruit
end Erdos556External.C13ExteriorRedPaths
