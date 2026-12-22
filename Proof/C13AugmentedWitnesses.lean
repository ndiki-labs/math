module
import all C13AugmentedKernel
import all C13PathBlockBudget

/-! Christian Hissibini, private. A fresh witness attaches completely
to one of the two physical cliques of each augmented nucleus. -/
namespace Erdos556External.C13AugmentedWitnesses

open Erdos556 C13AugmentedKernel SimpleGraph
set_option autoImplicit false

theorem cycle_of_walk (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (c : Fin 3) {v : Fin 49} (P : (graph colour symm c).Walk v v) (cycle : P.IsCycle)
    (length : P.length=13) : MonochromaticCycle 13 colour := by
  let f (i : Fin 13) := P.getVert i.val
  refine ⟨f,?_,c,?_⟩
  · intro i j eq
    have ih : i.val∈{k | k≤P.length-1} := by change i.val≤P.length-1;omega
    have jh : j.val∈{k | k≤P.length-1} := by change j.val≤P.length-1;omega
    exact Fin.ext (cycle.getVert_injOn' ih jh eq)
  intro i
  have room : i.val<P.length := by rw [length];exact i.isLt
  have adjacent := P.adj_getVert_succ room
  have result : colour (P.getVert i.val) (P.getVert (i.val+1))=c := adjacent.2
  by_cases interior : i.val+1<13
  · have nextEq : (next i).val=i.val+1 := Nat.mod_eq_of_lt interior
    simpa only [f,nextEq] using result
  have last : i.val+1=P.length := by omega
  have nextEq : (next i).val=0 := by
    change (i.val+1)%13=0
    rw [last,length,Nat.mod_self]
  have close : P.getVert (i.val+1)=P.getVert 0 :=
    (congrArg P.getVert last).trans (P.getVert_length.trans P.getVert_zero.symm)
  simpa only [f,nextEq,close] using result

def clique {colour : EdgeColouring 49} {symm : ∀ x y,colour x y=colour y x}
    {outer inner : Fin 3} {base aux : Finset (Fin 49)}
    (K : Nucleus colour symm outer inner base aux) (flag : Bool) : Finset (Fin 49) :=
  if flag then K.large else K.small

theorem clique_subset {colour : EdgeColouring 49} {symm : ∀ x y,colour x y=colour y x}
    {outer inner : Fin 3} {base aux : Finset (Fin 49)}
    (K : Nucleus colour symm outer inner base aux) (flag : Bool) : clique K flag⊆base := by
  cases flag
  · exact K.smallBase
  exact K.largeBase

theorem inside {colour : EdgeColouring 49} {symm : ∀ x y,colour x y=colour y x}
    {outer inner : Fin 3} {base aux : Finset (Fin 49)}
    (K : Nucleus colour symm outer inner base aux) (flag : Bool) :
    ∀ x∈clique K flag,∀ y∈clique K flag,x≠y→colour x y=inner := by
  cases flag
  · exact K.insideSmall
  exact K.insideLarge

theorem choose (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (outer inner : Fin 3) {base aux : Finset (Fin 49)} (K : Nucleus colour symm outer inner base aux)
    (w : Fin 49) (fresh : w∉base∪aux) (paint : ∀ x∈base,colour w x=outer ∨ colour w x=inner)
    (no13 : ¬MonochromaticCycle 13 colour) :
    ∃ flag : Bool,∀ x∈clique K flag,colour w x=inner := by
  classical
  by_contra failed
  have missing (flag : Bool) : ∃ x∈clique K flag,colour w x≠inner := by
    by_contra! all
    exact failed ⟨flag,all⟩
  obtain ⟨x,hx,xOut⟩ := missing false
  obtain ⟨y,hy,yOut⟩ := missing true
  have xb : x∈base := K.smallBase hx
  have yb : y∈base := K.largeBase hy
  obtain ⟨i,rfl⟩ := K.smallFull x hx
  obtain ⟨j,rfl⟩ := K.largeFull y hy
  let H := graph colour symm outer
  have linkA : H.Adj w (K.cross.A i) :=
    ⟨fun eq=>fresh (eq.symm ▸ Finset.mem_union_left _ xb),(paint _ xb).resolve_right xOut⟩
  have linkB : H.Adj w (K.cross.B j) :=
    ⟨fun eq=>fresh (eq.symm ▸ Finset.mem_union_left _ yb),(paint _ yb).resolve_right yOut⟩
  obtain ⟨P,path,len,support⟩ := C13F0Transport.across K.cross i j
  have outside : w∉P.support := fun member=>fresh (K.inFull w (support w member))
  let Q := P.concat linkB.symm
  let C := Q.cons linkA
  have simple : Q.IsPath := (Walk.isPath_concat linkB.symm).mpr ⟨path,outside⟩
  have size : C.length=13 := by simp [C,Q,len]
  have cycle : C.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [C] using simple,by rw [size];decide⟩
  exact no13 (cycle_of_walk colour symm outer C cycle size)

theorem card_range {colour : EdgeColouring 49} {symm : ∀ x y,colour x y=colour y x}
    {outer inner : Fin 3} {base aux : Finset (Fin 49)}
    (K : Nucleus colour symm outer inner base aux) (flag : Bool) :
    4≤(clique K flag).card ∧ (clique K flag).card≤7 := by
  have upperA : K.small.card≤6 := by
    have sub : K.small⊆Finset.univ.map K.cross.A := by
      intro x hx
      obtain ⟨i,rfl⟩ := K.smallFull x hx
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simpa using Finset.card_le_card sub
  have upperB : K.large.card≤7 := by
    have sub : K.large⊆Finset.univ.map K.cross.B := by
      intro x hx
      obtain ⟨i,rfl⟩ := K.largeFull x hx
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simpa using Finset.card_le_card sub
  cases flag
  · change 4≤K.small.card ∧ K.small.card≤7
    exact ⟨K.smallMin,by omega⟩
  change 4≤K.large.card ∧ K.large.card≤7
  exact ⟨by have := K.largeMin;omega,upperB⟩

#print axioms cycle_of_walk
#print axioms choose
end Erdos556External.C13AugmentedWitnesses
