module

import all SeparatorDeficitRank
import all EvenSeparatorHamiltonian

/-! Private Erdős #556 collaboration under Christian Hissibini.
A near-complete shore has a spanning rim and admits the cheapest cut vertices. -/
namespace Erdos556External.EvenSeparatorUniform

open RamseyC9 Finset EvenSeparatorInsertion
open scoped BigOperators
set_option autoImplicit false

private theorem rim_of_ore {n : Nat} (G : Graph n) (A : Finset (Fin n)) (size : 3≤A.card)
    (ore : ∀ x∈A,∀ y∈A,x≠y → ¬G.Adj x y →
      A.card+1≤G.degreeIn A.toList x+G.degreeIn A.toList y) :
    Nonempty (RimIn G A A.card) := by
  classical
  have link : ∃ x∈A,∃ y∈A,G.Adj x y := by
    by_contra! no
    obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (by omega : 1<A.card)
    have zero (u : Fin n) (hu : u∈A) : G.degreeIn A.toList u=0 :=
      CutEdgeBudget.degree_zero G A.toList u (fun w hw=>no u hu w (mem_toList.mp hw))
    have impossible := ore x hx y hy diff (no x hx y hy)
    rw [zero x hx,zero y hy] at impossible
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := link
  obtain ⟨R,_,_,_⟩ := EvenSeparatorHamiltonian.through_edge G A size ore x y hx hy xy
  exact ⟨R⟩

theorem by_deficit {n r : Nat} (G : Graph n) (A S : Finset (Fin n))
    (size : 3≤A.card) (disjoint : Disjoint A S) (enough : r≤S.card)
    {budget : Nat} (missEdges : (EdgeDeficitBudget.missing G).edgeCountIn A.toList+4≤A.card)
    (ledger : (∑ v∈S,(missed G A v).card)≤budget)
    (allowed : 2*(budget/(S.card-r+1))+r≤A.card) :
    ExteriorBlockReduction.ContainsExact G (A.card+r) := by
  classical
  obtain ⟨R⟩ := rim_of_ore G A size (EvenSeparatorHamiltonian.deficit_ore G A missEdges)
  let q := S.card-r
  obtain ⟨f,inside,rank⟩ := SeparatorDeficitRank.rank S (fun v=>(missed G A v).card)
  let tail : Fin r↪Fin S.card :=
    ⟨fun i=>⟨q+i.val,by have := i.isLt;dsimp [q];omega⟩,
     fun i j eq=>Fin.ext (by have h := congrArg Fin.val eq; change q+i.val=q+j.val at h;omega)⟩
  let g := tail.trans f
  let T := univ.map g
  have count : T.card=r := by rw [show T=univ.map g from rfl,card_map,card_univ,Fintype.card_fin]
  have inS : T⊆S := by
    intro v h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact inside (tail i)
  have sep : Disjoint A T := disjoint.mono_right inS
  have room (v : Fin n) (hv : v∈T) : 2*(missed G A v).card+T.card≤A.card := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    have h := (rank (tail i)).trans ledger
    change (q+i.val+1)*(missed G A (g i)).card≤budget at h
    have le : (q+1)*(missed G A (g i)).card≤budget :=
      (Nat.mul_le_mul_right _ (by omega : q+1≤q+i.val+1)).trans h
    have bound : (missed G A (g i)).card≤budget/(q+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<q+1)).mpr
      simpa only [Nat.mul_comm] using le
    rw [count]
    change 2*(budget/(q+1))+r≤A.card at allowed
    omega
  obtain ⟨C⟩ := insert_all G A T (by omega) sep R room
  have exactCycle := C.exact
  rwa [count] at exactCycle

#print axioms by_deficit
end Erdos556External.EvenSeparatorUniform
