module

import all EvenSeparatorCycles
import all EvenSeparatorUniform
import all EvenSeparatorDeficit

/-! Private Erdős #556 collaboration under Christian Hissibini.
An actual separator pays for the exact cycle it would otherwise contain. -/
namespace Erdos556External.EvenSeparatorPaidCut

open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped BigOperators
set_option autoImplicit false

private theorem side_minimum {n : Nat} (G : Graph n) (A S B : List (Fin n)) {d : Nat}
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x) :
    ∀ x∈A,d-S.length≤G.degreeIn A x := by
  classical
  intro x hx
  have low := degree x hx
  have zero := CutEdgeBudget.degree_zero G B x (noCross x hx)
  rw [G.degreeIn_append,G.degreeIn_append,zero,Nat.add_zero] at low
  have bound : G.degreeIn S x≤S.length := List.countP_le_length
  omega

private theorem finite_side {n : Nat} (A S : List (Fin n)) (once : (A++S).Nodup) :
    A.toFinset.card=A.length ∧ S.toFinset.card=S.length ∧ Disjoint A.toFinset S.toFinset := by
  classical
  obtain ⟨one,two,apart⟩ := List.nodup_append.mp once
  refine ⟨List.toFinset_card_of_nodup one,List.toFinset_card_of_nodup two,disjoint_left.mpr ?_⟩
  intro x hx hy
  exact apart x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl

theorem by_rank {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d k budget capB : Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (side : 3≤A.length) (space : k+1≤S.length)
    (strong : A.length+1≤2*(d-S.length))
    (first : budget<(S.length-(k+1)+1)*(d-S.length))
    (remaining : ∀ j,1≤j → j<k+1 → 2*(budget/(S.length-(k+1)+j+1))+j<A.length)
    (right : G.edgeCountIn (S++B)≤capB)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G (A.length+(k+1))) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  have onceSides := (List.nodup_append.mp once).1
  obtain ⟨sizeA,sizeS,sep⟩ := finite_side A S onceSides
  have onceA := (List.nodup_append.mp onceSides).1
  have order : (A.toFinset.toList).Perm A := by
    apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList onceA).mpr
    intro x
    simp
  have internal (x : Fin n) (hx : x∈A.toFinset) : d-S.length≤G.degreeIn A.toFinset.toList x := by
    have agree : G.degreeIn A.toFinset.toList x=G.degreeIn A x := order.countP_eq _
    rw [agree]
    exact side_minimum G A S B noCross degree x (List.mem_toFinset.mp hx)
  apply EvenSeparatorDeficit.bound G A S B once noCross right
  by_contra! few
  unfold EvenSeparatorDeficit.deficit at few
  have cross : (∑ x∈S.toFinset,(missed G A.toFinset x).card)≤budget := by omega
  have found := EvenSeparatorCycles.by_rank (k:=k) G A.toFinset S.toFinset
    (by rwa [sizeA]) sep (by rwa [sizeS]) internal (by rwa [sizeA])
    cross (by rwa [sizeS]) (by simpa only [sizeA,sizeS] using remaining)
  exact avoid (sizeA ▸ found)

theorem by_deficit {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {r budget capB : Nat}
    (side : 3≤A.length) (space : r≤S.length)
    (small : budget+4≤A.length)
    (remaining : 2*(budget/(S.length-r+1))+r≤A.length)
    (right : G.edgeCountIn (S++B)≤capB)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G (A.length+r)) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  have onceSides := (List.nodup_append.mp once).1
  obtain ⟨sizeA,sizeS,sep⟩ := finite_side A S onceSides
  have onceA := (List.nodup_append.mp onceSides).1
  have order : (A.toFinset.toList).Perm A := by
    apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList onceA).mpr
    intro x
    simp
  apply EvenSeparatorDeficit.bound G A S B once noCross right
  by_contra! few
  unfold EvenSeparatorDeficit.deficit at few
  have cross : (∑ x∈S.toFinset,(missed G A.toFinset x).card)≤budget := by omega
  have inside : (EdgeDeficitBudget.missing G).edgeCountIn A.toFinset.toList+4≤A.toFinset.card := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm order,sizeA]
    omega
  have found := EvenSeparatorUniform.by_deficit (r:=r) G A.toFinset S.toFinset
    (by rwa [sizeA]) sep (by rwa [sizeS]) inside cross (by rwa [sizeA,sizeS])
  exact avoid (sizeA ▸ found)

#print axioms by_rank
#print axioms by_deficit
end Erdos556External.EvenSeparatorPaidCut
