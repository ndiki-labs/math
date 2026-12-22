module
import all Erdos556External.HamiltonConnectedClosure
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Private Erdős #556 collaboration under Christian Hissibini.
A sparse complement and a minimum degree supply the admissible edges
for Hamiltonian closure with any prescribed endpoints. -/
namespace Erdos556External.HamiltonConnectedDeficit

open SimpleGraph Finset
open scoped Classical BigOperators
set_option autoImplicit false

universe u

theorem prescribed {V : Type u} [Fintype V] (G : SimpleGraph V)
    {delta : Nat} (positive : 1 ≤ delta) (size : 2 ≤ Fintype.card V)
    (minimum : ∀ v, delta ≤ G.degree v)
    (budget : ∀ a, delta ≤ a → 2*a ≤ Fintype.card V →
      2*Gᶜ.edgeFinset.card < (Fintype.card V-1-a)*a)
    (first last : V) (different : first ≠ last) :
    Nonempty (HamiltonConnectedOre.HamiltonOrder G first last size) := by
  classical
  apply HamiltonConnectedClosure.prescribed G size first last different
  intro H covered incomplete
  let score (total : Nat) :=
    ∃ x y : V, x ≠ y ∧ ¬H.Adj x y ∧ H.degree x ≤ H.degree y ∧
      H.degree x + H.degree y = total
  push Not at incomplete
  obtain ⟨s,t,apart,absent⟩ := incomplete
  have possible : ∃ total, score total := by
    by_cases ordered : H.degree s ≤ H.degree t
    · exact ⟨_,s,t,apart,absent,ordered,rfl⟩
    · exact ⟨_,t,s,apart.symm,fun adj => absent adj.symm,by omega,rfl⟩
  have bounded {total : Nat} (h : score total) : total ≤ 2*Fintype.card V := by
    obtain ⟨a,b,_,_,_,eq⟩ := h
    have aBound := H.degree_lt_card_verts a
    have bBound := H.degree_lt_card_verts b
    omega
  obtain ⟨total,eligible⟩ := possible
  let best := Nat.findGreatest score (2*Fintype.card V)
  have attained : score best := Nat.findGreatest_spec (bounded eligible) eligible
  have maximal {n : Nat} (h : score n) : n ≤ best := Nat.le_findGreatest (bounded h) h
  obtain ⟨x,y,unequal,missing,ordered,value⟩ := attained
  refine ⟨x,y,unequal,missing,?_⟩
  by_contra! small
  have minimumX := (minimum x).trans (degree_le_of_le covered : G.degree x ≤ H.degree x)
  have half : 2*(H.degree x) ≤ Fintype.card V := by omega
  have pay := budget (H.degree x) minimumX half
  have nonNeighbor {z : V} (hx : z ∈ Hᶜ.neighborFinset x) :
      H.degree z ≤ H.degree y := by
    have adjacent : Hᶜ.Adj x z := by simpa only [mem_neighborFinset] using hx
    have witness := (H.compl_adj x z).mp adjacent
    by_contra! excess
    have hid : score (H.degree x + H.degree z) :=
      ⟨x,z,witness.1,witness.2,by omega,rfl⟩
    have contradiction := maximal hid
    omega
  let N := Hᶜ.neighborFinset x
  have Ncard : N.card = Fintype.card V-1-H.degree x := by
    simp only [N,card_neighborFinset_eq_degree,degree_compl]
  have notMem : x ∉ N := by
    simp only [N,mem_neighborFinset]
    exact Hᶜ.loopless.irrefl x
  have each (z : V) (hz : z ∈ N) : H.degree x - 1 ≤ Hᶜ.degree z := by
    have zy := nonNeighbor hz
    rw [degree_compl]
    omega
  have sumBound : N.card * (H.degree x - 1) ≤ ∑ z ∈ N,Hᶜ.degree z := by
    rw [←Finset.sum_const_nat (f := fun _ : V => H.degree x-1) (s := N) (by simp)]
    exact Finset.sum_le_sum each
  have subset : insert x N ⊆ (univ : Finset V) := Finset.subset_univ _
  have totalBound := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun z => Hᶜ.degree z) subset (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert notMem,(Hᶜ).sum_degrees_eq_twice_card_edges] at totalBound
  have exactProduct : N.card * (H.degree x - 1) + Hᶜ.degree x = N.card * H.degree x := by
    have count : Hᶜ.degree x = N.card := (card_neighborFinset_eq_degree Hᶜ x).symm
    rw [count,←Nat.mul_succ]
    rw [show (H.degree x-1).succ=H.degree x by omega]
  have complement : Hᶜ ≤ Gᶜ := by
    intro a b h
    obtain ⟨unequal,absent⟩ := (H.compl_adj a b).mp h
    exact (G.compl_adj a b).mpr ⟨unequal,fun edge => absent (covered edge)⟩
  have complementEdges := Finset.card_le_card (edgeFinset_mono complement)
  rw [←Ncard,←exactProduct] at pay
  omega

#print axioms prescribed

end Erdos556External.HamiltonConnectedDeficit
