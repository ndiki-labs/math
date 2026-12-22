module
import all Erdos556External.HamiltonPathReversal
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Christian Hissibini, private. On a full vertex order with one
missing consecutive edge, endpoint degree sum above the vertex count
provides both real chords that repair the gap. -/
namespace Erdos556External.HamiltonPathGap

open SimpleGraph
set_option autoImplicit false
set_option warningAsError true
universe u

private theorem row_budget {V : Type u} [Fintype V] {n : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Fin n ≃ V) (v : V)
    (position : Fin (n-1) → Fin n) (missing : Fin n)
    (covers : ∀ j : Fin n,j=missing ∨ ∃ i,position i=j) :
    G.degree v ≤ ((Finset.univ : Finset (Fin (n-1))).filter
      (fun i => G.Adj v (f (position i)))).card+1 := by
  classical
  let row := (Finset.univ : Finset (Fin (n-1))).filter fun i=>G.Adj v (f (position i))
  let encoded := insert missing (row.image position)
  have valid : Set.MapsTo f.symm (G.neighborFinset v : Set V) (encoded : Set (Fin n)) := by
    intro w member
    have edge := (G.mem_neighborFinset v w).1 (show w∈G.neighborFinset v from member)
    change f.symm w∈encoded
    rcases covers (f.symm w) with missed | ⟨i,same⟩
    · exact Finset.mem_insert.mpr (Or.inl missed)
    have supported : i∈row := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simpa only [same,Equiv.apply_symm_apply] using edge
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,supported,same⟩))
  have count := Finset.card_le_card_of_injOn f.symm valid f.symm.injective.injOn
  rw [G.card_neighborFinset_eq_degree] at count
  change G.degree v≤(insert missing (row.image position)).card at count
  have insertCap := Finset.card_insert_le missing (row.image position)
  have imageCap : (row.image position).card≤row.card := Finset.card_image_le
  change G.degree v≤row.card+1
  omega

theorem repair {V : Type u} [Fintype V] {n gap : Nat} (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Fin n ≃ V) (gapRoom : gap+1<n)
    (large : n+1≤G.degree (f ⟨gap,by omega⟩)+G.degree (f ⟨gap+1,gapRoom⟩))
    (edge : ∀ i : Nat,∀ hi : i+1<n,i≠gap →
      G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)) :
    ∃ g : Fin n ≃ V,
      g ⟨0,by omega⟩=f ⟨0,by omega⟩ ∧
      g ⟨n-1,by omega⟩=f ⟨n-1,by omega⟩ ∧
      ∀ i : Nat,∀ hi : i+1<n,G.Adj (g ⟨i,by omega⟩) (g ⟨i+1,hi⟩) := by
  classical
  let u := f ⟨gap,by omega⟩
  let v := f ⟨gap+1,gapRoom⟩
  let pre (i : Fin (n-1)) : Fin n := ⟨i.val,by have := i.isLt;omega⟩
  let post (i : Fin (n-1)) : Fin n := ⟨i.val+1,by have := i.isLt;omega⟩
  let A : Finset (Fin (n-1)) := Finset.univ.filter fun i => G.Adj u (f (pre i))
  let B : Finset (Fin (n-1)) := Finset.univ.filter fun i => G.Adj v (f (post i))
  let g : Fin (n-1) := ⟨gap,by omega⟩
  have aCover (i : Fin n) : i=⟨n-1,by omega⟩ ∨ ∃ j,pre j=i := by
    by_cases inside : i.val<n-1
    · exact Or.inr ⟨⟨i.val,inside⟩,rfl⟩
    apply Or.inl
    apply Fin.ext
    change i.val=n-1
    have finite := i.isLt
    omega
  have bCover (i : Fin n) : i=⟨0,by omega⟩ ∨ ∃ j,post j=i := by
    by_cases atZero : i.val=0
    · exact Or.inl (Fin.ext atZero)
    have finite := i.isLt
    refine Or.inr ⟨⟨i.val-1, by omega⟩,Fin.ext ?_⟩
    change i.val-1+1=i.val
    omega
  have aBound : G.degree u≤A.card+1 := row_budget G f u pre _ aCover
  have bBound : G.degree v≤B.card+1 := row_budget G f v post _ bCover
  have notA : g∉A := by
    intro hx
    exact G.irrefl (show G.Adj u u from (Finset.mem_filter.mp hx).2)
  have notB : g∉B := by
    intro hx
    exact G.irrefl (show G.Adj v v from (Finset.mem_filter.mp hx).2)
  obtain ⟨j,inA,inB⟩ : ∃ j,j∈A ∧ j∈B := by
    by_contra! no
    have disjoint : Disjoint A B := Finset.disjoint_left.mpr (fun j a b => no j a b)
    have cap : A∪B⊆(Finset.univ : Finset (Fin (n-1))).erase g := by
      intro i occurs
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro same
      subst i
      exact (Finset.mem_union.mp occurs).elim notA notB
    have count := Finset.card_le_card cap
    rw [Finset.card_union_of_disjoint disjoint,Finset.card_erase_of_mem (Finset.mem_univ g),
      Finset.card_univ,Fintype.card_fin] at count
    change n+1≤G.degree u+G.degree v at large
    omega
  have jRoom : j.val+1<n := by have := j.isLt;omega
  have different : j.val≠gap := by
    intro same
    have index : j=g := Fin.ext same
    exact notA (index ▸ inA)
  have first : G.Adj u (f ⟨j.val,by omega⟩) := (Finset.mem_filter.mp inA).2
  have second : G.Adj v (f ⟨j.val+1,jRoom⟩) := (Finset.mem_filter.mp inB).2
  by_cases before : j.val<gap
  · exact HamiltonPathReversal.heal_gap G f ⟨before,gapRoom⟩ (Or.inr rfl)
      edge first.symm second.symm
  exact HamiltonPathReversal.heal_gap G f ⟨by omega,jRoom⟩ (Or.inl rfl) edge first second

#print axioms repair

end Erdos556External.HamiltonPathGap
