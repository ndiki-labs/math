module
import all Erdos556External.FourRowFans

/-! Christian Hissibini, private. Only the three nonconsecutive pairs
can have common neighbours when the exterior path cannot be extended.
Use their actual intersection sizes to recruit the required witnesses. -/
namespace Erdos556External.FourRowNonconsecutive

open scoped Classical

set_option autoImplicit false
universe u

structure Witnesses {V : Type u} (row : Fin 4 → V → Prop) (count : Nat) where
  first : Fin 4
  last : Fin 4
  gap : first.val+1<last.val
  vertices : Fin count → V
  distinct : Function.Injective vertices
  starts : ∀ r,row first (vertices r)
  ends : ∀ r,row last (vertices r)

theorem recruit {V : Type u} [Fintype V] (row : Fin 4 → V → Prop) (count : Nat)
    (positive : 1≤count)
    (disjoint : ∀ i j : Fin 4,i.val+1=j.val → ∀ v,¬(row i v ∧ row j v))
    (dense : Fintype.card V+3*(count-1)<
      Fintype.card {v // row 0 v}+Fintype.card {v // row 1 v}+
      Fintype.card {v // row 2 v}+Fintype.card {v // row 3 v}) :
    Nonempty (Witnesses row count) := by
  classical
  let S (i : Fin 4) : Finset V := Finset.univ.filter (row i)
  have edgeAt {i : Fin 4} {x : V} (inside : x∈S i) : row i x := (Finset.mem_filter.mp inside).2
  have empty (i j : Fin 4) (step : i.val+1=j.val) : (S i∩S j).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    have inside := Finset.mem_inter.mp member
    exact disjoint i j step x ⟨edgeAt inside.1,edgeAt inside.2⟩
  have somePair : ∃ i j : Fin 4,i.val+1<j.val ∧ count≤(S i∩S j).card := by
    by_contra absent
    have limit (i j : Fin 4) (ordered : i.val+1<j.val) : (S i∩S j).card≤count-1 := by
      by_contra upper
      exact absent ⟨i,j,ordered,by omega⟩
    have a := empty 0 1 (by decide)
    have b := empty 1 2 (by decide)
    have c := empty 2 3 (by decide)
    have d := limit 0 2 (by decide)
    have e := limit 0 3 (by decide)
    have f := limit 1 3 (by decide)
    have inequality :=
      (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
    have unionBound : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card V := Finset.card_le_univ _
    have rows (i : Fin 4) : Fintype.card {v // row i v}=(S i).card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) (row i)
    rw [rows 0,rows 1,rows 2,rows 3] at dense
    omega
  obtain ⟨i,j,ordered,room⟩ := somePair
  let Common := {v : V // v∈S i∩S j}
  have size : Fintype.card Common=(S i∩S j).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
  obtain ⟨choice⟩ : Nonempty (Fin count ↪ Common) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using room)
  let select (r : Fin count) := (choice r).val
  refine ⟨⟨i,j,ordered,select,fun _ _ same=>choice.injective (Subtype.ext same),?_,?_⟩⟩
  · intro r
    exact edgeAt (Finset.mem_inter.mp (choice r).property).1
  · intro r
    exact edgeAt (Finset.mem_inter.mp (choice r).property).2

#print axioms recruit

end Erdos556External.FourRowNonconsecutive
