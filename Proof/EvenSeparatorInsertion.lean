module

import all Erdos556External.DenseCycleInsertion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

/-! Private Erdős #556 collaboration under Christian Hissibini.
Insert separator vertices into actual rim edges, keeping the vertex support. -/
namespace Erdos556External.EvenSeparatorInsertion

open RamseyC9 Finset
set_option autoImplicit false

noncomputable def missed {n : Nat} (G : Graph n) (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  by
    classical
    exact A.filter (fun u=>¬G.Adj v u)

theorem missed_iff {n : Nat} {G : Graph n} {A : Finset (Fin n)} {v u : Fin n} :
    u∈missed G A v ↔ u∈A ∧ ¬G.Adj v u := by
  classical
  exact mem_filter

structure RimIn {n : Nat} (G : Graph n) (V : Finset (Fin n)) (c : Nat) where
  vertices : Fin c ↪ Fin n
  within : ∀ i,vertices i∈V
  follows : ∀ i,G.Adj (vertices i) (vertices (cycleStep i 1))

theorem RimIn.exact {n c : Nat} {G : Graph n} {V : Finset (Fin n)}
    (R : RimIn G V c) : ExteriorBlockReduction.ContainsExact G c :=
  ⟨R.vertices,R.vertices.injective,R.follows⟩

theorem insert_at {n c : Nat} (G : Graph n) (V : Finset (Fin n)) (R : RimIn G V c)
    (pos : 1≤c) (v : Fin n) (outside : v∉V) (a : Fin c)
    (first : G.Adj v (R.vertices a))
    (last : G.Adj v (R.vertices (cycleStep a (c-1)))) :
    Nonempty (RimIn G (insert v V) (c+1)) := by
  let d := c-1
  have fits : d<c := by dsimp [d];omega
  let P := G.path_along_cycle R.vertices R.vertices.injective R.follows a fits
  let Q := P.snoc v
    (fun i eq=>outside (eq ▸ R.within (cycleStep a i.val)))
    (G.symmetric last)
  have support (i : Fin (d+1+1)) : Q.vertex i∈insert v V := by
    induction i using Fin.lastCases with
    | last =>
      rw [Q.last]
      exact mem_insert_self _ _
    | cast i =>
      have actual : Q.vertex i.castSucc=R.vertices (cycleStep a i.val) := by
        simp [Q,Graph.SimplePath.snoc,P,Graph.path_along_cycle]
      rw [actual]
      exact mem_insert_of_mem (R.within _)
  have result : Nonempty (RimIn G (insert v V) (d+1+1)) :=
    ⟨⟨⟨Q.vertex,Q.injective⟩,support,G.cycle_embedding_of_closed_path Q first⟩⟩
  have eq : d+1+1=c+1 := by dsimp [d];omega
  exact eq ▸ result

theorem insert_majority {n c : Nat} (G : Graph n) (V : Finset (Fin n)) (R : RimIn G V c)
    (pos : 1≤c) (v : Fin n) (outside : v∉V) (room : 2*(missed G V v).card<c) :
    Nonempty (RimIn G (insert v V) (c+1)) := by
  classical
  let U : Finset (Fin c) := univ.filter (fun i=>G.Adj v (R.vertices i))
  have inside {i : Fin c} : i∈U ↔ G.Adj v (R.vertices i) := by simp [U]
  have missingBound : Uᶜ.card≤(missed G V v).card := by
    have overlap : Uᶜ.map R.vertices⊆missed G V v := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      exact missed_iff.mpr ⟨R.within i,fun edge=>(mem_compl.mp hi) (inside.mpr edge)⟩
    simpa only [card_map] using card_le_card overlap
  rw [card_compl,Fintype.card_fin] at missingBound
  have upper := card_le_univ U
  rw [Fintype.card_fin] at upper
  have mass : c<2*U.card := by omega
  let d := c-1
  have fits : d<c := by dsimp [d];omega
  let shift (i : Fin c) := cycleStep i d
  have shiftOnce : Function.Injective shift := by
    intro a b same
    apply cycleRotation_injective (⟨d,fits⟩ : Fin c)
    simpa only [shift,cycleStep,Nat.add_comm] using same
  let E : Fin c↪Fin c := ⟨shift,shiftOnce⟩
  have good : ∃ a∈U,shift a∈U := by
    by_contra! none
    have dis : Disjoint U (U.map E) := by
      rw [disjoint_left]
      intro i hi hm
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hm
      exact none j hj hi
    have all := card_le_univ (U∪U.map E)
    rw [card_union_of_disjoint dis,card_map,Fintype.card_fin] at all
    omega
  obtain ⟨a,first,last⟩ := good
  exact insert_at G V R pos v outside a (inside.mp first) (inside.mp last)

theorem missed_union_le {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (v : Fin n) :
    (missed G (A∪B) v).card≤(missed G A v).card+B.card := by
  classical
  have cover : missed G (A∪B) v⊆missed G A v∪B := by
    intro x hx
    obtain ⟨mem,none⟩ := missed_iff.mp hx
    exact (mem_union.mp mem).elim (fun onA=>mem_union_left _ (missed_iff.mpr ⟨onA,none⟩))
      (mem_union_right _)
  exact (card_le_card cover).trans (card_union_le _ _)

theorem insert_all {n : Nat} (G : Graph n) (A B : Finset (Fin n))
    (positive : 1≤A.card) (disjoint : Disjoint A B) (R : RimIn G A A.card)
    (room : ∀ v∈B,2*(missed G A v).card+B.card≤A.card) :
    Nonempty (RimIn G (A∪B) (A.card+B.card)) := by
  classical
  by_cases empty : B=∅
  · subst B
    simpa using (show Nonempty (RimIn G A A.card) from ⟨R⟩)
  obtain ⟨v,inB⟩ := nonempty_iff_ne_empty.mpr empty
  let J := B.erase v
  have strict : J.card<B.card := card_erase_lt_of_mem inB
  have count : J.card+1=B.card := card_erase_add_one inB
  have included : J⊆B := erase_subset _ _
  have separation := disjoint.mono_right included
  have room' (w : Fin n) (inJ : w∈J) : 2*(missed G A w).card+J.card≤A.card := by
    have bound := room w (included inJ)
    omega
  obtain ⟨P⟩ := insert_all G A J positive separation R room'
  have outside : v∉A∪J := by
    intro h
    exact (mem_union.mp h).elim (fun a=>disjoint_left.mp disjoint a inB)
      (notMem_erase v B)
  have majority : 2*(missed G (A∪J) v).card<A.card+J.card := by
    have bound := missed_union_le G A J v
    have r := room v inB
    omega
  have result := insert_majority G (A∪J) P (by omega) v outside majority
  have cover : insert v (A∪J)=A∪B := by
    ext w
    by_cases same : w=v
    · subst w
      simp [inB]
    simp [J,same]
  rw [cover,Nat.add_assoc,count] at result
  exact result
termination_by B.card
decreasing_by exact strict

#print axioms insert_at
#print axioms insert_majority
#print axioms insert_all
end Erdos556External.EvenSeparatorInsertion
