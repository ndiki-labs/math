module
import all C13RimStableJoin
import all C12SpokeNormalization

/-! Christian Hissibini, private. The complement of two rim positions
contains four independent vertices on the shortest nine-cycle. -/
namespace Erdos556External.C13ZeroNine

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

private def positions (a : Fin 9) : Fin 4 ↪ Fin 9 :=
  ⟨fun i=>cycleStep a (2*i.val), by
    intro i j eq
    have hi:=i.isLt
    have hj:=j.isLt
    have indices : C12SpokeNormalization.idx a ⟨2*i.val,by omega⟩ =
        C12SpokeNormalization.idx a ⟨2*j.val,by omega⟩ := eq
    have equal := congrArg Fin.val ((C12SpokeNormalization.idx_bijection a).1 indices)
    change 2*i.val=2*j.val at equal
    exact Fin.ext (by omega)⟩

private theorem notIncident : ∀ a : Fin 9,∀ i j : Fin 4,
    Erdos556.next (positions a i)≠positions a j := by decide +kernel

private theorem clear_positions : ∀ p q : Fin 9,∃ a : Fin 9,
    ∀ i : Fin 4,positions a i≠p ∧ positions a i≠q := by decide +kernel

private theorem two_places (A : Finset (Fin 9)) (size : A.card≤2) :
    ∃ p q : Fin 9,∀ i∈A,i=p ∨ i=q := by
  classical
  by_cases empty : A=∅
  · exact ⟨0,0,fun i hi=>(Finset.notMem_empty i (empty ▸ hi)).elim⟩
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have erased : (A.erase p).card≤1 := by rw [Finset.card_erase_of_mem hp];omega
  by_cases only : A.erase p=∅
  · refine ⟨p,p,?_⟩
    intro i hi
    by_cases same : i=p
    · exact Or.inl same
    exact (Finset.notMem_empty i (only ▸ Finset.mem_erase.mpr ⟨same,hi⟩)).elim
  obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr only
  have singleton : {q}=(A.erase p) :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hq) (by simpa using erased)
  refine ⟨p,q,?_⟩
  intro i hi
  by_cases same : i=p
  · exact Or.inl same
  have inErase := Finset.mem_erase.mpr ⟨same,hi⟩
  rw [←singleton] at inErase
  exact Or.inr (Finset.mem_singleton.mp inErase)

private theorem withFour {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (stable : StableCap (relation G) 20)
    (U : Finset (Fin (n-9))) (independent : ∀ x∈U,∀ y∈U,¬(relation E.graph).Adj x y)
    (p q : Fin 9) (covers : ∀ x∈U,∀ i∈touches r (E.label x),i=p ∨ i=q) :
    U.card≤16 := by
  classical
  obtain ⟨a,clear⟩ := clear_positions p q
  let R : Finset (Fin 9) := Finset.univ.map (positions a)
  have rim : ∀ i∈R,∀ j∈R,G.adj (r.vertices i) (r.vertices j)=false := by
    intro i hi j hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    exact chord_absent G r (by decide) shorter _ _ (notIncident a u v) (notIncident a v u)
  have noCross : ∀ i∈R,∀ x∈U,i∉touches r (E.label x) := by
    intro i hi x hx attached
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    exact (covers x hx _ attached).elim (clear u).1 (clear u).2
  have bound := C13RimStableJoin.card_bound G r E stable R U rim independent noCross
  change (Finset.univ.map (positions a)).card+U.card≤20 at bound
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at bound
  omega

def withoutContacts {n : Nat} {G : Graph n} {r : Rim G 9} (E : Exterior G r)
    (U : Finset (Fin (n-9))) : Finset (Fin (n-9)) :=
  U.filter (fun x=>E.contact x=0)

theorem zero_cap {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (stable : StableCap (relation G) 20)
    (U : Finset (Fin (n-9))) (independent : ∀ x∈U,∀ y∈U,¬(relation E.graph).Adj x y) :
    (withoutContacts E U).card≤16 := by
  classical
  apply withFour G r E shorter stable (withoutContacts E U)
    (fun x hx y hy=>independent x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) 0 0
  intro x hx i hi
  have h := (Finset.mem_filter.mp hx).2
  change (touches r (E.label x)).card=0 at h
  rw [Finset.card_eq_zero.mp h] at hi
  exact (Finset.notMem_empty i hi).elim

theorem zero_cap_of_contact {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (stable : StableCap (relation G) 20)
    (U : Finset (Fin (n-9))) (independent : ∀ x∈U,∀ y∈U,¬(relation E.graph).Adj x y)
    (x : Fin (n-9)) (inU : x∈U) (positive : 0<E.contact x) :
    (withoutContacts E U).card≤15 := by
  classical
  have atMostTwo : E.contact x≤2 := E.cap (by decide) (by decide) shorter x
  obtain ⟨p,q,covers⟩ := two_places (touches r (E.label x)) atMostTwo
  let Z := withoutContacts E U
  have new : x∉Z := fun member=>Nat.ne_of_gt positive (Finset.mem_filter.mp member).2
  have within : insert x Z⊆U := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | present
    · exact inU
    exact (Finset.mem_filter.mp present).1
  have compact := withFour G r E shorter stable (insert x Z)
    (fun x hx y hy=>independent x (within hx) y (within hy)) p q (by
      intro y hy i attached
      rcases Finset.mem_insert.mp hy with rfl | old
      · exact covers i attached
      have empty := (Finset.mem_filter.mp old).2
      change (touches r (E.label y)).card=0 at empty
      rw [Finset.card_eq_zero.mp empty] at attached
      exact (Finset.notMem_empty i attached).elim)
  rw [Finset.card_insert_of_notMem new] at compact
  change Z.card≤15
  omega

#print axioms zero_cap
#print axioms zero_cap_of_contact
end Erdos556External.C13ZeroNine
