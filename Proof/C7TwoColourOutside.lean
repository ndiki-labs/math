module
import all C7TwoColourShoreRoutes

/-! The vertices outside an even rim each avoid the rim colour on one
whole shore. The resulting count is used with four clique vertices
and three vertices that are complete to those four. -/
namespace Erdos556External.C7TwoColourOutside

open C7BondyErdosShortening C7TwoColourShoreRoutes
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem other {x y : Bool} (h : x≠y) : x=(!y) := by
  cases x <;> cases y <;> simp_all

private def order : Fin 7 → Fin 4 ⊕ Fin 3
  | 0 => .inl 0
  | 1 => .inr 0
  | 2 => .inl 1
  | 3 => .inr 1
  | 4 => .inl 2
  | 5 => .inr 2
  | _ => .inl 3

private theorem order_inj : Function.Injective order := by decide +kernel

private theorem four_three {n : Nat} {c : Fin n→Fin n→Bool} (symm : Symmetric c)
    {shade : Bool} {K U : Finset (Fin n)} (apart : Disjoint K U) (clique : IsClique c shade K)
    (cut : ∀ a∈K,∀ b∈U,c a b=shade) (four : 4≤K.card) (three : 3≤U.card) : Mono c 7 shade := by
  classical
  let a (i : Fin 4) := (Finset.equivFin K).symm (Fin.castLEEmb four i)
  let b (i : Fin 3) := (Finset.equivFin U).symm (Fin.castLEEmb three i)
  have first : Function.Injective (fun i=> (a i).val) :=
    Subtype.val_injective.comp ((Finset.equivFin K).symm.injective.comp (Fin.castLEEmb four).injective)
  have second : Function.Injective (fun i=> (b i).val) :=
    Subtype.val_injective.comp ((Finset.equivFin U).symm.injective.comp (Fin.castLEEmb three).injective)
  let w := Sum.elim (fun i=>(a i).val) (fun i=>(b i).val)
  have one : Function.Injective w :=
    Sum.elim_injective.mpr ⟨first,second,fun i j h=>Finset.disjoint_left.mp apart (a i).property (h.symm ▸ (b j).property)⟩
  have forward (i : Fin 4) (j : Fin 3) : c (a i).val (b j).val=shade :=
    cut _ (a i).property _ (b j).property
  have backward (i : Fin 3) (j : Fin 4) : c (b i).val (a j).val=shade :=
    (symm _ _).trans (forward j i)
  refine ⟨w∘order,one.comp order_inj,?_⟩
  intro i
  fin_cases i
  · exact forward 0 0
  · exact backward 0 1
  · exact forward 1 1
  · exact backward 1 2
  · exact forward 2 2
  · exact backward 2 3
  exact clique _ (a 3).property _ (a 0).property (fun h=>(by decide : (3 : Fin 4)≠0) (first h))

private theorem many_complete {c : Fin 13→Fin 13→Bool} (symm : Symmetric c)
    {shade : Bool} {A U : Finset (Fin 13)} (apart : Disjoint A U) (clique : IsClique c shade A)
    (cut : ∀ x∈A,∀ y∈U,c x y=shade) (room : 4≤A.card) (total : 7≤A.card+U.card) :
    Mono c 7 shade := by
  classical
  obtain ⟨K,sub,four⟩ := Finset.exists_subset_card_eq room
  let T := (A\K)∪U
  have first : Disjoint (A\K) U := apart.mono (fun _ h=>(Finset.mem_sdiff.mp h).1) (fun _ h=>h)
  have size : T.card=A.card-4+U.card := by
    rw [show T=(A\K)∪U from rfl,Finset.card_union_of_disjoint first,Finset.card_sdiff_of_subset sub,four]
  have clean : Disjoint K T := by
    refine Finset.disjoint_left.mpr ?_
    intro x inK inT
    rcases Finset.mem_union.mp inT with h|h
    · exact (Finset.mem_sdiff.mp h).2 inK
    exact Finset.disjoint_left.mp apart (sub inK) h
  refine four_three symm clean (fun x hx y hy ne=>clique x (sub hx) y (sub hy) ne)
    ?_ (by omega) (by omega)
  intro x hx y hy
  rcases Finset.mem_union.mp hy with h|h
  · refine clique x (sub hx) y (Finset.mem_sdiff.mp h).1 ?_
    intro eq
    exact (Finset.mem_sdiff.mp h).2 (eq ▸ hx)
  exact cut x (sub hx) y h

theorem from_outside {c : Fin 13→Fin 13→Bool} (symm : Symmetric c) (shade : Bool)
    {A B : Finset (Fin 13)} (apart : Disjoint A B) {r : Nat}
    (aSize : A.card=r) (bSize : B.card=r) (room : 4≤r)
    (aClique : IsClique c (!shade) A) (bClique : IsClique c (!shade) B)
    (choose : ∀ w∉A∪B, (∀ x∈A,c w x≠shade) ∨ (∀ y∈B,c w y≠shade)) :
    Mono c 7 (!shade) := by
  classical
  let U := (Finset.univ : Finset (Fin 13))\(A∪B)
  let good (w : Fin 13) := ∀ x∈A,c w x≠shade
  let X := U.filter good
  let Y := U.filter (fun w=>¬good w)
  have count : X.card+Y.card=U.card := Finset.card_filter_add_card_filter_not good
  have outsideSize : U.card=13-(r+r) := by
    change ((Finset.univ : Finset (Fin 13))\(A∪B)).card=_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint apart,aSize,bSize]
    simp
  have totalRim : r+r≤13 := by
    have n := Finset.card_le_univ (A∪B)
    simpa [Finset.card_union_of_disjoint apart,aSize,bSize] using n
  have outsideX (x : Fin 13) (hx : x∈X) : x∉A∪B :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  have outsideY (x : Fin 13) (hx : x∈Y) : x∉A∪B :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
  by_cases one : 7≤r+X.card
  · refine many_complete (A:=A) (U:=X) symm (Finset.disjoint_left.mpr fun {_} hx hy=>outsideX _ hy (Finset.mem_union_left B hx))
       aClique ?_ (by omega) (by omega)
    intro x hx y hy
    rw [symm x y]
    have marked : good y := (Finset.mem_filter.mp hy).2
    exact other (marked x hx)
  refine many_complete (A:=B) (U:=Y) symm (Finset.disjoint_left.mpr fun {_} hx hy=>outsideY _ hy (Finset.mem_union_right A hx))
     bClique ?_ (by omega) (by omega)
  intro x hx y hy
  rw [symm x y]
  have side := (choose y (outsideY y hy)).resolve_left (Finset.mem_filter.mp hy).2
  exact other (side x hx)

#print axioms from_outside
end Erdos556External.C7TwoColourOutside
