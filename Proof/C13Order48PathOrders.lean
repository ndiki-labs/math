module
public meta import Lean.PrivateName
import all C13LateTerminalPath
import all C13Order47AuxiliaryRoutes
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Recruit the even path used in the
order-48 ledger and handle the two-by-seven remainder separately. -/
namespace Erdos556External.C13Order48PathOrders

open RamseyC12 Erdos556.OddWindows
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side size_sum oriented defects sideList)
open C13BipartiteThreePath (neighbors neighbors_spec)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "order48Row%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

def ceiling (a b c : Nat) : Nat :=
  if a≤c then a*b else if a≤2*c then c*b else c*(a+b-2*c)

def parameters (a b e : Nat) : List Nat :=
  ((List.range a).filter (fun c=>decide (0<c ∧ ceiling a b c<e)))

def order (a b e : Nat) : Nat :=
  if a=2 ∧ b=7 ∧ 13≤e then 5 else
  ((parameters a b e).map (fun c=>2*c+2)).foldl max 1

private theorem max_attained (xs : List Nat) (s : Nat) :
    xs.foldl max s=s ∨ xs.foldl max s∈xs := by
  induction xs generalizing s with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
    rcases ih (max s x) with eq|mem
    · rcases le_total s x with h|h
      · exact Or.inr (List.mem_cons.mpr (Or.inl (eq.trans (max_eq_right h))))
      exact Or.inl (eq.trans (max_eq_left h))
    exact Or.inr (List.mem_cons.mpr (Or.inr mem))

private theorem tiny {m : Nat} (G : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (a : (side part c).card=2) (b : (side part (!c)).card=7) (dense : 13≤G.edgeCount) :
    Nonempty (Path (relation G).Adj 5) := by
  classical
  let H := relation G
  let S := side part c
  have countS : S.card=2 := a
  let label := S.equivFin.symm
  let x := (label ⟨0,by change 0<S.card;omega⟩).val
  let y := (label ⟨1,by change 1<S.card;omega⟩).val
  have hx : x∈S := (label _).property
  have hy : y∈S := (label _).property
  have xy : x≠y := by
    intro eq
    have h := label.injective (Subtype.ext eq)
    have h' := congrArg Fin.val h
    exact (by decide : ¬(0:Nat)=1) h'
  have sum := oriented H part proper c
  rw [edge_count G,a,b] at sum
  have dx := Finset.single_le_sum (s:=S) (fun v _=>Nat.zero_le (defects H part c v).card) hx
  have dy := Finset.single_le_sum (s:=S) (fun v _=>Nat.zero_le (defects H part c v).card) hy
  have xDeg := (order48Row% Erdos556External.C13BipartiteDefects.row_total) H part c x
  have yDeg := (order48Row% Erdos556External.C13BipartiteDefects.row_total) H part c y
  let A := neighbors H part c x
  let B := neighbors H part c y
  have aCard : A.card=H.degreeIn (sideList part (!c)) x := C13BipartiteThreePath.neighbors_card H part c x
  have bCard : B.card=H.degreeIn (sideList part (!c)) y := C13BipartiteThreePath.neighbors_card H part c y
  have small : (∑ v∈S,(defects H part c v).card)≤1 := by
    change G.edgeCount+(∑ v∈S,(defects H part c v).card)=2*7 at sum
    omega
  have sub : A∪B⊆side part (!c) := fun z hz=>(Finset.mem_union.mp hz).elim
    (fun h=>(neighbors_spec.mp h).1) (fun h=>(neighbors_spec.mp h).1)
  have union := (Finset.card_le_card sub).trans_eq b
  have both := Finset.card_union_add_card_inter A B
  rw [b] at xDeg yDeg
  have nx : 6≤A.card := by omega
  have ny : 6≤B.card := by omega
  have enough : 3≤(A∩B).card := by omega
  obtain ⟨C,subset,size⟩ := Finset.exists_subset_card_eq enough
  let choice : Fin 3 ≃ (↥C) := (finCongr size.symm).trans C.equivFin.symm
  let z (i : Fin 3) := (choice i).val
  have distinct : Function.Injective z := fun _ _ h=>choice.injective (Subtype.ext h)
  have xyAdj (i : Fin 3) : H.Adj x (z i) ∧ H.Adj y (z i) := by
    obtain ⟨first,last⟩ := Finset.mem_inter.mp (subset (choice i).property)
    exact ⟨(neighbors_spec.mp first).2,(neighbors_spec.mp last).2⟩
  have xDiff (i : Fin 3) : z i≠x := fun eq=>H.loopless x (eq ▸ (xyAdj i).1)
  have yDiff (i : Fin 3) : z i≠y := fun eq=>H.loopless y (eq ▸ (xyAdj i).2)
  let p : Fin 5→Fin m := ![z 0,x,z 1,y,z 2]
  have injective : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [p,xy,Ne.symm xy,xDiff,yDiff,Ne.symm (xDiff _),Ne.symm (yDiff _),distinct.eq_iff]
  refine ⟨⟨p,injective,?_⟩⟩
  intro i
  fin_cases i
  · exact H.symmetric (xyAdj 0).1
  · exact (xyAdj 1).1
  · exact H.symmetric (xyAdj 1).2
  exact (xyAdj 2).2

theorem recruit {m : Nat} (G : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (sorted : (side part c).card≤(side part (!c)).card) (positive : 0<m) :
    Nonempty (Path (relation G).Adj (order (side part c).card (side part (!c)).card G.edgeCount)) := by
  let a := (side part c).card
  let b := (side part (!c)).card
  change Nonempty (Path (relation G).Adj (order a b G.edgeCount))
  unfold order
  by_cases special : a=2 ∧ b=7 ∧ 13≤G.edgeCount
  · rw [ite_eq_left special]
    exact tiny G part c proper special.1 special.2.1 special.2.2
  rw [ite_eq_right special]
  rcases max_attained ((parameters a b G.edgeCount).map (fun c=>2*c+2)) 1 with h|h
  · rw [h]
    exact ⟨⟨fun _=>⟨0,positive⟩,fun _ _ _=>Subsingleton.elim _ _,fun j=>Fin.elim0 j⟩⟩
  obtain ⟨k,present,eq⟩ := List.mem_map.mp h
  rw [←eq]
  obtain ⟨_,checked⟩ := List.mem_filter.mp present
  obtain ⟨pos,dense⟩ := of_decide_eq_true checked
  refine C13LateTerminalPath.recruit G part c proper sorted k pos ?_
  change BipartiteComponentBudget.bound k a b<G.edgeCount
  unfold ceiling at dense
  unfold BipartiteComponentBudget.bound
  by_cases smallA : a≤k
  · rw [ite_eq_left smallA] at dense
    rw [ite_eq_left (by exact_mod_cast smallA : (a : ℚ)≤k)]
    exact_mod_cast dense
  rw [ite_eq_right smallA] at dense
  rw [ite_eq_right (by exact_mod_cast smallA : ¬(a : ℚ)≤k)]
  by_cases medium : a≤2*k
  · rw [ite_eq_left medium] at dense
    rw [ite_eq_left (by exact_mod_cast medium : (a : ℚ)≤2*(k : ℚ))]
    exact_mod_cast dense
  rw [ite_eq_right medium] at dense
  rw [ite_eq_right (by exact_mod_cast medium : ¬(a : ℚ)≤2*(k : ℚ))]
  have enough : 2*k≤a+b := by omega
  exact_mod_cast dense

#print axioms recruit
end Erdos556External.C13Order48PathOrders

