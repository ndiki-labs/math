module
import all C13BipartiteThreePath
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Christian Hissibini, private. A prescribed path of five edges
in a dense bipartite cut. The inner edge avoids both endpoints and
both selected first neighbours. -/
namespace Erdos556External.C13BipartiteFivePath

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

private theorem row_partition {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (x : Fin n) :
    (neighbors G part c x).card+(defects G part c x).card=(side part (!c)).card := by
  classical
  have apart : Disjoint (neighbors G part c x) (defects G part c x) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact (defects_spec.mp hz).2 (neighbors_spec.mp hy).2
  have complete : neighbors G part c x∪defects G part c x=side part (!c) := by
    ext y
    by_cases edge : G.Adj x y <;> simp [neighbors_spec,defects_spec,edge]
  rw [←Finset.card_union_of_disjoint apart,complete]

private theorem high_neighbor {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool)
    (x y : Fin n) (want qty : Nat)
    (many : qty≤G.degreeIn (sideList part (!c)) x)
    (loss : (side part c).card*(side part (!c)).card <
      G.edgeCount+(qty-1)*((side part c).card-(want-1))) :
    ∃ z∈(neighbors G part c x).erase y,want≤G.degreeIn (sideList part c) z := by
  classical
  by_contra! ruled
  let U := (neighbors G part c x).erase y
  have fits : U⊆side part (!c) := fun z hz=>(neighbors_spec.mp (Finset.mem_erase.mp hz).2).1
  have sizeU : qty-1≤U.card := by
    have full := neighbors_card G part c x
    by_cases has : y∈neighbors G part c x
    · change qty-1≤((neighbors G part c x).erase y).card
      rw [Finset.card_erase_of_mem has,full]
      omega
    change qty-1≤((neighbors G part c x).erase y).card
    rw [Finset.erase_eq_of_notMem has,full]
    omega
  have debts (z : Fin n) (hz : z∈U) : (side part c).card-(want-1)≤(defects G part (!c) z).card := by
    have small := ruled z hz
    have total := row_partition G part (!c) z
    rw [neighbors_card,Bool.not_not] at total
    omega
  have owed := Finset.sum_le_sum (s:=U) debts
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at owed
  have installed := Finset.sum_le_sum_of_subset (f:=fun z=>(defects G part (!c) z).card) fits
  have lower := (Nat.mul_le_mul_right ((side part c).card-(want-1)) sizeU).trans (owed.trans installed)
  have exactTotal := oriented G part proper (!c)
  rw [Bool.not_not,Nat.mul_comm (side part (!c)).card] at exactTotal
  omega

theorem path_five {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool) (x y : Fin n)
    (left : x∈side part c) (right : y∈side part (!c))
    (want qty : Nat)
    (dx : qty≤G.degreeIn (sideList part (!c)) x)
    (dy : qty≤G.degreeIn (sideList part c) y)
    (leftRoom : (side part c).card*(side part (!c)).card <
      G.edgeCount+(qty-1)*((side part c).card-(want-1)))
    (rightRoom : (side part c).card*(side part (!c)).card <
      G.edgeCount+(qty-1)*((side part (!c)).card-(want-1)))
    (middleRoom : (side part c).card*(side part (!c)).card <
      G.edgeCount+(want-2)*(want-2)) :
    Nonempty (G.SimplePath 5 x y) := by
  classical
  obtain ⟨x1,hx1,hxDegrees⟩ := high_neighbor G part proper c x y want qty dx leftRoom
  obtain ⟨y1,hy1,hyDegrees⟩ := high_neighbor G part proper (!c) y x want qty
    (by simpa only [Bool.not_not] using dy)
    (by simpa only [Bool.not_not,Nat.mul_comm (side part (!c)).card] using rightRoom)
  let X := ((neighbors G part (!c) x1).erase x).erase y1
  let Y := ((neighbors G part c y1).erase y).erase x1
  have sizeAfter (T : Finset (Fin n)) (lo : want≤T.card) (a b : Fin n) :
      want-2≤((T.erase a).erase b).card := by
    have step (S : Finset (Fin n)) (x : Fin n) : S.card≤(S.erase x).card+1 := by
      by_cases present : x∈S
      · rw [Finset.card_erase_of_mem present];omega
      rw [Finset.erase_eq_of_notMem present];omega
    have h1 := step T a
    have h2 := step (T.erase a) b
    omega
  have xFit : want≤(neighbors G part (!c) x1).card := by
    simpa only [neighbors_card,Bool.not_not] using hxDegrees
  have xWidth : want-2≤X.card := sizeAfter _ xFit x y1
  have yFit : want≤(neighbors G part c y1).card := by
    simpa only [neighbors_card] using hyDegrees
  have yWidth : want-2≤Y.card := sizeAfter _ yFit y x1
  have inX : X⊆side part c := by
    intro a ha
    simpa only [Bool.not_not] using (neighbors_spec.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
  have inY : Y⊆side part (!c) := by
    intro a ha
    exact (neighbors_spec.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
  have linked : ∃ a∈X,∃ b∈Y,G.Adj a b := by
    by_contra! none
    have tooMany := rectangle_debt G part proper c X Y inX inY none
    exact (not_le_of_gt middleRoom) ((Nat.add_le_add_left (Nat.mul_le_mul xWidth yWidth) _).trans tooMany)
  obtain ⟨u,hu,v,hv,uv⟩ := linked
  have legX := neighbors_spec.mp (Finset.mem_erase.mp hx1).2
  have legY := neighbors_spec.mp (Finset.mem_erase.mp hy1).2
  have innerX := neighbors_spec.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
  have innerY := neighbors_spec.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
  have diff {a b : Fin n} (aLeft : a∈side part c) (bRight : b∈side part (!c)) : a≠b := by
    intro eq
    have both := ((member part c a).mp aLeft).symm.trans (eq ▸ (member part (!c) b).mp bRight)
    cases c <;> cases both
  have keepY : y1∈side part c := by simpa only [Bool.not_not] using legY.1
  have no01 := diff left legX.1
  have no02 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1.symm
  have no03 := diff left (inY hv)
  have no04 := (Finset.mem_erase.mp hy1).1.symm
  have no05 := diff left right
  have no12 := (diff (inX hu) legX.1).symm
  have no13 := (Finset.mem_erase.mp hv).1.symm
  have no14 := (diff keepY legX.1).symm
  have no15 := (Finset.mem_erase.mp hx1).1
  have no23 := diff (inX hu) (inY hv)
  have no24 := (Finset.mem_erase.mp hu).1
  have no25 := diff (inX hu) right
  have no34 := (diff keepY (inY hv)).symm
  have no35 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
  have no45 := diff keepY right
  let labels : Fin 6→Fin n := ![x,x1,u,v,y1,y]
  have distinct : Function.Injective labels := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [labels] at eq <;>
      first | rfl | exfalso; solve
        | exact no01 eq | exact no02 eq | exact no03 eq | exact no04 eq | exact no05 eq
        | exact no12 eq | exact no13 eq | exact no14 eq | exact no15 eq | exact no23 eq
        | exact no24 eq | exact no25 eq | exact no34 eq | exact no35 eq | exact no45 eq
        | exact no01 eq.symm | exact no02 eq.symm | exact no03 eq.symm | exact no04 eq.symm | exact no05 eq.symm
        | exact no12 eq.symm | exact no13 eq.symm | exact no14 eq.symm | exact no15 eq.symm | exact no23 eq.symm
        | exact no24 eq.symm | exact no25 eq.symm | exact no34 eq.symm | exact no35 eq.symm | exact no45 eq.symm
  refine ⟨⟨labels,distinct,rfl,rfl,?_⟩⟩
  intro i
  fin_cases i
  · exact legX.2
  · exact innerX.2
  · exact uv
  · exact G.symmetric innerY.2
  exact G.symmetric legY.2

set_option pp.fullNames true in
#check @path_five
#print axioms path_five

end Erdos556External.C13BipartiteFivePath
