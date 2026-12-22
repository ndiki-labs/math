module
public meta import Lean.PrivateName
import all C13DefectPacking

/-! Christian Hissibini, private. Mark the low-degree rows and columns
in the actual terminal cut. Their common missing edges are charged
at most once by subtracting the size of the intersection rectangle. -/
namespace Erdos556External.C13TerminalMarking

open RamseyC9 C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

macro "terminalMark%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

noncomputable def weak {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (floor : Nat) :
    Finset (Fin n) :=
  (side part c).filter (fun x=>G.degreeIn (sideList part (!c)) x<floor)

noncomputable def retained {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (floor : Nat) :
    Finset (Fin n) :=
  (side part c).filter (fun x=>floor≤G.degreeIn (sideList part (!c)) x)

theorem retained_card {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (floor : Nat) :
    (retained G part c floor).card=(side part c).card-(weak G part c floor).card := by
  classical
  have disjoint : Disjoint (weak G part c floor) (retained G part c floor) :=
    Finset.disjoint_left.mpr (by
      intro x hx hy
      exact Nat.not_le_of_lt (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have cover : weak G part c floor∪retained G part c floor=side part c := by
    ext x
    by_cases h : G.degreeIn (sideList part (!c)) x<floor
    · simp [weak,retained,h,Nat.not_le_of_lt h]
    simp [weak,retained,h,Nat.le_of_not_gt h]
  have count := Finset.card_union_of_disjoint disjoint
  rw [cover] at count
  omega

theorem bills {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y→part x≠part y) (c : Bool) (xFloor yFloor : Nat)
    (xFit : xFloor≤(side part (!c)).card) (yFit : yFloor≤(side part c).card) :
    let p := (weak G part c xFloor).card
    let q := (weak G part (!c) yFloor).card
    let da := p*((side part (!c)).card-xFloor+1)
    let db := q*((side part c).card-yFloor+1)
    max (max da db) (da+db-p*q)≤(side part c).card*(side part (!c)).card-G.edgeCount := by
  classical
  intro p q da db
  let A := weak G part c xFloor
  let B := weak G part (!c) yFloor
  have subsetA : A⊆side part c := Finset.filter_subset _ _
  have subsetB : B⊆side part (!c) := Finset.filter_subset _ _
  have each (d : Bool) (t : Nat) (fit : t≤(side part (!d)).card) (x : Fin n) (hx : x∈weak G part d t) :
      (side part (!d)).card-t+1≤(defects G part d x).card := by
    have eq := (terminalMark% Erdos556External.C13BipartiteDefects.row_total) G part d x
    have low := (Finset.mem_filter.mp hx).2
    omega
  have row := Finset.sum_le_sum (s:=A) (each c xFloor xFit)
  have col := Finset.sum_le_sum (s:=B) (each (!c) yFloor (by simpa using yFit))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at row col
  rw [Bool.not_not] at col
  change da≤∑ x∈A,(defects G part c x).card at row
  change db≤∑ y∈B,(defects G part (!c) y).card at col
  have rowSum := Finset.sum_le_sum_of_subset (f:=fun x=>(defects G part c x).card) subsetA
  have colSum := Finset.sum_le_sum_of_subset (f:=fun y=>(defects G part (!c) y).card) subsetB
  have rowClose := oriented G part proper c
  have colClose := oriented G part proper (!c)
  rw [Bool.not_not,Nat.mul_comm] at colClose
  have joint := C13DefectPacking.pays G part proper c A B ∅ ∅ subsetA subsetB
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) (by simp)
  simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero] at joint
  change _≤(side part c).card*(side part (!c)).card+p*q at joint
  exact max_le (max_le (by omega) (by omega)) (by omega)

#print axioms retained_card
#print axioms bills

end Erdos556External.C13TerminalMarking
