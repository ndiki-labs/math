module
public meta import Lean.PrivateName
import all C13BipartiteThreePathRectangular
import all C13BipartiteFivePath
import all C13GirthNineAnchors
import all C13DefectPacking
import Lean

/-! Christian Hissibini, private. Order 48, actual exterior cut.
Four low-degree attached vertices on the side of size 19 cannot
coexist with nineteen attached vertices on the other side. -/
namespace Erdos556External.C13NineOrder48Exception

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior
open C13BipartiteDefects
open C12ShortCircumference (relation)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "rowFact48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem excludes {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (forbidden : ¬G.ContainsCycle 13)
    (part : Fin (n-9)→Bool) (c : Bool)
    (proper : ∀ i j,(relation E.graph).Adj i j → part i≠part j)
    (aSize : (side part c).card=19) (bSize : (side part (!c)).card=20)
    (P Q : Finset (Fin (n-9))) (ps : P⊆side part c) (qs : Q⊆side part (!c))
    (four : P.card=4) (many : 19≤Q.card)
    (small : ∀ x∈P,(relation E.graph).degreeIn (sideList part (!c)) x≤9)
    (anchorP : ∀ x∈P,0<E.contact x) (anchorQ : ∀ y∈Q,0<E.contact y)
    (budget : 380≤(relation E.graph).edgeCount+46) : False := by
  classical
  let H := relation E.graph
  let debt := fun x => (defects H part c x).card
  have row (x : Fin (n-9)) (hx : x∈P) : 11≤debt x := by
    have all := (rowFact48% Erdos556External.C13BipartiteDefects.row_total) H part c x
    rw [bSize] at all
    have low := small x hx
    exact show 11≤(defects H part c x).card from by change H.degreeIn _ x≤9 at low;omega
  have total := oriented H part proper c
  rw [aSize,bSize] at total
  change H.edgeCount+(∑ x∈side part c,debt x)=380 at total
  change 380≤H.edgeCount+46 at budget
  have whole : 44≤∑ x∈P,debt x := by
    have sum := Finset.sum_le_sum (s:=P) row
    rw [Finset.sum_const,Nat.nsmul_eq_mul,four] at sum
    exact sum
  have dx (x : Fin (n-9)) (hx : x∈P) : 7≤H.degreeIn (sideList part (!c)) x := by
    have others : 33≤∑ z∈P.erase x,debt z := by
      have payment := Finset.sum_le_sum (s:=P.erase x)
        (fun z hz =>row z (Finset.mem_of_mem_erase hz))
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hx,four] at payment
      exact payment
    have pieces := Finset.sum_erase_add (s:=P) (f:=debt) hx
    have allowed := Finset.sum_le_sum_of_subset (f:=debt) ps
    have all := (rowFact48% Erdos556External.C13BipartiteDefects.row_total) H part c x
    rw [bSize] at all
    change H.degreeIn _ x+debt x=20 at all
    omega
  have dy (y : Fin (n-9)) (hy : y∈Q) : 13≤H.degreeIn (sideList part c) y := by
    have bill := C13DefectPacking.pays H part proper c P {y} ∅ ∅
      ps (Finset.singleton_subset_iff.mpr (qs hy))
      (Finset.empty_subset _) (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
      (fun x hx => False.elim (Finset.notMem_empty x hx))
    rw [aSize,bSize] at bill
    simp only [Finset.sum_singleton,Finset.card_singleton,Finset.card_empty,Nat.zero_mul,Nat.add_zero,
      Nat.mul_one,four] at bill
    change H.edgeCount+(∑ z∈P,debt z)+(defects H part (!c) y).card≤384 at bill
    have all := (rowFact48% Erdos556External.C13BipartiteDefects.row_total) H part (!c) y
    rw [Bool.not_not,aSize] at all
    omega
  have absent (x : Fin (n-9)) (hx : x∈P) (y : Fin (n-9)) (hy : y∈Q) : ¬H.Adj x y := by
    intro adjacent
    obtain ⟨P3⟩ := C13BipartiteThreePathRectangular.path_three H part proper c
      x y (ps hx) (qs hy) adjacent 7 13 (dx x hx) (dy y hy)
      (by rw [aSize,bSize];omega)
    obtain ⟨P5⟩ := C13BipartiteFivePath.path_five H part proper c x y (ps hx) (qs hy)
      10 7 (dx x hx) ((by decide : 7≤13).trans (dy y hy))
      (by rw [aSize,bSize];omega) (by rw [aSize,bSize];omega)
      (by rw [aSize,bSize];omega)
    exact C13GirthNineAnchors.no_edge_with_two_routes G r E shorter forbidden
      (anchorP x hx) (anchorQ y hy) P3 P5 adjacent
  have paid := rectangle_debt H part proper c P Q ps qs absent
  rw [aSize,bSize,four] at paid
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13NineOrder48Exception
