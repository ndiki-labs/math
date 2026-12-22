module
public meta import Lean.PrivateName
import all C13PentagonTerminalView
import all C13PentagonAlignment

/-! Christian Hissibini, private. An eight-edge terminal path forbids two
double contacts to the same removed pentagon. -/
namespace Erdos556External.C13PentagonEightContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonAlignment (pair consecutive)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "stablePair%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonAlignment name.getId))

private theorem choose_arc : ∀ i j : Fin 5,(∃ a∈pair j,cycleStep a 3∈pair i) ∨
    (∃ a∈pair i,cycleStep a 3∈pair j) := by
  decide +kernel

private theorem row_pair {n : Nat} (G : Graph n) (r : Rim G 5)
    (shorter : MissingShorterOdd G 5) {x : Fin n} (outsideX : outside r x)
    (two : (touches r x).card=2) : ∃ i,pair i=touches r x := by
  apply (stablePair% Erdos556External.C13PentagonAlignment.pair_of_stable) _ two
  intro i hi j hj
  unfold consecutive
  apply Bool.or_eq_false_iff.mpr
  constructor
  · apply beq_eq_false_iff_ne.mpr
    intro same
    have gap := spoke_gap G r (by decide) (by decide) shorter x outsideX i
      (d:=1) (by decide) hi (same.symm ▸ hj)
    omega
  · apply beq_eq_false_iff_ne.mpr
    intro same
    have gap := spoke_gap G r (by decide) (by decide) shorter x outsideX j
      (d:=1) (by decide) hj (same.symm ▸ hi)
    omega

theorem closes {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range r.vertices) (Set.range label)) {x y : Fin m}
    (left : (touches r (label x)).card=2) (right : (touches r (label y)).card=2)
    (path : (relation (G.induced label label.injective)).SimplePath 8 x y) :
    G.ContainsCycle 13 := by
  have fresh (z : Fin m) : outside r (label z) := fun j equal=>
    Set.disjoint_left.mp apart ⟨j,equal⟩ ⟨z,rfl⟩
  obtain ⟨i,hi⟩ := row_pair G r shorter (fresh x) left
  obtain ⟨j,hj⟩ := row_pair G r shorter (fresh y) right
  obtain ⟨E,f,same⟩ := C13PentagonTerminalView.realize G r label shorter apart
  have joined {u v : Fin m} (anchor : Fin 5)
      (join : cycleStep anchor 3∈touches r (label u)) (close : anchor∈touches r (label v))
      (P : (relation (G.induced label label.injective)).SimplePath 8 u v) :
      G.ContainsCycle 13 := by
    have lifted : (relation (E.graph.induced f f.injective)).SimplePath 8 u v := by
      change (relation (G.induced (f.trans E.label) (f.trans E.label).injective)).SimplePath 8 u v
      rwa [same]
    have fromU : cycleStep anchor 3∈touches r (E.label (f u)) := by
      change _∈touches r ((f.trans E.label) u)
      rwa [same]
    have toV : anchor∈touches r (E.label (f v)) := by
      change _∈touches r ((f.trans E.label) v)
      rwa [same]
    exact C13ExteriorRimSplice.along_exterior G r E (by decide : 3<5) anchor
      (RamseyC9.Graph.SimplePath.liftInduced f f.injective lifted) fromU toV
  rcases choose_arc i j with ⟨anchor,byY,byX⟩ | ⟨anchor,byX,byY⟩
  · exact joined anchor (hi ▸ byX) (hj ▸ byY) path
  exact joined anchor (hj ▸ byY) (hi ▸ byX) path.reverse

theorem charge {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : Disjoint (Set.range r.vertices) (Set.range label)) (U : Finset (Fin m))
    (paths : ∀ x∈U,∀ y∈U,x≠y →
      Nonempty ((relation (G.induced label label.injective)).SimplePath 8 x y)) :
    (∑ x∈U,(touches r (label x)).card)≤U.card+1 := by
  classical
  let double := U.filter (fun x=>(touches r (label x)).card=2)
  have bound (x : Fin m) : (touches r (label x)).card≤2 :=
    at_most_two_contacts G r (by decide) (by decide) shorter _ (fun j equal=>
      Set.disjoint_left.mp apart ⟨j,equal⟩ ⟨x,rfl⟩)
  have one : double.card≤1 := by
    by_contra! two
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp two
    obtain ⟨P⟩ := paths x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 ne
    exact avoid (closes G r label shorter apart (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P)
  have each (x : Fin m) (hx : x∈U) : (touches r (label x)).card≤1+(if x∈double then 1 else 0) := by
    by_cases eq : (touches r (label x)).card=2
    · simp [double,hx,eq]
    · have h := bound x
      simp only [double,Finset.mem_filter,hx,true_and,ite_eq_right eq,Nat.add_zero]
      omega
  have total := Finset.sum_le_sum (s:=U) each
  have overlap : U.filter (fun x=>x∈double)=double := by
    ext x
    simp [double]
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
    ←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,overlap] at total
  omega

#print axioms closes
#print axioms charge
end Erdos556External.C13PentagonEightContacts
