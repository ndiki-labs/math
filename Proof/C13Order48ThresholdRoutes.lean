module
public meta import Lean.PrivateName
import all C13Order48ReadyNeighbors
import all C13Order47AuxiliaryRoutes

/-! Christian Hissibini, private. Nested degree thresholds and the
opposite returns required for the high-defect two-pentagon ledger. -/
namespace Erdos556External.C13Order48ThresholdRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open C13TerminalMarking (retained weak retained_card)
open C13Order46ShoreRoutes (marked_loss)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "threshold48Row%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "threshold48Erase%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

def cost (b h u p r : Nat) : Nat := p*(h+1)+r*(b-u+1-(h+1))

theorem cutoff {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (h u : Nat) (positive : h+2≤u) (available : u≤(side part (!c)).card-h) :
    let b := (side part (!c)).card
    let D := weak H part c (b-h)
    let E := weak H part c u
    E⊆D ∧ cost b h u D.card E.card≤∑ x∈D,(defects H part c x).card := by
  classical
  let b := (side part (!c)).card
  let D := weak H part c (b-h)
  let E := weak H part c u
  let debt (x : Fin m) := (defects H part c x).card
  change u≤b-h at available
  have nested : E⊆D := fun x hx=>let ⟨hs,low⟩:=Finset.mem_filter.mp hx
    Finset.mem_filter.mpr ⟨hs,low.trans_le available⟩
  refine ⟨nested,?_⟩
  have lowD (x : Fin m) (hx : x∈D\E) : h+1≤debt x := by
    have small : H.degreeIn (sideList part (!c)) x<b-h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have row := (threshold48Row% Erdos556External.C13BipartiteDefects.row_total) H part c x
    change _+debt x=b at row
    omega
  have lowE (x : Fin m) (hx : x∈E) : b-u+1≤debt x := by
    have small : H.degreeIn (sideList part (!c)) x<u := (Finset.mem_filter.mp hx).2
    have row := (threshold48Row% Erdos556External.C13BipartiteDefects.row_total) H part c x
    change _+debt x=b at row
    omega
  have first := Finset.sum_le_sum (s:=D\E) lowD
  have second := Finset.sum_le_sum (s:=E) lowE
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_sdiff_of_subset nested] at first
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at second
  have divided := Finset.sum_sdiff (s₁:=E) (s₂:=D) (f:=debt) nested
  change cost b h u D.card E.card≤∑ x∈D,debt x
  unfold cost
  have identity :
      (D.card-E.card)*(h+1)+E.card*(b-u+1)=D.card*(h+1)+E.card*(b-u+1-(h+1)) := by
    rw [Nat.mul_sub_right_distrib,Nat.mul_sub_left_distrib]
    have room : E.card≤D.card := Finset.card_le_card nested
    have upper := Nat.mul_le_mul_right (h+1) room
    have lower := Nat.mul_le_mul_left E.card (show h+1≤b-u+1 by omega)
    omega
  rw [←identity]
  omega

theorem across_from {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (A : Finset (Fin m)) (subA : A⊆side part c) (h v : Nat)
    (loss : ∀ z∈A,(defects H part c z).card≤h)
    (common : 2*h+6≤(side part (!c)).card)
    (room : 6≤A.card) (lastRoom : (side part c).card-v+2≤A.card)
    {x y : Fin m} (hx : x∈side part c) (hy : y∈side part (!c))
    (dx : h+2≤H.degreeIn (sideList part (!c)) x)
    (dy : v≤H.degreeIn (sideList part c) y) :
    ∀ l,3≤l → l≤11 → l%2=1 → Nonempty (H.SimplePath l x y) := by
  classical
  let Y := neighbors H part (!c) y
  have ySub : Y⊆side part c := fun z hz=>by simpa only [Bool.not_not] using (neighbors_spec.mp hz).1
  have yCount : Y.card=H.degreeIn (sideList part c) y := by
    simpa only [Bool.not_not] using neighbors_card H part (!c) y
  have combined : (A∪Y).card≤(side part c).card := Finset.card_le_card (Finset.union_subset subA ySub)
  have exact := Finset.card_union_add_card_inter A Y
  have two : 2≤(A∩Y).card := by omega
  have erase := (threshold48Erase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A∩Y) x
  obtain ⟨z,onZ⟩ := Finset.card_pos.mp (by omega : 0<((A∩Y).erase x).card)
  obtain ⟨ne,both⟩ := Finset.mem_erase.mp onZ
  obtain ⟨zA,zY⟩ := Finset.mem_inter.mp both
  let S := (A.erase x).erase z
  have first := (threshold48Erase% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
  have last : (A.erase x).card≤S.card+1 :=
    (threshold48Erase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) z
  have spare : 4≤S.card := by omega
  have placed (u : Fin m) (hu : u∈S) : u∈A ∧ u≠x ∧ u≠z := by
    obtain ⟨uZ,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨uX,hu⟩ := Finset.mem_erase.mp hu
    exact ⟨hu,uX,uZ⟩
  let b := (side part (!c)).card
  have aux (u : Fin m) (hu : u∈A) : b≤H.degreeIn (sideList part (!c)) u+h := by
    have pay := loss u hu
    have exact := (threshold48Row% Erdos556External.C13BipartiteDefects.row_total) H part c u
    change _+_=b at exact
    omega
  have zDeg := aux z zA
  intro l lo hi parity
  let j := (l-3)/2
  have len : l=2*(j+1)+1 := by dsimp [j];omega
  have jRoom : j≤S.card := by dsimp [j];omega
  rw [len]
  apply C13FreshCommonNeighbours.from_shore_pool H part c j x z y hx (subA zA) hy ne.symm
    (H.symmetric (neighbors_spec.mp zY).2) S jRoom
    (fun u hu=>subA (placed u hu).1) (fun u hu=>(placed u hu).2)
  · change b+2≤_
    omega
  · intro u hu
    have uDeg := aux u (placed u hu).1
    change b+2≤_
    omega
  · intro u hu
    have uDeg := aux u (placed u hu).1
    change b+j+2≤_
    change 2*h+6≤b at common
    dsimp [j]
    omega
  intro u hu v hv
  have uDeg := aux u (placed u hu).1
  have vDeg := aux v (placed v hv).1
  change b+j+2≤_
  change 2*h+6≤b at common
  dsimp [j]
  omega

#print axioms cutoff
#print axioms across_from
end Erdos556External.C13Order48ThresholdRoutes

