module
public meta import Lean.PrivateName
import all C13Order45TwoNumbers
import all C13PurePentagonBudget

/-! Christian Hissibini, private. Opposite shores cannot both send an
attachment from the retained vertices to the same removed pentagon. -/
namespace Erdos556External.C13Order45TwoCharges

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13PurePentagonBudget (Paths)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "twoChargeRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

theorem charge {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range r.vertices) (Set.range label)) (U V : Finset (Fin m))
    (apart : Disjoint U V) (uPaths : Paths (relation (G.induced label label.injective)) U)
    (vPaths : Paths (relation (G.induced label label.injective)) V)
    (opposite : ∀ x∈U,∀ y∈V,∀ l,7≤l → l≤11 → l%2=1 →
      Nonempty ((relation (G.induced label label.injective)).SimplePath l x y)) :
    directed G (image r.vertices) (image label)≤max U.card V.card+1+2*(m-U.card-V.card) := by
  classical
  let Z := Finset.univ \ (U∪V)
  have full : (U∪V)∪Z=Finset.univ := by
    ext x
    by_cases h : x∈U∪V <;> simp [Z]
  have apartZ : Disjoint (U∪V) Z := Finset.disjoint_left.mpr
    (fun _ hx hz=>(Finset.mem_sdiff.mp hz).2 hx)
  have zCount := Finset.card_union_of_disjoint apartZ
  rw [full,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint apart] at zCount
  have two (x : Fin m) : (touches r (label x)).card≤2 :=
    C13ShortestOddRim.at_most_two_contacts G r (by decide) (by decide) shorter _ (fun j equal=>
      Set.disjoint_left.mp clean ⟨j,equal⟩ ⟨x,rfl⟩)
  have zPay := Finset.sum_le_sum (s:=Z) (fun x _=>two x)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at zPay
  have uPay := C13PentagonEightContacts.charge G r label shorter avoid clean U uPaths
  have vPay := C13PentagonEightContacts.charge G r label shorter avoid clean V vPaths
  have exclusive : (∀ x∈U,(touches r (label x)).card=0) ∨
      (∀ y∈V,(touches r (label y)).card=0) := by
    by_cases none : ∀ x∈U,(touches r (label x)).card=0
    · exact .inl none
    push Not at none
    obtain ⟨x,hx,check⟩ := none
    right
    intro y hy
    by_contra! attached
    exact avoid (C13PentagonTerminalView.closes G r label shorter clean (by omega) (by omega)
      (opposite x hx y hy))
  have paid : (∑ x∈U,(touches r (label x)).card)+(∑ y∈V,(touches r (label y)).card)≤
      max U.card V.card+1 := by
    rcases exclusive with left|right
    · rw [Finset.sum_eq_zero left,Nat.zero_add]
      exact vPay.trans (Nat.add_le_add_right (Nat.le_max_right _ _) _)
    rw [Finset.sum_eq_zero right,Nat.add_zero]
    exact uPay.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _)
  rw [(twoChargeRow% Erdos556External.C13PentagonTerminalContacts.count_on),←full,
    Finset.sum_union apartZ,Finset.sum_union apart]
  omega

#print axioms charge
end Erdos556External.C13Order45TwoCharges
