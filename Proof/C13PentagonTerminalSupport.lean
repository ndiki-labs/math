module
import all C13PentagonPairTerminalCut
import all C13TerminalEndpointPairs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Christian Hissibini, private. A real terminal path bounds the cuts
among the pentagons marked by its endpoints. Count the ordered cuts and
charge the loss of attachments using the same pair of endpoints. -/
namespace Erdos556External.C13PentagonTerminalSupport

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

private def marked {n t : Nat} {G : Graph n} (family : Fin t → Rim G 5) (x : Fin n) : Finset (Fin t) :=
  Finset.univ.filter (fun a => (touches (family a) x).card = 2)

private theorem count_supported {t : Nat} (A B : Finset (Fin t)) :
    let U := (A ×ˢ B) ∪ (B ×ˢ A)
    let I := A ∩ B
    (U.filter (fun pair => pair.1 ≠ pair.2)).card + I.card * I.card + I.card =
      2 * (A.card * B.card) := by
  intro U I
  let diag : Fin t ↪ Fin t × Fin t := ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩
  have equal : U.filter (fun pair => pair.1 = pair.2) = I.map diag := by
    ext p
    obtain ⟨i,j⟩ := p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_map,
      Finset.mem_inter, U, I]
    constructor
    · rintro ⟨h,rfl⟩
      rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> exact ⟨i,⟨ha,hb⟩,rfl⟩
    · rintro ⟨a,⟨ha,hb⟩,eq⟩
      have first : a=i := congrArg Prod.fst eq
      have second : a=j := congrArg Prod.snd eq
      subst i
      subst j
      exact ⟨Or.inl ⟨ha,hb⟩,rfl⟩
  have over : (A ×ˢ B) ∩ (B ×ˢ A) = I ×ˢ I := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_product, I]
    tauto
  have sum := Finset.card_union_add_card_inter (A ×ˢ B) (B ×ˢ A)
  change U.card + ((A ×ˢ B) ∩ (B ×ˢ A)).card = _ at sum
  rw [over, Finset.card_product, Finset.card_product, Finset.card_product, Nat.mul_comm B.card A.card] at sum
  have split := Finset.card_filter_add_card_filter_not
      (s := U) (p := fun pair => pair.1 = pair.2)
  have keep : (U.filter (fun p => ¬p.1 = p.2)) = U.filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_filter, ne_eq]
  rw [equal, Finset.card_map, keep] at split
  omega

theorem account {n t m l : Nat} (G : Graph n) (family : Fin t → Rim G 5) (F : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {a b}, a ≠ b → Disjoint (Set.range (family a).vertices) (Set.range (family b).vertices))
    (fresh : ∀ a, Disjoint (Set.range (family a).vertices) (Set.range F))
    {x y : Fin m} (path : (relation (G.induced F F.injective)).SimplePath l x y)
    (length : l = 4 ∨ l = 7) :
    let A := marked family (F x)
    let B := marked family (F y)
    let I := A ∩ B
    let S := (Finset.univ : Finset (Fin t × Fin t)).filter
      (fun pair => pair.1 ≠ pair.2 ∧ count (family pair.1) (family pair.2) ≤ 1)
    2 * (A.card * B.card) ≤ S.card + I.card * I.card + I.card ∧
    (∑ a, ((touches (family a) (F x)).card + (touches (family a) (F y)).card))
      ≤ 2*t + A.card + B.card := by
  classical
  intro A B I S
  let U := (A ×ˢ B) ∪ (B ×ˢ A)
  have contained : U.filter (fun pair => pair.1 ≠ pair.2) ⊆ S := by
    rintro ⟨a,b⟩ member
    obtain ⟨inU,ne⟩ := Finset.mem_filter.mp member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ne,?_⟩
    rcases Finset.mem_union.mp inU with direct|reverse
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp direct
      exact C13PentagonPairTerminalCut.at_most_one G (family a) (family b) F short avoid
        (apart ne) (fresh a) (fresh b) path length
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp reverse
    rw [C13RimCutContacts.symmetric]
    exact C13PentagonPairTerminalCut.at_most_one G (family b) (family a) F short avoid
      (apart ne.symm) (fresh b) (fresh a) path length
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have support := count_supported A B
  change (U.filter (fun pair => pair.1 ≠ pair.2)).card + I.card*I.card + I.card = _ at support
  have size := Finset.card_le_card contained
  refine ⟨by omega,?_⟩
  have row (z : Fin m) (a : Fin t) :
      (touches (family a) (F z)).card ≤ 1 + if a ∈ marked family (F z) then 1 else 0 := by
    have external : outside (family a) (F z) := fun i eq =>
      Set.disjoint_left.mp (fresh a) ⟨i,eq⟩ ⟨z,rfl⟩
    have cap := at_most_two_contacts G (family a) (by decide) (by decide) short _ external
    by_cases yes : a ∈ marked family (F z)
    · simp only [ite_eq_left yes]
      exact cap
    simp only [ite_eq_right yes, Nat.add_zero]
    have diff : (touches (family a) (F z)).card ≠ 2 :=
      fun eq => yes (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    omega
  have total (z : Fin m) :
      (∑ a, (touches (family a) (F z)).card) ≤ t + (marked family (F z)).card := by
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => row z a)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one,
      Finset.card_univ, Fintype.card_fin, ←Finset.sum_filter] at bound
    have restrict : Finset.univ.filter (fun a => a ∈ marked family (F z)) = marked family (F z) := by
      ext a
      simp
    rw [restrict, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at bound
    exact bound
  rw [Finset.sum_add_distrib]
  have left := total x
  have right := total y
  change (∑ a, (touches (family a) (F x)).card) ≤ t + A.card at left
  change (∑ a, (touches (family a) (F y)).card) ≤ t + B.card at right
  omega

#print axioms account
end Erdos556External.C13PentagonTerminalSupport

namespace Erdos556External.C13PentagonTerminalSupport

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

private def attachments {n t : Nat} {G : Graph n} (family : Fin t → Rim G 5) (x : Fin n) : Nat :=
  ∑ a, (touches (family a) x).card

theorem select_under_budget {n t m q : Nat} (G : Graph n) (family : Fin t → Rim G 5) (F : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {a b}, a ≠ b → Disjoint (Set.range (family a).vertices) (Set.range (family b).vertices))
    (fresh : ∀ a, Disjoint (Set.range (family a).vertices) (Set.range F))
    (pairs : C13TerminalEndpointPairs.Pairs (relation (G.induced F F.injective)) q) (nonempty : 0 < q)
    (debt : Nat) (budget : ∑ x, (2*t - attachments family (F x)) ≤ debt) :
    ∃ a b : Fin m,
      let A := marked family (F a)
      let B := marked family (F b)
      let I := A ∩ B
      let J := Finset.univ \ (A ∪ B)
      let S := (Finset.univ : Finset (Fin t × Fin t)).filter
        (fun pair => pair.1 ≠ pair.2 ∧ count (family pair.1) (family pair.2) ≤ 1)
      2 * (A.card * B.card) ≤ S.card + I.card * I.card + I.card ∧
      q * (t + J.card - I.card) ≤ debt := by
  classical
  let vertex : Fin q ⊕ Fin q ↪ Fin m := ⟨Sum.elim pairs.left pairs.right,pairs.endpoint_injective⟩
  let debit (x : Fin m) := 2*t - attachments family (F x)
  let loss (i : Fin q) := debit (pairs.left i) + debit (pairs.right i)
  have sum_loss : (∑ i, loss i) ≤ debt := by
    unfold loss
    rw [Finset.sum_add_distrib]
    have split := Fintype.sum_sum_type (fun a => debit (vertex a))
    change (∑ a, debit (vertex a)) = (∑ i, debit (pairs.left i)) + (∑ i, debit (pairs.right i)) at split
    rw [←split, ←Finset.sum_map]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans budget
  have choose : ∃ i, q * loss i ≤ debt := by
    by_contra! all
    have bad := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => (all i).le)
      ⟨⟨0,nonempty⟩,Finset.mem_univ _,all ⟨0,nonempty⟩⟩
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at bad
    have paid := Nat.mul_le_mul_left q sum_loss
    rw [Finset.mul_sum] at paid
    omega
  obtain ⟨i,paid⟩ := choose
  let a := pairs.left i
  let b := pairs.right i
  let A := marked family (F a)
  let B := marked family (F b)
  let I := A ∩ B
  let J := Finset.univ \ (A ∪ B)
  have h := pairs.paths i
  change Nonempty ((relation (G.induced F F.injective)).SimplePath 4 a b) ∨
    Nonempty ((relation (G.induced F F.injective)).SimplePath 7 a b) at h
  have combine := fun {l : Nat} (p : (relation (G.induced F F.injective)).SimplePath l a b) (hl : l=4 ∨ l=7) =>
    account G family F short avoid apart fresh p hl
  have both := h.elim (fun ⟨p⟩ => combine p (Or.inl rfl)) (fun ⟨p⟩ => combine p (Or.inr rfl))
  refine ⟨a,b,both.1,?_⟩
  have attachBound : attachments family (F a) + attachments family (F b) ≤ 2*t + A.card+B.card := by
    simpa only [attachments,Finset.sum_add_distrib] using both.2
  have together : (A ∪ B).card + I.card = A.card + B.card := Finset.card_union_add_card_inter A B
  have unmarked : J.card + (A ∪ B).card = t := by
    have split := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    simpa only [J,Finset.card_univ,Fintype.card_fin] using split
  have fits : t + J.card - I.card ≤ loss i := by
    change t + J.card - I.card ≤ (2*t - attachments family (F a)) + (2*t - attachments family (F b))
    omega
  exact (Nat.mul_le_mul_left q fits).trans paid

#print axioms select_under_budget
end Erdos556External.C13PentagonTerminalSupport
