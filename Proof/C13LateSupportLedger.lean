module
public meta import Lean.PrivateName
import all C13LatePentagonWindowEdges
import all C13Order47PureLedger
import all C13LateTerminalPath

/-! Christian Hissibini, private. Count the supports on actual terminal
windows and the directed cuts lost to their open neighbourhood. -/
namespace Erdos556External.C13LateSupportLedger

open RamseyC12 C12RostaFrame C12RostaRed Erdos556.OddWindows C13ShortestOddRim
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open C13Order47PureLedger (narrowCuts)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "lateMark%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalSupport name.getId))

noncomputable def support {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) (x : Fin n) :
    Finset (Fin t) := (lateMark% Erdos556External.C13PentagonTerminalSupport.marked) P x

noncomputable def reach {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) (A : Finset (Fin t)) :
    Finset (Fin t) :=
  Finset.univ.filter (fun j=>∃ i∈A,i≠j ∧ 2≤count (P i) (P j))

noncomputable def free {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) (A : Finset (Fin t)) :
    Finset (Fin t) := Finset.univ\reach P A

noncomputable def delta {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) : Nat :=
  (Finset.univ : Finset (Fin t)).powerset.sup (fun S=>S.card-(reach P S).card)

theorem width {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) (A : Finset (Fin t)) :
    A.card+(free P A).card≤t+delta P := by
  classical
  have h : A.card-(reach P A).card≤delta P :=
    Finset.le_sup (f:=fun S : Finset (Fin t)=>S.card-(reach P S).card)
      (Finset.mem_powerset.mpr (Finset.subset_univ A))
  have paid := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (reach P A))
  change (free P A).card+(reach P A).card=(Finset.univ : Finset (Fin t)).card at paid
  rw [Finset.card_univ,Fintype.card_fin] at paid
  omega

theorem narrow {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) (A : Finset (Fin t)) :
    let B := free P A
    let i := (A∩B).card
    2*(A.card*B.card)≤(narrowCuts P).card+i*i+i := by
  classical
  let B := free P A
  let S := ((A ×ˢ B) ∪ (B ×ˢ A)).filter (fun z=>z.1≠z.2)
  have existing := (lateMark% Erdos556External.C13PentagonTerminalSupport.count_supported) A B
  change S.card+(A∩B).card*(A∩B).card+(A∩B).card=2*(A.card*B.card) at existing
  have excluded {i j : Fin t} (hi : i∈A) (hj : j∈B) (ne : i≠j) : count (P i) (P j)≤1 := by
    by_contra! two
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,ne,by omega⟩)
  have sub : S⊆narrowCuts P := by
    rintro ⟨i,j⟩ h
    obtain ⟨pair,ne⟩ := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ne,?_⟩
    rcases Finset.mem_union.mp pair with ab|ba
    · obtain ⟨ha,hb⟩ := Finset.mem_product.mp ab
      exact excluded ha hb ne
    obtain ⟨hb,ha⟩ := Finset.mem_product.mp ba
    rw [C13RimCutContacts.symmetric]
    exact excluded ha hb ne.symm
  have bound := Finset.card_le_card sub
  change 2*(A.card*B.card)≤(narrowCuts P).card+(A∩B).card*(A∩B).card+(A∩B).card
  omega

theorem small_window {n t m l : Nat} (G : Graph n) (P : Fin t→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin t},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range L))
    {x y : Fin m} (path : (relation (G.induced L L.injective)).SimplePath l x y)
    (length : l=4 ∨ l=6 ∨ l=7) :
    support P (L y)⊆free P (support P (L x)) := by
  classical
  intro j hj
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro h
  obtain ⟨i,hi,ne,two⟩ := (Finset.mem_filter.mp h).2
  have px : (touches (P i) (L x)).card=2 := (Finset.mem_filter.mp hi).2
  have qy : (touches (P j) (L y)).card=2 := (Finset.mem_filter.mp hj).2
  have bound := C13LatePentagonWindowEdges.at_most_one G (P i) (P j) L short avoid
    (apart ne) (clean i) (clean j) path length px qy
  omega

theorem far_window {n t m l : Nat} (G : Graph n) (P : Fin t→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range L))
    {x y : Fin m} (path : (relation (G.induced L L.injective)).SimplePath l x y)
    (length : l=8 ∨ l=9) : Disjoint (support P (L x)) (support P (L y)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact avoid (C13LatePentagonWindowEdges.disjoint_double G (P i) L short (clean i) path length
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

theorem close_pair {n t m l : Nat} (G : Graph n) (P : Fin t→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin t},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range L))
    {x y : Fin m} (path : (relation (G.induced L L.injective)).SimplePath l x y)
    (length : l=4 ∨ l=6 ∨ l=7) :
    (support P (L x)).card+(support P (L y)).card≤t+delta P := by
  have h := Finset.card_le_card (small_window G P L short avoid @apart clean path length)
  exact (Nat.add_le_add_left h _).trans (width P _)

theorem far_pair {n t m l : Nat} (G : Graph n) (P : Fin t→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range L))
    {x y : Fin m} (path : (relation (G.induced L L.injective)).SimplePath l x y)
    (length : l=8 ∨ l=9) :
    (support P (L x)).card+(support P (L y)).card≤t := by
  classical
  have d := far_window G P L short avoid clean path length
  have h := Finset.card_le_card (Finset.subset_univ (support P (L x)∪support P (L y)))
  rwa [Finset.card_union_of_disjoint d,Finset.card_univ,Fintype.card_fin] at h

theorem triple {n t m : Nat} (G : Graph n) (P : Fin t→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin t},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range L))
    {x y z : Fin m} (left : (relation (G.induced L L.injective)).SimplePath 4 x y)
    (right : (relation (G.induced L L.injective)).SimplePath 4 y z)
    (outer : (relation (G.induced L L.injective)).SimplePath 8 x z) :
    (support P (L x)).card+(support P (L y)).card+(support P (L z)).card≤t+delta P := by
  classical
  let A := support P (L y)
  let B := support P (L x)
  let C := support P (L z)
  have xFree : B⊆free P A := small_window G P L short avoid @apart clean left.reverse (Or.inl rfl)
  have zFree : C⊆free P A := small_window G P L short avoid @apart clean right (Or.inl rfl)
  have d : Disjoint B C := far_window G P L short avoid clean outer (Or.inl rfl)
  have union := Finset.card_le_card (Finset.union_subset xFree zFree)
  rw [Finset.card_union_of_disjoint d] at union
  have limit := width P A
  change B.card+A.card+C.card≤t+delta P
  omega

theorem contact {n t m : Nat} (G : Graph n) (P : Fin t→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5)
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range L)) (x : Fin m) :
    (∑ i, (touches (P i) (L x)).card)≤t+(support P (L x)).card := by
  classical
  let A := support P (L x)
  have row (i : Fin t) : (touches (P i) (L x)).card≤1+(if i∈A then 1 else 0) := by
    have cap := at_most_two_contacts G (P i) (by decide) (by decide) short _
      (fun j equal=>Set.disjoint_left.mp (clean i) ⟨j,equal⟩ ⟨x,rfl⟩)
    by_cases hi : i∈A
    · simpa [hi] using cap
    have small : (touches (P i) (L x)).card≠2 := fun eq=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    simp only [hi,ite_false,Nat.add_zero]
    omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>row i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,Nat.mul_one] at sum
  have h : (Finset.univ : Finset (Fin t)).filter (fun i=>i∈A)=A := by ext i;simp
  rw [h,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  exact sum

#print axioms narrow
#print axioms close_pair
#print axioms far_pair
#print axioms triple
#print axioms contact
end Erdos556External.C13LateSupportLedger

