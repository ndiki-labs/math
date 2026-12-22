module
import all C66ActualCrossing
import all C68MinimumSeparator
import all EvenSeparatorDeficit

/-! Private Erdős #556 collaboration under Christian Hissibini.
The sole crossing row of the C66 profile is realized on the actual
minimal separator and uses the two hereditary counts of its shores. -/
namespace Erdos556External.C66CrossingPaid

open RamseyC9 Finset Even47Numerics
open scoped Classical BigOperators
set_option autoImplicit false

private theorem perm_finset {n : Nat} (A : List (Fin n)) (unique : A.Nodup) :
    A.toFinset.toList.Perm A := by
  apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList unique).mpr
  intro x
  simp

private theorem separated {n : Nat} {A B : List (Fin n)}
    (unique : (A++B).Nodup) : Disjoint A.toFinset B.toFinset := by
  apply disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp unique).2.2 x (List.mem_toFinset.mp hx)
    x (List.mem_toFinset.mp hy) rfl

private theorem minimum {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : A.Nodup) (size : S.length = 17)
    (large : ∀ x∈A,42 ≤ G.degreeIn (A++S++B) x)
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    ∀ x∈A.toFinset,25≤G.degreeIn A.toFinset.toList x := by
  intro x hx
  have source := List.mem_toFinset.mp hx
  have low := large x source
  have zero := CutEdgeBudget.degree_zero G B x (noCross x source)
  rw [G.degreeIn_append,G.degreeIn_append,zero,Nat.add_zero] at low
  have upper : G.degreeIn S x ≤ S.length := List.countP_le_length
  have moved : G.degreeIn A.toFinset.toList x=G.degreeIn A x := (perm_finset A unique).countP_eq _
  rw [moved]
  omega

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : (A++S++B).Nodup)
    (sizeA : A.length=54) (sizeS : S.length=17) (sizeB : B.length=61)
    (degrees : ∀ x∈A++S++B,42 ≤ G.degreeIn (A++S++B) x)
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (leftCap : G.edgeCountIn (A++S)≤2101) (rightCap : G.edgeCountIn (S++B)≤2171)
    (small : C68MinimumSeparator.Minimal G (A++S++B).toFinset S.toFinset)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 66) :
    G.edgeCountIn (A++S++B)≤4267 := by
  classical
  by_contra! high
  have sizeAS : (A++S).length=71 := by simp [sizeA,sizeS]
  have sizeBS : (B++S).length=78 := by simp [sizeB,sizeS]
  have perm : (B++S++A).Perm (A++S++B) := by
    exact (List.perm_append_comm (l₁:=B++S) (l₂:=A)).trans
      (by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=B) (l₂:=S)).append_left A)
  have permRight : (S++A).Perm (A++S) := List.perm_append_comm
  have leftCap' : G.edgeCountIn (S++A)≤2101 := by
    rwa [G.edgeCountIn_perm permRight]
  have onceAS := (List.nodup_append.mp unique).1
  have onceBS := (List.nodup_append.mp (perm.nodup_iff.mpr unique)).1
  have sepAS := separated onceAS
  have sepSB := (separated onceBS).symm
  have sepAB : Disjoint A.toFinset B.toFinset := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (List.nodup_append.mp unique).2.2 x
      (List.mem_append_left S (List.mem_toFinset.mp hx)) x (List.mem_toFinset.mp hy) rfl
  have orderA : A.toFinset.card=54 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceAS).1).trans sizeA
  have orderS : S.toFinset.card=17 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceAS).2.1).trans sizeS
  have orderB : B.toFinset.card=61 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceBS).1).trans sizeB
  have opposite (x : Fin n) (hx : x∈B) (y : Fin n) (hy : y∈A) :
      ¬G.Adj x y := fun adj => noCross y hy x hx (G.symmetric adj)
  have budgetA : EvenSeparatorDeficit.deficit G A S≤252 := by
    by_contra! exceeds
    have paid := EvenSeparatorDeficit.bound G A S B unique noCross rightCap exceeds
    rw [sizeAS,sizeS] at paid
    exact (not_lt_of_ge (show G.edgeCountIn (A++S++B) ≤ 4267 from paid)) high
  have budgetB : EvenSeparatorDeficit.deficit G B S≤700 := by
    by_contra! exceeds
    have paid := EvenSeparatorDeficit.bound G B S A (perm.nodup_iff.mpr unique) opposite leftCap' exceeds
    rw [G.edgeCountIn_perm perm,sizeBS,sizeS] at paid
    exact (not_lt_of_ge (show G.edgeCountIn (A++S++B) ≤ 4267 from paid)) high
  have floorA := minimum G A S B (List.nodup_append.mp onceAS).1 sizeS
    (fun x hx => degrees x (List.mem_append_left B (List.mem_append_left S hx))) noCross
  have floorB := minimum G B S A (List.nodup_append.mp onceBS).1 sizeS
    (fun x hx => by
      have moved : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := perm.countP_eq _
      rw [moved]
      exact degrees x (List.mem_append_right (A++S) hx)) opposite
  let whole := (A++S++B).toFinset
  have cut : C68MinimumSeparator.Cut G whole A.toFinset S.toFinset B.toFinset := by
    refine ⟨sepAS,sepAB,sepSB,?_,card_pos.mp (by omega),card_pos.mp (by omega),?_⟩
    · simp only [whole,List.toFinset_append]
    · exact fun x hx y hy => noCross x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  have seed := C68MinimumSeparator.contacts_left G whole A.toFinset S.toFinset B.toFinset cut small
  have port := C68MinimumSeparator.contacts_right G whole A.toFinset S.toFinset B.toFinset cut small
  have spread := C68MinimumSeparator.spread_left G whole A.toFinset S.toFinset B.toFinset cut small (by omega) (by omega)
  have leftBudget : (EdgeDeficitBudget.missing G).edgeCountIn A.toFinset.toList ≤ 252 := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm (perm_finset A (List.nodup_append.mp onceAS).1)]
    unfold EvenSeparatorDeficit.deficit at budgetA
    omega
  have rightBudget : (EdgeDeficitBudget.missing G).edgeCountIn B.toFinset.toList +
      (∑ v∈S.toFinset,(B.toFinset.filter (fun b=>¬G.Adj v b)).card) ≤ 700 := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm (perm_finset B (List.nodup_append.mp onceBS).1)]
    unfold EvenSeparatorDeficit.deficit at budgetB
    exact budgetB
  exact avoid (C66ActualCrossing.exact G A.toFinset S.toFinset B.toFinset
    orderA orderS orderB sepAS sepAB sepSB floorA floorB leftBudget rightBudget seed port spread)

#print axioms bound

end Erdos556External.C66CrossingPaid
