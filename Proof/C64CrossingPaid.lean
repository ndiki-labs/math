module
import all C64ActualCrossing
import all C68MinimumSeparator
import all EvenSeparatorDeficit

/-! Private Erdős #556 collaboration under Christian Hissibini.
The sole crossing row of the C64 profile is realized on the actual
minimal separator and uses the two hereditary counts of its shores. -/
namespace Erdos556External.C64CrossingPaid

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
    (large : ∀ x∈A,40 ≤ G.degreeIn (A++S++B) x)
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    ∀ x∈A.toFinset,23≤G.degreeIn A.toFinset.toList x := by
  intro x hx
  have source := List.mem_toFinset.mp hx
  have low := large x source
  have zero := CutEdgeBudget.degree_zero G B x (noCross x source)
  rw [G.degreeIn_append,G.degreeIn_append,zero,Nat.add_zero] at low
  have upper : G.degreeIn S x ≤ S.length := List.countP_le_length
  have moved : G.degreeIn A.toFinset.toList x=G.degreeIn A x := (perm_finset A unique).countP_eq _
  rw [moved]
  omega

theorem bound52 {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : (A++S++B).Nodup)
    (sizeA : A.length=52) (sizeS : S.length=17) (sizeB : B.length=59)
    (degrees : ∀ x∈A++S++B,40 ≤ G.degreeIn (A++S++B) x)
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (leftCap : G.edgeCountIn (A++S)≤1974) (rightCap : G.edgeCountIn (S++B)≤2044)
    (small : C68MinimumSeparator.Minimal G (A++S++B).toFinset S.toFinset)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 64) :
    G.edgeCountIn (A++S++B)≤4009 := by
  classical
  by_contra! high
  have sizeAS : (A++S).length=69 := by simp [sizeA,sizeS]
  have sizeBS : (B++S).length=76 := by simp [sizeB,sizeS]
  have perm : (B++S++A).Perm (A++S++B) := by
    exact (List.perm_append_comm (l₁:=B++S) (l₂:=A)).trans
      (by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=B) (l₂:=S)).append_left A)
  have permRight : (S++A).Perm (A++S) := List.perm_append_comm
  have leftCap' : G.edgeCountIn (S++A)≤1974 := by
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
  have orderA : A.toFinset.card=52 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceAS).1).trans sizeA
  have orderS : S.toFinset.card=17 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceAS).2.1).trans sizeS
  have orderB : B.toFinset.card=59 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceBS).1).trans sizeB
  have opposite (x : Fin n) (hx : x∈B) (y : Fin n) (hy : y∈A) :
      ¬G.Adj x y := fun adj => noCross y hy x hx (G.symmetric adj)
  have budgetA : EvenSeparatorDeficit.deficit G A S≤244 := by
    by_contra! exceeds
    have paid := EvenSeparatorDeficit.bound G A S B unique noCross rightCap exceeds
    rw [sizeAS,sizeS] at paid
    exact (not_lt_of_ge (show G.edgeCountIn (A++S++B) ≤ 4009 from paid)) high
  have budgetB : EvenSeparatorDeficit.deficit G B S≤678 := by
    by_contra! exceeds
    have paid := EvenSeparatorDeficit.bound G B S A (perm.nodup_iff.mpr unique) opposite leftCap' exceeds
    rw [G.edgeCountIn_perm perm,sizeBS,sizeS] at paid
    exact (not_lt_of_ge (show G.edgeCountIn (A++S++B) ≤ 4009 from paid)) high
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
  have leftBudget : (EdgeDeficitBudget.missing G).edgeCountIn A.toFinset.toList ≤ 244 := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm (perm_finset A (List.nodup_append.mp onceAS).1)]
    unfold EvenSeparatorDeficit.deficit at budgetA
    omega
  have rightBudget : (EdgeDeficitBudget.missing G).edgeCountIn B.toFinset.toList +
      (∑ v∈S.toFinset,(B.toFinset.filter (fun b=>¬G.Adj v b)).card) ≤ 678 := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm (perm_finset B (List.nodup_append.mp onceBS).1)]
    unfold EvenSeparatorDeficit.deficit at budgetB
    exact budgetB
  exact avoid (C64ActualCrossing.exact52 G A.toFinset S.toFinset B.toFinset
    orderA orderS orderB sepAS sepAB sepSB floorA floorB leftBudget rightBudget seed port spread)

#print axioms bound52

theorem bound53 {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (unique : (A++S++B).Nodup)
    (sizeA : A.length=53) (sizeS : S.length=17) (sizeB : B.length=58)
    (degrees : ∀ x∈A++S++B,40 ≤ G.degreeIn (A++S++B) x)
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (leftCap : G.edgeCountIn (A++S)≤1981) (rightCap : G.edgeCountIn (S++B)≤2031)
    (small : C68MinimumSeparator.Minimal G (A++S++B).toFinset S.toFinset)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 64) :
    G.edgeCountIn (A++S++B)≤4009 := by
  classical
  by_contra! high
  have sizeAS : (A++S).length=70 := by simp [sizeA,sizeS]
  have sizeBS : (B++S).length=75 := by simp [sizeB,sizeS]
  have perm : (B++S++A).Perm (A++S++B) := by
    exact (List.perm_append_comm (l₁:=B++S) (l₂:=A)).trans
      (by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=B) (l₂:=S)).append_left A)
  have permRight : (S++A).Perm (A++S) := List.perm_append_comm
  have leftCap' : G.edgeCountIn (S++A)≤1981 := by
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
  have orderA : A.toFinset.card=53 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceAS).1).trans sizeA
  have orderS : S.toFinset.card=17 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceAS).2.1).trans sizeS
  have orderB : B.toFinset.card=58 := (List.toFinset_card_of_nodup (List.nodup_append.mp onceBS).1).trans sizeB
  have opposite (x : Fin n) (hx : x∈B) (y : Fin n) (hy : y∈A) :
      ¬G.Adj x y := fun adj => noCross y hy x hx (G.symmetric adj)
  have budgetA : EvenSeparatorDeficit.deficit G A S≤300 := by
    by_contra! exceeds
    have paid := EvenSeparatorDeficit.bound G A S B unique noCross rightCap exceeds
    rw [sizeAS,sizeS] at paid
    exact (not_lt_of_ge (show G.edgeCountIn (A++S++B) ≤ 4009 from paid)) high
  have budgetB : EvenSeparatorDeficit.deficit G B S≤610 := by
    by_contra! exceeds
    have paid := EvenSeparatorDeficit.bound G B S A (perm.nodup_iff.mpr unique) opposite leftCap' exceeds
    rw [G.edgeCountIn_perm perm,sizeBS,sizeS] at paid
    exact (not_lt_of_ge (show G.edgeCountIn (A++S++B) ≤ 4009 from paid)) high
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
  have leftBudget : (EdgeDeficitBudget.missing G).edgeCountIn A.toFinset.toList ≤ 300 := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm (perm_finset A (List.nodup_append.mp onceAS).1)]
    unfold EvenSeparatorDeficit.deficit at budgetA
    omega
  have rightBudget : (EdgeDeficitBudget.missing G).edgeCountIn B.toFinset.toList +
      (∑ v∈S.toFinset,(B.toFinset.filter (fun b=>¬G.Adj v b)).card) ≤ 610 := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm (perm_finset B (List.nodup_append.mp onceBS).1)]
    unfold EvenSeparatorDeficit.deficit at budgetB
    exact budgetB
  exact avoid (C64ActualCrossing.exact53 G A.toFinset S.toFinset B.toFinset
    orderA orderS orderB sepAS sepAB sepSB floorA floorB leftBudget rightBudget seed port spread)

#print axioms bound53

end Erdos556External.C64CrossingPaid
