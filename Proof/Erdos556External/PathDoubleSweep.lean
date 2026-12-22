module
import all Erdos556.OddWindows
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Selected by BFG-SHORT-DOMAIN-SELECTION-PLAN-R2.md: BFG4.2 only for one
physical path, c=0 and positive integer epsilon (uses epsilon1 and3).
The bound is2(dP(u)+dP(v))>p+epsilon+3, exactly the source bound with
k=p+1 vertices. The full path-system theorem and epsilon=-1 are not claimed.
No actual contact or pair of indices is supplied to the conclusion.
-/
namespace Erdos556External.PathDoubleSweep
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

noncomputable def contacts {V : Type u} {edge : V → V → Prop} {p : Nat}
    (P : Path edge (p+1)) (u : V) : Nat :=
  Fintype.card {i : Fin (p+1) // edge u (P.vertex i)}

/-- Physical double sweep with no consecutive neighbors. It recruits both
edges and the distance of their actual indices. The hypothesis about
consecutive neighbors is explicit; consumers must establish it themselves. -/
theorem single_path {V : Type u} {edge : V → V → Prop} {p epsilon : Nat}
    (positive : 1 ≤ epsilon) (P : Path edge (p+1)) (u v : V)
    (firstNoConsecutive : ∀ i j : Fin (p+1),i.val+1=j.val →
      ¬(edge u (P.vertex i) ∧ edge u (P.vertex j)))
    (secondNoConsecutive : ∀ i j : Fin (p+1),i.val+1=j.val →
      ¬(edge v (P.vertex i) ∧ edge v (P.vertex j)))
    (dense : p+epsilon+3 < 2*(contacts P u+contacts P v)) :
    ∃ i j : Fin (p+1),i.val+epsilon ≤ j.val ∧ j.val ≤ i.val+epsilon+2 ∧
      edge u (P.vertex i) ∧ edge v (P.vertex j) := by
  classical
  by_contra absent
  let A := {i : Fin (p+1) // edge u (P.vertex i)}
  let B := {i : Fin (p+1) // edge v (P.vertex i)}
  let codeA : Fin 2 × A → Fin (p+epsilon+3) := fun x =>
    ⟨x.2.val.val+epsilon+1+x.1.val,by have := x.2.val.isLt;have := x.1.isLt;omega⟩
  let codeB : Fin 2 × B → Fin (p+epsilon+3) := fun x =>
    ⟨x.2.val.val+x.1.val,by have := x.2.val.isLt;have := x.1.isLt;omega⟩
  have injectA : Function.Injective codeA := by
    rintro ⟨s,i⟩ ⟨t,j⟩ same
    have values := congrArg Fin.val same
    change i.val.val+epsilon+1+s.val=j.val.val+epsilon+1+t.val at values
    have si := s.isLt
    have ti := t.isLt
    have indices : i.val.val=j.val.val := by
      by_contra different
      by_cases order : i.val.val < j.val.val
      · exact firstNoConsecutive i.val j.val (by omega) ⟨i.property,j.property⟩
      · exact firstNoConsecutive j.val i.val (by omega) ⟨j.property,i.property⟩
    apply Prod.ext
    · apply Fin.ext
      change s.val=t.val
      omega
    · exact Subtype.ext (Fin.ext indices)
  have injectB : Function.Injective codeB := by
    rintro ⟨s,i⟩ ⟨t,j⟩ same
    have values := congrArg Fin.val same
    change i.val.val+s.val=j.val.val+t.val at values
    have si := s.isLt
    have ti := t.isLt
    have indices : i.val.val=j.val.val := by
      by_contra different
      by_cases order : i.val.val < j.val.val
      · exact secondNoConsecutive i.val j.val (by omega) ⟨i.property,j.property⟩
      · exact secondNoConsecutive j.val i.val (by omega) ⟨j.property,i.property⟩
    apply Prod.ext
    · apply Fin.ext
      change s.val=t.val
      omega
    · exact Subtype.ext (Fin.ext indices)
  have apart : ∀ a b,codeA a ≠ codeB b := by
    rintro ⟨s,i⟩ ⟨t,j⟩ same
    have values := congrArg Fin.val same
    change i.val.val+epsilon+1+s.val=j.val.val+t.val at values
    have si := s.isLt
    have ti := t.isLt
    exact absent ⟨i.val,j.val,by omega,by omega,i.property,j.property⟩
  let code : Sum (Fin 2 × A) (Fin 2 × B) → Fin (p+epsilon+3) := Sum.elim codeA codeB
  have injective : Function.Injective code := by
    intro a b same
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (injectA same)
      | inr b => exact False.elim (apart a b same)
    | inr a =>
      cases b with
      | inl b => exact False.elim (apart b a same.symm)
      | inr b => exact congrArg Sum.inr (injectB same)
  have count := Fintype.card_le_of_injective code injective
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at count
  change 2*contacts P u+2*contacts P v ≤ p+epsilon+3 at count
  omega

#check single_path
#print axioms single_path
end Erdos556External.PathDoubleSweep
