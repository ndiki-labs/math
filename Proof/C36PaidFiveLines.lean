module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C36PaidFiveLines
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def pair (i j : Fin 5) : Fin 5×Fin 5 := if i<j then (i,j) else (j,i)

private theorem pair_sum (i j : Fin 5) : (pair i j).1.val+(pair i j).2.val=i.val+j.val := by
  unfold pair
  split_ifs <;> simp [Nat.add_comm]

private theorem pair_lt (i j : Fin 5) (different : i≠j) : (pair i j).1<(pair i j).2 := by
  unfold pair
  split_ifs with same
  · exact same
  exact lt_of_le_of_ne (le_of_not_gt same) different.symm

theorem score {Z : Type u} [Fintype Z] (line : Fin 5→Z→Prop) (payable : Fin 5→Fin 5→Prop)
    (allows : ∀ i j : Fin 5,i<j → ∀ z : Z,line i z → line j z → payable i j)
    (noRepeat : ∀ (i j : Fin 5), i<j → ∀ z w : Z,
      line i z → line j z → line i w → line j w → z=w) :
    (∑ i : Fin 5,Fintype.card {z : Z // line i z})≤Fintype.card Z+Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ payable a.1 a.2} := by
  classical
  let key (z : Z) : Fin 5 := if h : ∃ i,line i z then Classical.choose h else 0
  have chosen (i : Fin 5) (z : Z) (hit : line i z) : line (key z) z := by
    have present : ∃ j,line j z := ⟨i,hit⟩
    change line (if h : ∃ j,line j z then Classical.choose h else 0) z
    rw [dite_eq_left present]
    exact Classical.choose_spec present
  have both (i j : Fin 5) (z : Z) (a : line i z) (b : line j z) :
      line (pair i j).1 z ∧ line (pair i j).2 z := by
    unfold pair
    split_ifs
    · exact ⟨a,b⟩
    exact ⟨b,a⟩
  let Pair := {a : Fin 5×Fin 5 // a.1<a.2 ∧ payable a.1 a.2}
  have paid (i : Fin 5) (z : Z) (hit : line i z) (different : i≠key z) :
      payable (pair i (key z)).1 (pair i (key z)).2 := by
    have together := both i (key z) z hit (chosen i z hit)
    exact allows _ _ (pair_lt _ _ different) z together.1 together.2
  let project (x : Σ i : Fin 5,{z : Z // line i z}) : Z ⊕ Pair :=
    if same : x.1=key x.2.val then Sum.inl x.2.val
    else Sum.inr ⟨pair x.1 (key x.2.val),pair_lt _ _ same,paid _ _ x.2.property same⟩
  have injective : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    by_cases ix : i=key x.val
    · by_cases jy : j=key y.val
      · simp only [project,ix,jy,dite_eq_left,Sum.inl.injEq] at eq
        have same := ix.trans ((congrArg key eq).trans jy.symm)
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext eq)
      simp [project,ix,jy] at eq
    by_cases jy : j=key y.val
    · simp [project,ix,jy] at eq
    have tags :
        (⟨pair i (key x.val),pair_lt _ _ ix,paid _ _ x.property ix⟩ : Pair) =
          ⟨pair j (key y.val),pair_lt _ _ jy,paid _ _ y.property jy⟩ := by
      simpa only [project,dite_eq_right ix,dite_eq_right jy,Sum.inr.injEq] using eq
    have pairEq : pair i (key x.val)=pair j (key y.val) := congrArg Subtype.val tags
    have linksX := both i (key x.val) x.val x.property (chosen _ _ x.property)
    have linksY := both j (key y.val) y.val y.property (chosen _ _ y.property)
    rw [←pairEq] at linksY
    have same : x.val=y.val := noRepeat _ _ (pair_lt _ _ ix)
      x.val y.val linksX.1 linksX.2 linksY.1 linksY.2
    have compare := congrArg (fun ij : Fin 5×Fin 5=>ij.1.val+ij.2.val) pairEq
    rw [pair_sum,pair_sum,same] at compare
    have ij : i=j := Fin.ext (by omega)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have bound := Fintype.card_le_of_injective project injective
  simpa only [Pair,Fintype.card_sigma,Fintype.card_sum] using bound

#print axioms score
end Erdos556External.C36PaidFiveLines
