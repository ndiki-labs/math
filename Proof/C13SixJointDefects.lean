module
public meta import Lean.PrivateName
import all C13SixCutMarkSingleCharge

/-! Christian Hissibini, private. The missing cross edges that
reject a vertex on each shore have limited overlap. -/
namespace Erdos556External.C13SixJointDefects

open RamseyC12 C13SixGoodCut C13SixCutMarkSingleCharge
open scoped Classical BigOperators
set_option autoImplicit false

macro "jointDeficitsCard%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixCutMarkSingleCharge
    `Erdos556External.C13SixCutMarkSingleCharge.deficits_card))
macro "jointDeficitsSwap%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixCutMarkSingleCharge
    `Erdos556External.C13SixCutMarkSingleCharge.deficits_swap))
macro "jointDeficitsExact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixCutMarkSingleCharge
    `Erdos556External.C13SixCutMarkSingleCharge.deficits_exact))

theorem paid {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (t s : Nat) :
    let P := A\kept G A B t
    let Q := B\kept G B A s
    P.card*(t+1)+Q.card*(s+1)≤totalDefect G A B+P.card*Q.card := by
  classical
  intro P Q
  let D₁ := deficits G P B
  let D₂ := deficits G A Q
  have pA : P⊆A := Finset.sdiff_subset
  have qB : Q⊆B := Finset.sdiff_subset
  have first : P.card*(t+1)≤D₁.card := by
    have lower (x : Fin n) (hx : x∈P) : t+1≤defect G B x := by
      obtain ⟨inA,notKept⟩ := Finset.mem_sdiff.mp hx
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h=>notKept (Finset.mem_filter.mpr ⟨inA,h⟩)))
    rw [(jointDeficitsCard%)]
    have paid := Finset.sum_le_sum (s:=P) lower
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at paid
  have second : Q.card*(s+1)≤D₂.card := by
    have lower (x : Fin n) (hx : x∈Q) : s+1≤defect G A x := by
      obtain ⟨inB,notKept⟩ := Finset.mem_sdiff.mp hx
      exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h=>notKept (Finset.mem_filter.mpr ⟨inB,h⟩)))
    rw [(jointDeficitsSwap%) G A Q,(jointDeficitsCard%)]
    have paid := Finset.sum_le_sum (s:=Q) lower
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at paid
  have overlap : D₁∩D₂⊆P ×ˢ Q := by
    intro q hq
    obtain ⟨first,second⟩ := Finset.mem_inter.mp hq
    have hP := (Finset.mem_product.mp (Finset.mem_filter.mp first).1).1
    have hQ := (Finset.mem_product.mp (Finset.mem_filter.mp second).1).2
    exact Finset.mem_product.mpr ⟨hP,hQ⟩
  have union : D₁∪D₂⊆deficits G A B := by
    intro q hq
    rcases Finset.mem_union.mp hq with h|h
    · obtain ⟨pair,noEdge⟩ := Finset.mem_filter.mp h
      obtain ⟨a,b⟩ := Finset.mem_product.mp pair
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨pA a,b⟩,noEdge⟩
    obtain ⟨pair,noEdge⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp pair
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,qB b⟩,noEdge⟩
  have common := Finset.card_le_card overlap
  rw [Finset.card_product] at common
  have all := Finset.card_le_card union
  rw [(jointDeficitsExact%)] at all
  have equality := Finset.card_union_add_card_inter D₁ D₂
  have costs := Nat.add_le_add first second
  omega

#print axioms paid
end Erdos556External.C13SixJointDefects

