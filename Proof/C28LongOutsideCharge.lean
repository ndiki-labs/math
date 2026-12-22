module
import all C28LongReroute

namespace Erdos556External.C28LongOutsideCharge
open scoped Classical BigOperators
set_option autoImplicit false
universe u v w

noncomputable def hits {I : Type v} (rows : Finset I) (attach : I → Prop) : Nat := by
  classical
  exact (rows.filter attach).card

theorem cluster {Z : Type u} [Fintype Z] {K : Type v} (C : Finset K)
    (neighbors : K→Finset Z) (few : C.card≤3)
    (individual : ∀ i∈C,(neighbors i).card≤3)
    (clash : ∀ i∈C,∀ j∈C,i≠j → ∀ x∈neighbors i,∀ y∈neighbors j,x=y) :
    (∑ i ∈ C,(neighbors i).card)≤3 := by
  classical
  by_cases each : ∀ i∈C,(neighbors i).card≤1
  · calc
      _ ≤ ∑ _ ∈ C,1 := Finset.sum_le_sum each
      _ ≤ 3 := by simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] using few
  push Not at each
  obtain ⟨i,hi,large⟩ := each
  have empty (j : K) (hj : j∈C) (ne : j≠i) : (neighbors j).card=0 := by
    apply Finset.card_eq_zero.mpr
    by_contra nonzero
    obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr nonzero
    have subset : neighbors i⊆{y} := fun x hx=>Finset.mem_singleton.mpr (clash i hi j hj ne.symm x hx y hy)
    have bound := Finset.card_le_card subset
    simp only [Finset.card_singleton] at bound
    omega
  rw [Finset.sum_eq_single i empty (fun out=>False.elim (out hi))]
  exact individual i hi

theorem charge {Z : Type u} [Fintype Z] {I : Type v} {K : Type w}
    (rows : Finset I) (attach : I→Z→Prop)
    {n base : Nat} (clusters : Fin n→Finset K) (neighbors : K→Finset Z)
    (budget : ∀ i,(∑ e ∈ clusters i,(neighbors e).card)≤3)
    (test : ∀ z : Z,hits rows (fun i=>attach i z)≤
      base+∑ k : Fin n,hits (clusters k) (fun i=>z∈neighbors i)) :
    (∑ i ∈ rows,hits Finset.univ (attach i))≤base*Fintype.card Z+3*n := by
  classical
  have left :
      (∑ i ∈ rows,hits Finset.univ (attach i))=
      ∑ z : Z,hits rows (fun i=>attach i z) := by
    simp only [hits,Finset.card_filter]
    rw [Finset.sum_comm]
  have right (k : Fin n) :
      (∑ z : Z,hits (clusters k) (fun i=>z∈neighbors i))=
      ∑ i ∈ clusters k,(neighbors i).card := by
    have exactSize (i : K) : Finset.univ.filter (fun z=>z∈neighbors i)=neighbors i := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [hits,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = hits Finset.univ (fun z=>z∈neighbors i) := by
        unfold hits
        rw [Finset.card_filter]
      _ = _ := by
        unfold hits
        apply congrArg Finset.card
        ext z
        simp
  rw [left]
  calc
    _ ≤ ∑ z : Z,(base+∑ k : Fin n,hits (clusters k) (fun i=>z∈neighbors i)) :=
      Finset.sum_le_sum (fun z _=>test z)
    _ = base*Fintype.card Z+∑ k : Fin n,∑ i ∈ clusters k,(neighbors i).card := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
      simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,right,Nat.mul_comm]
    _ ≤ base*Fintype.card Z+3*n := by
      apply Nat.add_le_add_left
      have sum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n)))=>budget i)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_comm] using sum

#print axioms cluster
#print axioms charge
end Erdos556External.C28LongOutsideCharge
