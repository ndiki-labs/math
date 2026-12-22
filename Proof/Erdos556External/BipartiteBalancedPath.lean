module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Subtype
import all Erdos556.OddWindows
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-! Christian Hissibini. A balanced bipartite graph on n+n vertices
with fewer than n missing edges contains a spanning even path. This
is the strict edge bound needed at the balanced base of GRS. -/
namespace Erdos556External.BipartiteBalancedPath

open Erdos556.OddWindows
open scoped BigOperators Classical
set_option autoImplicit false

def adjacency {n : Nat} (R : Fin n → Fin n → Prop) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl x,.inr y => R x y
  | .inr y,.inl x => R x y
  | _,_ => False

private abbrev Missing {n : Nat} (R : Fin n → Fin n → Prop) (s : Fin n) :=
  {i : Fin n // ¬ R i (i+s)}

private def missing_equiv {n : Nat} [NeZero n] (R : Fin n → Fin n → Prop) :
    {p : Fin n × Fin n // ¬ R p.1 p.2} ≃ (Σ s : Fin n, Missing R s) where
  toFun p := ⟨p.val.2-p.val.1,⟨p.val.1,by
    have ends : p.val.1+(p.val.2-p.val.1)=p.val.2 := by abel
    simpa only [ends] using p.property⟩⟩
  invFun p := ⟨(p.2.val,p.2.val+p.1),p.2.property⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,missing⟩
    exact Subtype.ext (Prod.ext rfl (by change i+(j-i)=j; abel))
  right_inv := by
    rintro ⟨s,⟨i,missing⟩⟩
    have shift : i+s-i=s := by abel
    refine Sigma.ext shift ?_
    exact (Subtype.heq_iff_coe_eq (fun j : Fin n => by
      change (¬R j (j+(i+s-i))) ↔ (¬R j (j+s))
      rw [shift])).2 rfl

private theorem two_shifts {n : Nat} [NeZero n] (R : Fin n → Fin n → Prop)
    (few : Nat.card {p : Fin n × Fin n // ¬ R p.1 p.2}<n) :
    ∃ s : Fin n,Nat.card (Missing R s)+Nat.card (Missing R (s-1))≤1 := by
  classical
  let m (s : Fin n) := Nat.card (Missing R s)
  have total : (∑ s : Fin n,m s) < n := by
    have count := Nat.card_congr (missing_equiv R)
    simp only [Nat.card_eq_fintype_card,Fintype.card_sigma] at count few
    simpa only [m,Nat.card_eq_fintype_card,← count] using few
  let predecessor : Fin n ≃ Fin n := {
    toFun := fun s => s-1
    invFun := fun s => s+1
    left_inv := by intro s; simp
    right_inv := by intro s; simp }
  have turn : (∑ s : Fin n,m (s-1)) = ∑ s : Fin n,m s :=
    Fintype.sum_equiv predecessor _ _ (fun _ => rfl)
  by_contra absent
  have every (s : Fin n) : 2≤m s+m (s-1) := by
    have rejected : ¬m s+m (s-1)≤1 := fun h => absent ⟨s,h⟩
    omega
  have doubled := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Fin n))) => every s)
  rw [Finset.sum_add_distrib,turn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at doubled
  omega

private theorem all_at_shift {n : Nat} (R : Fin n → Fin n → Prop) (s : Fin n)
    (none : Nat.card (Missing R s)=0) : ∀ i,R i (i+s) := by
  classical
  intro i
  by_contra absent
  letI : Nonempty (Missing R s) := ⟨⟨i,absent⟩⟩
  have positive : 0<Nat.card (Missing R s) := Nat.card_pos
  omega

private theorem one_gap {n : Nat} [NeZero n] (R : Fin n → Fin n → Prop) (s : Fin n)
    (few : Nat.card (Missing R s)≤1) :
    ∃ t : Fin n,∀ i,i≠t → R i (i+s) := by
  classical
  by_cases hasGap : ∃ t,¬ R t (t+s)
  · obtain ⟨t,ht⟩ := hasGap
    refine ⟨t,?_⟩
    intro i different
    by_contra missing
    let pair (b : Bool) : Missing R s := if b then ⟨i,missing⟩ else ⟨t,ht⟩
    have injective : Function.Injective pair := by
      intro x y same
      cases x <;> cases y <;> try rfl
      · exact (different (congrArg Subtype.val same).symm).elim
      · exact (different (congrArg Subtype.val same)).elim
    have count := Fintype.card_le_of_injective pair injective
    rw [Fintype.card_bool,← Nat.card_eq_fintype_card] at count
    omega
  exact ⟨0,fun i _ => Classical.not_not.1 (fun h => hasGap ⟨i,h⟩)⟩

private theorem build {n : Nat} [NeZero n] (positive : 0<n) (R : Fin n → Fin n → Prop)
    (f t : Fin n) (up : Bool) (front : ∀ i,R i (i+f))
    (back : ∀ i,i≠t → R i (i+(if up then f-1 else f+1))) :
    Nonempty (Path (adjacency R) (2*n)) := by
  let anchor (i : Fin n) := if up then t+i else t-i
  have injAnchor : Function.Injective anchor := by
    cases up
    · intro i j same
      change t-i=t-j at same
      apply neg_injective
      exact add_left_cancel (by simpa only [sub_eq_add_neg] using same)
    · intro i j same
      change t+i=t+j at same
      exact add_left_cancel same
  have start : anchor 0=t := by cases up <;> simp [anchor]
  let half (i : Fin (2*n)) : Fin n := ⟨i.val/2,by have := i.isLt;omega⟩
  let vertex (i : Fin (2*n)) : Fin n ⊕ Fin n :=
    if i.val%2=0 then .inl (anchor (half i)) else .inr (anchor (half i)+f)
  refine ⟨⟨vertex,?_,?_⟩⟩
  · intro i j equal
    by_cases evenI : i.val%2=0 <;> by_cases evenJ : j.val%2=0
    · simp only [vertex,if_pos evenI,if_pos evenJ,Sum.inl.injEq] at equal
      have h := congrArg Fin.val (injAnchor equal)
      change i.val/2=j.val/2 at h
      exact Fin.ext (by omega)
    · simp [vertex,evenI,evenJ] at equal
    · simp [vertex,evenI,evenJ] at equal
    · simp only [vertex,if_neg evenI,if_neg evenJ,Sum.inr.injEq] at equal
      have h := congrArg Fin.val (injAnchor (add_right_cancel equal))
      change i.val/2=j.val/2 at h
      exact Fin.ext (by omega)
  · intro i
    have bound := i.isLt
    let here : Fin n := ⟨i.val/2,by omega⟩
    let next : Fin n := ⟨(i.val+1)/2,by omega⟩
    change adjacency R
      (if i.val%2=0 then .inl (anchor here) else .inr (anchor here+f))
      (if (i.val+1)%2=0 then .inl (anchor next) else .inr (anchor next+f))
    by_cases even : i.val%2=0
    · have same : next=here := Fin.ext (by dsimp [next,here];omega)
      rw [if_pos even,if_neg (by omega : ¬(i.val+1)%2=0),same]
      exact front (anchor here)
    rw [if_neg even,if_pos (by omega : (i.val+1)%2=0)]
    have step : next=here+1 := by
      apply Fin.ext
      have one : 1<n := by omega
      change (i.val+1)/2 = (i.val/2+(1 : Fin n).val)%n
      have value : (1 : Fin n).val=1 := by
        change 1%n=1
        exact Nat.mod_eq_of_lt one
      rw [value,Nat.mod_eq_of_lt (by omega : i.val/2+1<n)]
      omega
    have afterStart : anchor next≠t := by
      intro equal
      have zero := congrArg Fin.val (injAnchor (equal.trans start.symm))
      change (i.val+1)/2=0 at zero
      omega
    have contact := back (anchor next) afterStart
    have matchEnds : anchor next+(if up then f-1 else f+1)=anchor here+f := by
      rw [step]
      cases up <;> simp [anchor] <;> abel
    rw [matchEnds] at contact
    exact contact

/-- For each shift the two consecutive matchings form an alternating
circuit. With at most one missing edge, open at that edge. -/
theorem spanning_path {n : Nat} (positive : 0<n) (R : Fin n → Fin n → Prop)
    (few : Nat.card {p : Fin n × Fin n // ¬ R p.1 p.2}<n) :
    Nonempty (Path (adjacency R) (2*n)) := by
  classical
  letI : NeZero n := ⟨Nat.ne_of_gt positive⟩
  obtain ⟨s,small⟩ := two_shifts R few
  by_cases left : Nat.card (Missing R s)=0
  · obtain ⟨t,back⟩ := one_gap R (s-1) (by omega)
    exact build positive R s t true (all_at_shift R s left) back
  have right : Nat.card (Missing R (s-1))=0 := by omega
  obtain ⟨t,back⟩ := one_gap R s (by omega)
  apply build positive R (s-1) t false (all_at_shift R (s-1) right)
  simpa using back

#check spanning_path
#print axioms spanning_path

end Erdos556External.BipartiteBalancedPath
