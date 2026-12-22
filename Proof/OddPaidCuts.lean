module

import all EvenSeparatorPaidCut

/-! Private Erdős #556 collaboration under Christian Hissibini.
Reflect the ordinary cut or one of the two scarce-defect cuts on an actual side. -/
namespace Erdos556External.OddPaidCuts

open RamseyC9 Even47Numerics EvenPaidNumerics
set_option autoImplicit false

def Residual (target : Nat) (_d t a h : Nat) : Prop :=
  let V := a-t
  let r := target-V
  3≤V ∧ 1≤r ∧ r≤t ∧ h+4≤V ∧ 2*(h/(t-r+1))+r≤V

instance (target d t a h : Nat) : Decidable (Residual target d t a h) := by
  unfold Residual
  infer_instance

def OrderedHead (target : Nat) (d t a h : Nat) : Prop :=
  let V := a-t
  let r := target-V
  3≤V ∧ 1≤r ∧ r≤t ∧ V+1≤2*(d-t) ∧ h<(t-r+1)*(d-t)

instance (target d t a h : Nat) : Decidable (OrderedHead target d t a h) := by
  unfold OrderedHead
  infer_instance

def OrderedTail (target : Nat) (t a h : Nat) : Prop :=
  let V := a-t
  let r := target-V
  ∀ i : Nat, 1 ≤ i → i < r → 2*(h/(t-r+i+1))+i<V

def SideWitness (target : Nat) (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧
    (Residual target d t a h ∨ OrderedHead target d t a h ∧ OrderedTail target t a h)

def Paid (target : Nat) (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  paidCut f t a b≤f s ∨ SideWitness target f s d t a b ∨ SideWitness target f s d t b a

theorem Paid.swap {target : Nat} {f : Nat→Nat} {s d t a b : Nat} :
    Paid target f s d t a b → Paid target f s d t b a := by
  intro h
  rcases h with standard|left|right
  · exact Or.inl (by rwa [paidCut_swap])
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

def tailTest (target : Nat) (t a h : Nat) : Bool :=
  let V := a-t
  let r := target-V
  (List.range (r-1)).all fun j=>decide (2*(h/(t-r+(j+1)+1))+(j+1)<V)

private theorem tail_sound {target t a h : Nat} (test : tailTest target t a h=true) :
    OrderedTail target t a h := by
  intro i positive before
  unfold tailTest at test
  let V := a-t
  let r := target-V
  have h := List.all_eq_true.mp test (i-1) (List.mem_range.mpr (by omega))
  rw [show i-1+1=i by omega] at h
  exact of_decide_eq_true h

def sideCheck (target : Nat) (f : Nat→Nat) (s d t a b : Nat) (ordered : Bool) (h : Nat) : Bool :=
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (if ordered then decide (OrderedHead target d t a h) && tailTest target t a h
     else decide (Residual target d t a h))

private theorem side_sound {target : Nat} {f : Nat→Nat} {s d t a b : Nat} {ordered : Bool} {h : Nat}
    (ok : sideCheck target f s d t a b ordered h=true) : SideWitness target f s d t a b := by
  obtain ⟨paid,check⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨h,of_decide_eq_true paid,?_⟩
  cases ordered
  · exact Or.inl (of_decide_eq_true check)
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
  exact Or.inr ⟨of_decide_eq_true head,tail_sound tail⟩

private def budget (f : Nat→Nat) (s t a b : Nat) : Nat :=
  f b+pairs a-pairs t-(f s+1)

private def testSide (target : Nat) (f : Nat→Nat) (s d t a b : Nat) : Bool :=
  let h := budget f s t a b
  sideCheck target f s d t a b false h || sideCheck target f s d t a b true h

def reflects (target : Nat) (f : Nat→Nat) (s d t a b : Nat) : Bool :=
  decide (paidCut f t a b≤f s) || (testSide target f s d t a b || testSide target f s d t b a)

private theorem testSide_sound {target : Nat} {f : Nat→Nat} {s d t a b : Nat}
    (ok : testSide target f s d t a b=true) : SideWitness target f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with deficit | rank
  · exact side_sound deficit
  exact side_sound rank

theorem sound {target : Nat} {f : Nat→Nat} {s d t a b : Nat}
    (ok : reflects target f s d t a b=true) : Paid target f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with plain|other
  · exact Or.inl (of_decide_eq_true plain)
  rcases Bool.or_eq_true_iff.mp other with first|last
  · exact Or.inr (Or.inl (testSide_sound first))
  exact Or.inr (Or.inr (testSide_sound last))

theorem plain {target : Nat} {f : Nat→Nat} {s d t a b : Nat}
    (bound : f a+f b≤f s) : Paid target f s d t a b := by
  left
  exact (Nat.sub_le _ _).trans bound

private theorem side_actual {n target : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G target)
    (witness : SideWitness target f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  obtain ⟨h,paid,mode⟩ := witness
  let r := target-A.length
  rcases mode with ordinary|⟨head,tail⟩
  · have data := ordinary
    change 3≤(A++S).length-S.length ∧ _ at data
    simp only [List.length_append,Nat.add_sub_cancel] at data
    obtain ⟨size,large,space,small,remaining⟩ := data
    change 1≤r at large
    have exactOrder : A.length+r=target := by dsimp [r] at *;omega
    have absence : ¬ExteriorBlockReduction.ContainsExact G (A.length+r) := by rwa [exactOrder]
    exact (EvenSeparatorPaidCut.by_deficit G A S B once noCross
      size space small remaining right absence).trans paid
  have data := head
  change 3≤(A++S).length-S.length ∧ _ at data
  simp only [List.length_append,Nat.add_sub_cancel] at data
  obtain ⟨size,large,space,strong,first⟩ := data
  change 1≤r at large
  let k := r-1
  have eq : k+1=r := by dsimp [k];omega
  have exactOrder : A.length+(k+1)=target := by rw [eq];dsimp [r] at *;omega
  have absence : ¬ExteriorBlockReduction.ContainsExact G (A.length+(k+1)) := by rwa [exactOrder]
  have tail' : ∀ j,1≤j → j<k+1 →
      2*(h/(S.length-(k+1)+j+1))+j<A.length := by
    intro j lower upper
    rw [eq] at *
    unfold OrderedTail at tail
    simpa only [List.length_append,Nat.add_sub_cancel] using
      tail j lower (by simpa only [List.length_append,Nat.add_sub_cancel] using upper)
  exact (EvenSeparatorPaidCut.by_rank G A S B once noCross degree size
    (by rwa [eq]) strong (by rwa [eq]) tail' right absence).trans paid

theorem actual {n target : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G target)
    (certificate : Paid target f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  rcases certificate with plain|improveLeft|improveRight
  · exact (EvenPaidSeparator.bound G A S B once noCross f left right).trans plain
  · exact side_actual G A S B once noCross
      (fun x hx=>degree x (List.mem_append_left _ (List.mem_append_left _ hx)))
      right avoid improveLeft
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have onOther : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm (List.perm_append_comm (l₁:=S) (l₂:=A)),
      List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have move : SideWitness target f s d S.length (B++S).length (S++A).length := by
    simpa only [List.length_append,Nat.add_comm] using improveRight
  have upper := side_actual G B S A (swap.nodup_iff.mpr once)
    (fun y hy x hx e=>noCross x hx y hy (G.symmetric e))
    (fun x hx=>by
      have agree : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := swap.countP_eq _
      rw [agree]
      exact degree x (swap.subset (List.mem_append_left _ (List.mem_append_left _ hx))))
    onOther avoid move
  rwa [G.edgeCountIn_perm swap] at upper

#print axioms sound
#print axioms actual
end Erdos556External.OddPaidCuts
