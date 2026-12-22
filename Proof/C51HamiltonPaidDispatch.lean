module
import all C51HamiltonPaidCut
import all OddPaidCuts

/-! Dispatch a numerical cut certificate to the historical paid cuts or to
a ranked insertion that starts with Hamiltonian closure. -/
namespace Erdos556External.C51HamiltonPaidDispatch

open RamseyC9 Even47Numerics

set_option autoImplicit false

def Side (target : Nat) (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧
    C51HamiltonPaidCut.check (a-t) (target-(a-t)) t (d-t) h=true

def Paid (target : Nat) (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  OddPaidCuts.Paid target f s d t a b ∨ Side target f s d t a b ∨ Side target f s d t b a

theorem Paid.swap {g : Nat} {f : Nat → Nat} {s d t a b : Nat} :
    Paid g f s d t a b → Paid g f s d t b a := by
  rintro (standard|left|right)
  · exact Or.inl standard.swap
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

def sideCheck (target : Nat) (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    C51HamiltonPaidCut.check (a-t) (target-(a-t)) t (d-t) h

def reflects (target : Nat) (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  OddPaidCuts.reflects target f s d t a b ||
  (sideCheck target f s d t a b || sideCheck target f s d t b a)

private theorem side_sound {target : Nat} {f : Nat → Nat} {s d t a b : Nat}
    (ok : sideCheck target f s d t a b=true) : Side target f s d t a b := by
  obtain ⟨budget,checked⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,of_decide_eq_true budget,checked⟩

theorem sound {target : Nat} {f : Nat → Nat} {s d t a b : Nat}
    (ok : reflects target f s d t a b=true) : Paid target f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with standard | better
  · exact Or.inl (OddPaidCuts.sound standard)
  rcases Bool.or_eq_true_iff.mp better with left | right
  · exact Or.inr (Or.inl (side_sound left))
  exact Or.inr (Or.inr (side_sound right))

private theorem side_actual {n target : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat → Nat} {s d : Nat} (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G target)
    (side : Side target f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  obtain ⟨h,cap,checked⟩ := side
  simp only [List.length_append,Nat.add_sub_cancel] at checked
  have positive := (C51HamiltonPaidCut.sound checked).1.2.1
  have targetEq : A.length+(target-A.length)=target := by omega
  exact (C51HamiltonPaidCut.bound G A S B once noCross degree checked right
    (by rwa [targetEq])).trans cap

theorem actual {n target : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat → Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G target)
    (cert : Paid target f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  rcases cert with standard | betterLeft | betterRight
  · exact OddPaidCuts.actual G A S B once noCross degree left right avoid standard
  · exact side_actual G A S B once noCross
      (fun x hx => degree x (List.mem_append_left _ (List.mem_append_left _ hx))) right avoid betterLeft
  have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have exchange : (B++S).Perm (S++B) := List.perm_append_comm
  have swap : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using rotate.trans (exchange.append_left A)
  have other : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm (List.perm_append_comm (l₁:=S) (l₂:=A)),
      List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have pay : Side target f s d S.length (B++S).length (S++A).length := by
    simpa only [List.length_append,Nat.add_comm] using betterRight
  have bound := side_actual G B S A (swap.nodup_iff.mpr once)
    (fun y hy x hx e => noCross x hx y hy (G.symmetric e))
    (fun x hx => by
      rw [show G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x from swap.countP_eq _]
      exact degree x (swap.subset (List.mem_append_left _ (List.mem_append_left _ hx))))
    other avoid pay
  rwa [G.edgeCountIn_perm swap] at bound

#print axioms sound
#print axioms actual
end Erdos556External.C51HamiltonPaidDispatch
