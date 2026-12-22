module
import all Erdos556External.OddAdjustedRamp72Cuts
import all Erdos556External.Odd112CreditFormula
import all Erdos556External.AdaptiveTwoCutExecutableSound
import all Erdos556External.GraphDeficitCleaning

/-! Christian Hissibini, private. Cover the true head two-cuts by
paid edge credit, a prescribed dense path, or the cleaned left side. -/
namespace Erdos556External.OddAdjustedRamp72HeadTwoNumbers

open OddAdaptiveTwoCutFrontier
open OddAdjustedRamp72Cuts (headSurplus headSurplus_bounds)
set_option autoImplicit false

def Paid (m s t a z : Nat) : Prop :=
  let f := AdaptiveTwoCutExecutable.cap m (headSurplus m)
  f (a+t)+f (z+t)≤f s+max (Odd112CreditFormula.formula m t (a+t)) (Odd112CreditFormula.formula m t (z+t))

instance (m s t a z : Nat) : Decidable (Paid m s t a z) := by unfold Paid;infer_instance

def Fits (m a z d r reserve : Nat) : Prop :=
  z<3*(d+1) ∧ central z d≤a-r-2-reserve ∧ lowerPath m (a-r)≤d

instance (m a z d r reserve : Nat) : Decidable (Fits m a z d r reserve) := by unfold Fits;infer_instance

def smallSideBase (m t a z : Nat) : Nat :=
  AdaptiveTwoCutExecutable.cap m (headSurplus m) (z+t)+t*a+Nat.choose a 2

def Deficit (m s t a z : Nat) : Prop :=
  smallSideBase m t a z+4≤AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1+a

instance (m s t a z : Nat) : Decidable (Deficit m s t a z) := by unfold Deficit;infer_instance

def Clean (m s t a z r : Nat) : Prop :=
  r+5≤a ∧ r+2≤degreeAfter s (headSurplus m) t ∧
  smallSideBase m t a z+Nat.choose (r+1) 2<
    AdaptiveTwoCutExecutable.cap m (headSurplus m) s+1+(r+1)*(GraphDeficitCleaning.limit a r+1)

instance (m s t a z r : Nat) : Decidable (Clean m s t a z r) := by unfold Clean;infer_instance

private def check (m s t a z : Nat) : Bool :=
  let d := degreeAfter s (headSurplus m) t
  decide (Paid m s t a z) ||
  (decide (2≤t) &&
   (decide (a+2≤2*d ∧ (2*m+1≤a ∨ Fits m a z d 0 0)) ||
    (decide (5≤a ∧ Fits m a z d 0 2 ∧ Deficit m s t a z) ||
     (List.range 30).any fun i => decide (Fits m a z d (i+1) 2 ∧ Clean m s t a z (i+1)))))

def verify (m : Nat) : Bool :=
  (List.range 3).all fun i =>
    let s := 4*m+1+i
    (List.range 30).all fun t =>
      let lo := degreeAfter s (headSurplus m) t+1
      let hi := (s-t)/2
      (List.range (hi+1-lo)).all fun j =>
        let a := lo+j
        check m s t a (s-t-a)

theorem alternatives {m s t a z : Nat} (checked : verify m=true)
    (lower : 4*m+1≤s) (head : s<4*m+4) (few : t≤29)
    (side : degreeAfter s (headSurplus m) t+1≤a) (sorted : a≤z) (mass : a+z+t=s) :
    Paid m s t a z ∨ 2≤t ∧
    ((a+2≤2*degreeAfter s (headSurplus m) t ∧ (2*m+1≤a ∨ Fits m a z (degreeAfter s (headSurplus m) t) 0 0)) ∨
      (5≤a ∧ Fits m a z (degreeAfter s (headSurplus m) t) 0 2 ∧ Deficit m s t a z) ∨
      ∃ r, Fits m a z (degreeAfter s (headSurplus m) t) r 2 ∧ Clean m s t a z r) := by
  let lo := degreeAfter s (headSurplus m) t+1
  have host := List.all_eq_true.mp checked (s-(4*m+1)) (List.mem_range.mpr (by omega))
  have size : 4*m+1+(s-(4*m+1))=s := by omega
  rw [size] at host
  have sep := List.all_eq_true.mp host t (List.mem_range.mpr (by omega))
  have inside : a-lo<((s-t)/2)+1-lo := by dsimp only [lo] at *;omega
  have sideRow := List.all_eq_true.mp sep (a-lo) (List.mem_range.mpr inside)
  have sameA : lo+(a-lo)=a := by dsimp only [lo] at *;omega
  have sameZ : s-t-a=z := by omega
  change check m s t (lo+(a-lo)) (s-t-(lo+(a-lo)))=true at sideRow
  rw [sameA,sameZ] at sideRow
  rcases Bool.or_eq_true_iff.mp sideRow with paid | other
  · exact Or.inl (of_decide_eq_true paid)
  obtain ⟨enough,paths⟩ := Bool.and_eq_true_iff.mp other
  refine Or.inr ⟨of_decide_eq_true enough,?_⟩
  rcases Bool.or_eq_true_iff.mp paths with degree | other
  · exact Or.inl (of_decide_eq_true degree)
  right
  rcases Bool.or_eq_true_iff.mp other with deficit | clean
  · exact Or.inl (of_decide_eq_true deficit)
  obtain ⟨i,_,good⟩ := List.any_eq_true.mp clean
  exact Or.inr ⟨i+1,of_decide_eq_true good⟩

#print axioms alternatives

end Erdos556External.OddAdjustedRamp72HeadTwoNumbers
