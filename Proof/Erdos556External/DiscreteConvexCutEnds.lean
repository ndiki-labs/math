module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. An integer convex budget is controlled
by its two ends. This is the coverage argument for checking selected
orders when the two glued sizes move in opposite directions. -/
namespace Erdos556External.DiscreteConvexCutEnds

set_option autoImplicit false

def Convex (f : Nat→Nat) (lo hi : Nat) : Prop :=
  ∀ x,lo≤x → x+2≤hi → 2*f (x+1)≤f x+f (x+2)

private theorem slope_order {f : Nat→Nat} {lo hi : Nat} (convex : Convex f lo hi)
    {i j : Nat} (lower : lo≤i) (order : i≤j) (upper : j+1≤hi) :
    (f (i+1) : Int)-(f i : Int)≤(f (j+1) : Int)-(f j : Int) := by
  by_cases same : i=j
  · subst j
    exact Int.le_refl _
  have prev : i≤j-1 := by omega
  have earlier := slope_order convex lower prev (by omega)
  have adjacent := convex (j-1) (by omega) (by omega)
  rw [show j-1+1=j by omega] at earlier adjacent
  rw [show j-1+2=j+1 by omega] at adjacent
  omega
termination_by j
decreasing_by omega

private theorem ascent {f : Nat→Nat} {lo x : Nat} (lower : lo≤x)
    (higher : f lo<f x) : ∃ i,lo≤i ∧ i<x ∧ f i<f (i+1) := by
  have proper : lo<x :=
    Nat.lt_of_le_of_ne lower (fun same => (Nat.lt_irrefl (f x)) (same ▸ higher))
  by_cases tail : f (x-1)<f x
  · exact ⟨x-1,by omega,by omega,by rwa [show x-1+1=x by omega]⟩
  obtain ⟨i,inside,before,step⟩ := ascent (by omega : lo≤x-1) (by omega : f lo<f (x-1))
  exact ⟨i,inside,by omega,step⟩
termination_by x
decreasing_by omega

theorem of_endcaps {f : Nat→Nat} {lo hi x bound : Nat} (convex : Convex f lo hi)
    (lower : lo≤x) (upper : x≤hi) (left : f lo≤bound) (right : f hi≤bound) :
    f x≤bound := by
  apply Nat.le_of_not_gt
  intro tooLarge
  obtain ⟨i,iLower,iUpper,strict⟩ := ascent (f := f) lower (Nat.lt_of_le_of_lt left tooLarge)
  have stepFrom (j : Nat) (after : x≤j) (inside : j+1≤hi) : f j≤f (j+1) := by
    have compare := slope_order convex iLower (by omega : i≤j) inside
    omega
  have force : ∀ k,k≤hi-x → f x≤f (x+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro checked
      exact Nat.le_trans (ih (by omega)) (stepFrom (x+k) (by omega) (by omega))
  have final := force (hi-x) (Nat.le_refl _)
  rw [show x+(hi-x)=hi by omega] at final
  omega

theorem glued {f : Nat→Nat} {lo hi separator total : Nat} (room : hi≤total)
    (first : Convex f (lo+separator) (hi+separator))
    (last : Convex f (total-hi) (total-lo)) :
    Convex (fun x=>f (x+separator)+f (total-x)) lo hi := by
  intro x low high
  have left := first (x+separator) (by omega) (by omega)
  have right := last (total-(x+2)) (by omega) (by omega)
  have first1 : x+separator+1=x+1+separator := by omega
  have first2 : x+separator+2=x+2+separator := by omega
  have last1 : total-(x+2)+1=total-(x+1) := by omega
  have last2 : total-(x+2)+2=total-x := by omega
  rw [first1,first2] at left
  rw [last1,last2] at right
  dsimp
  omega

#print axioms of_endcaps
#print axioms glued

end Erdos556External.DiscreteConvexCutEnds
