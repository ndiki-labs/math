module
import all Erdos556External.OddFixedLayerGrowth188

/-! Christian Hissibini, private. Saturation follows from three advances
on the actual cut order. The proof uses a common threshold for both dense
colours, and establishes the bound on the number of layers symbolically. -/
namespace Erdos556External.OddFixedLayerStop188

open OddFixedLayerGrowth188
set_option autoImplicit false

private theorem crossing (order : Nat → Nat) (mono : Monotone order)
    (start stride steps target : Nat) (room : target≤order start+stride*steps)
    (grow : ∀ k, k<steps → order (start+k)<target →
      order (start+k)+stride≤order (start+k+1)) :
    target≤order (start+steps) := by
  by_contra! short
  have initialPhase (k : Nat) (within : k≤steps) : order (start+k)<target :=
    (mono (show start+k≤start+steps by omega)).trans_lt short
  have reach : ∀ k, k≤steps → order start+stride*k≤order (start+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro within
      have same : start+(k+1)=start+k+1 := by omega
      have previous := ih (by omega)
      have advance := grow k (by omega) (initialPhase k (by omega))
      rw [Nat.mul_succ, same]
      omega
  exact (not_lt_of_ge (room.trans (reach steps (Nat.le_refl _)))) short

private def firstSteps (m : Nat) : Nat :=
  (firstTarget m-(4*m+1)+11)/12

private def sharedSteps (m : Nat) : Nat := sharedTarget m-firstTarget m

private def lastSteps (m : Nat) : Nat := (7*m-4-sharedTarget m+1)/2

theorem saturation {m : Nat} (large : 184≤m) (order : Nat → Nat)
    (mono : Monotone order) (initial : 4*m+1≤order 0)
    (first : ∀ j, j≤m-5 → order j<firstTarget m → order j+12≤order (j+1))
    (shared : ∀ j, j≤m-5 → order j<sharedTarget m → order j+1≤order (j+1))
    (noLarge : ∀ j, j≤m-5 → order j<7*m-4) :
    ∃ j, j≤m-5 ∧ sharedTarget m≤order j ∧ order (j+1)-order j≤1 := by
  let a := firstSteps m
  let b := sharedSteps m
  let c := lastSteps m
  have layers : a+b+c≤m-5 := by
    dsimp only [a,b,c,firstSteps,sharedSteps,lastSteps,firstTarget,sharedTarget]
    omega
  have firstRoom : firstTarget m≤order 0+12*a := by
    dsimp only [a,firstSteps,firstTarget]
    omega
  have firstHit : firstTarget m≤order a := by
    have result := crossing order mono 0 12 a (firstTarget m) firstRoom (by
      intro k within short
      simp only [Nat.zero_add] at short ⊢
      exact first k (by omega) short)
    simpa only [Nat.zero_add] using result
  have sharedRoom : sharedTarget m≤order a+1*b := by dsimp only [b,sharedSteps];omega
  have sharedHit := crossing order mono a 1 b (sharedTarget m) sharedRoom
    (by intro k within short;exact shared (a+k) (by omega) short)
  by_contra! absent
  have lastRoom : 7*m-4≤order (a+b)+2*c := by dsimp only [c,lastSteps];omega
  have lastHit := crossing order mono (a+b) 2 c (7*m-4) lastRoom (by
    intro k within _
    have retained := sharedHit.trans (mono (show a+b≤a+b+k by omega))
    have advancing := absent (a+b+k) (by omega) retained
    omega)
  exact (not_lt_of_ge lastHit) (noLarge (a+b+c) layers)

theorem exterior_margin {m order exterior : Nat} (large : 87≤m)
    (reached : sharedTarget m≤order) (cover : order+exterior=8*m+1) :
    4*exterior≤9*m+3 := by
  unfold sharedTarget at reached
  omega

#print axioms saturation
#print axioms exterior_margin

end Erdos556External.OddFixedLayerStop188
