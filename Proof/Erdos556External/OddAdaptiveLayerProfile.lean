module
public meta import Lean.PrivateName
import all Erdos556External.OddFixedLayerStop188
import Lean

/-! Christian Hissibini, private. The first phase uses eight additions
at the adapted ramp. The common threshold and the final stopping bound
are unchanged. This module uses the later separate source revision. -/
namespace Erdos556External.OddAdaptiveLayerProfile

open OddFixedLayerGrowth188
set_option autoImplicit false

macro "adaptiveGrowthFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddFixedLayerGrowth188 name.getId))

macro "adaptiveLayerFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddFixedLayerStop188 name.getId))

theorem grow_eight {m t p q e : Nat} (large : 95≤m) (cover : t+p=8*m+1)
    (initial : 4*m+1≤t) (phase : t<firstTarget m) (density : medium m≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) : 8≤q := by
  by_contra! low
  unfold firstTarget at phase
  have allowed := (adaptiveGrowthFact% Erdos556External.OddFixedLayerGrowth188.allowed_quantum)
    (by omega : 87≤m) cover (by omega : 2*m≤p) density budget
  let M : Int := m
  let T : Int := t
  have f : 0≤57*M-10*T := by dsimp only [M,T];omega
  have g : 0≤3*(57*M+10*T)-10*(24*M+10) := by dsimp only [M,T];omega
  have convex := mul_nonneg f g
  have gap := mul_nonneg (show 0≤M by dsimp only [M];omega)
    (show 0≤133*M-12500 by dsimp only [M];omega)
  have less := mul_nonneg (show 0≤4*M-5 by dsimp only [M];omega)
    (show 0≤7-(q : Int) by omega)
  change 42*M^2-6*M≤3*T^2-(24*M+10)*T+80*M^2+64*M+8+
    4*(4*M-5)*(q : Int) at allowed
  nlinarith only [allowed,convex,gap,less]

theorem saturation {m : Nat} (large : 95≤m) (order : Nat → Nat)
    (mono : Monotone order) (initial : 4*m+1≤order 0)
    (first : ∀ j, j≤m-5 → order j<firstTarget m → order j+8≤order (j+1))
    (shared : ∀ j, j≤m-5 → order j<sharedTarget m → order j+1≤order (j+1))
    (noLarge : ∀ j, j≤m-5 → order j<7*m-4) :
    ∃ j, j≤m-5 ∧ sharedTarget m≤order j ∧ order (j+1)-order j≤1 := by
  let a := (firstTarget m-(4*m+1)+7)/8
  let b := sharedTarget m-firstTarget m
  let c := (7*m-4-sharedTarget m+1)/2
  have layers : a+b+c≤m-5 := by dsimp only [a,b,c,firstTarget,sharedTarget];omega
  have firstRoom : firstTarget m≤order 0+8*a := by dsimp only [a,firstTarget];omega
  have firstHit : firstTarget m≤order a := by
    have result := (adaptiveLayerFact% Erdos556External.OddFixedLayerStop188.crossing)
      order mono 0 8 a (firstTarget m) firstRoom (by
        intro k inside short
        simp only [Nat.zero_add] at short ⊢
        exact first k (by omega) short)
    simpa only [Nat.zero_add] using result
  have sharedRoom : sharedTarget m≤order a+1*b := by dsimp only [b];omega
  have sharedHit := (adaptiveLayerFact% Erdos556External.OddFixedLayerStop188.crossing)
    order mono a 1 b (sharedTarget m) sharedRoom
    (by intro k inside short;exact shared (a+k) (by omega) short)
  by_contra! absent
  have lastRoom : 7*m-4≤order (a+b)+2*c := by dsimp only [c];omega
  have lastHit := (adaptiveLayerFact% Erdos556External.OddFixedLayerStop188.crossing)
    order mono (a+b) 2 c (7*m-4) lastRoom (by
      intro k inside _
      have retained := sharedHit.trans (mono (show a+b≤a+b+k by omega))
      have advance := absent (a+b+k) (by omega) retained
      omega)
  exact (not_lt_of_ge lastHit) (noLarge (a+b+c) layers)

#print axioms grow_eight
#print axioms saturation

end Erdos556External.OddAdaptiveLayerProfile
