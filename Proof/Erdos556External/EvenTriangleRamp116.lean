module
public meta import Lean.PrivateName
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import all Erdos556External.EvenRelaxedCore116
import Lean

/-! Christian Hissibini. The four-cycle inequality compared with the
relaxed even ramp whose base is 4k-3. Positive coefficients certify
the whole interval from the exact polynomial identities. -/
namespace Erdos556External.EvenTriangleRamp116
set_option autoImplicit false

def variance (c : ℚ) : ℚ := (4*c/3+1/2)^2/2
def linear (c : ℚ) : ℚ := c^2+c/3
def loss (c : ℚ) : ℚ := 3/2*c*(c+1/2)^2
def coefficient (c : ℚ) : ℚ := 2*linear c+variance c+c^2

/-- The quarter increment is bounded below by (j/4-1/2);
the offset is bounded below by ((k-7)/6). -/
def ramp (k s : ℚ) : ℚ :=
  let b := 4*k-3
  4*k^2-6*k+2+(s*(s+1)-b*(b+1))/8+(s-b)*(k-10)/6

def phi (k s : ℚ) : ℚ :=
  coefficient (k-2)*ramp k s-variance (k-2)*(s*(s-1)/2)-loss (k-2)*s

macro "triangleRampFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.EvenRelaxedCore116 name.getId))

/-- The relaxed hereditary cap in the qualified reduction dominates the rational ramp. -/
theorem below_actual_ceiling {k s : Nat} (large : 116≤k) (above : EvenRelaxedCore116.base k≤s) :
    ramp (k : ℚ) (s : ℚ) ≤ (EvenRelaxedCore116.ceiling k s : ℚ) := by
  let b := EvenRelaxedCore116.base k
  have three : 3≤k := by omega
  have bValue : (b : ℚ) = 4*(k : ℚ)-3 := by
    change ((4*k-3 : Nat) : ℚ) = _
    rw [Nat.cast_sub (by omega : 3≤4*k)]
    push_cast
    ring
  have offsetN : k≤6*EvenRelaxedCore116.offset k+7 := by
    unfold EvenRelaxedCore116.offset
    omega
  have offsetQ : (k : ℚ)≤6*(EvenRelaxedCore116.offset k : ℚ)+7 := by exact_mod_cast offsetN
  have origin : EvenRelaxedCore116.ceiling k b = 2*((k-1)*(2*k-1)) := by
    rw [EvenRelaxedCore116.ceiling_above k b three (Nat.le_refl _)]
    change EvenRelaxedCore116.quarter (b-2)+EvenRelaxedCore116.offset k*(b-b)+
      EvenRelaxedCore116.quarter (b-2) = _
    rw [(triangleRampFact% Erdos556External.EvenRelaxedCore116.quarter_base) k three]
    simp <;> ring
  have initial : ramp (k : ℚ) (b : ℚ) ≤ (EvenRelaxedCore116.ceiling k b : ℚ) := by
    rw [origin]
    unfold ramp
    rw [bValue]
    push_cast [Nat.cast_sub (by omega : 1≤k),Nat.cast_sub (by omega : 1≤2*k)]
    ring_nf <;> exact le_rfl
  have ladder : ∀ d : Nat,
      ramp (k : ℚ) ((b+d : Nat) : ℚ) ≤ (EvenRelaxedCore116.ceiling k (b+d) : ℚ) := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using initial
    | succ d ih =>
      let p := b+d
      have old : ramp (k : ℚ) (p : ℚ) ≤ (EvenRelaxedCore116.ceiling k p : ℚ) := ih
      have stepN := EvenRelaxedCore116.ceiling_step k p three
        (show EvenRelaxedCore116.base k≤p from Nat.le_add_right b d)
      have step : (EvenRelaxedCore116.ceiling k (p+1) : ℚ) =
          (EvenRelaxedCore116.ceiling k p : ℚ)+(((p+2)/4 : Nat) : ℚ)+EvenRelaxedCore116.offset k := by
        exact_mod_cast stepN
      have quarterN : p≤4*((p+2)/4)+1 := by omega
      have quarterQ : (p : ℚ)≤4*(((p+2)/4 : Nat) : ℚ)+1 := by exact_mod_cast quarterN
      have increment : ramp (k : ℚ) ((p+1 : Nat) : ℚ) =
          ramp (k : ℚ) (p : ℚ)+((p : ℚ)-1)/4+((k : ℚ)-7)/6 := by
        unfold ramp
        push_cast
        ring
      change ramp (k : ℚ) ((p+1 : Nat) : ℚ) ≤ (EvenRelaxedCore116.ceiling k (p+1) : ℚ)
      rw [increment,step]
      linarith
  have reaches : b+(s-b)=s := Nat.add_sub_of_le above
  simpa only [reaches] using ladder (s-b)

private def negativeSlope (k : ℚ) : ℚ :=
  let n := 8*k-3
  variance (k-2)*(2*n-1)/2+loss (k-2)-
    coefficient (k-2)*((2*n+1)/8+(k-10)/6)

private def curvature (k : ℚ) : ℚ := coefficient (k-2)/4-variance (k-2)

private theorem end_identity (k : ℚ) :
    1728*phi k (8*k-3) = 248483846880+9207682668*(k-116)+
      127466336*(k-116)^2+781632*(k-116)^3+1792*(k-116)^4 := by
  unfold phi ramp coefficient variance linear loss
  ring

private theorem slope_identity (k : ℚ) :
    1728*negativeSlope k = 635218011+15291252*(k-116)+121736*(k-116)^2+320*(k-116)^3 := by
  unfold negativeSlope coefficient variance linear loss
  ring

private theorem curvature_identity (k : ℚ) :
    1728*curvature k = 1805598+32256*(k-116)+144*(k-116)^2 := by
  unfold curvature coefficient variance linear
  ring

private theorem phi_recenter (k s : ℚ) :
    phi k s = phi k (8*k-3)+(8*k-3-s)*negativeSlope k+(8*k-3-s)^2/2*curvature k := by
  unfold phi ramp negativeSlope curvature
  ring

theorem phi_positive {k s : ℚ} (lower : 116≤k) (upper : s≤8*k-3) : 0<phi k s := by
  have nonneg : 0≤k-116 := sub_nonneg.2 lower
  have atEnd : 0<phi k (8*k-3) := by
    have positive : 0<1728*phi k (8*k-3) := by
      rw [end_identity]
      positivity
    linarith
  have slope : 0<negativeSlope k := by
    have positive : 0<1728*negativeSlope k := by
      rw [slope_identity]
      positivity
    linarith
  have convex : 0<curvature k := by
    have positive : 0<1728*curvature k := by
      rw [curvature_identity]
      positivity
    linarith
  have gap : 0≤8*k-3-s := sub_nonneg.2 upper
  rw [phi_recenter]
  positivity

/-- The degree-distribution inequality yields a contradiction once its
actual graph count and the lower estimate on the relaxed ramp are supplied. -/
theorem contradiction {k s e : ℚ} (lower : 116≤k) (upper : s≤8*k-3)
    (dense : ramp k s < e)
    (count : coefficient (k-2)*e ≤ variance (k-2)*(s*(s-1)/2)+loss (k-2)*s) : False := by
  have cPos : 0<k-2 := by linarith
  have positive : 0<coefficient (k-2) := by
    unfold coefficient linear variance
    positivity
  have larger := mul_lt_mul_of_pos_left dense positive
  have exceeds := phi_positive lower upper
  unfold phi at exceeds
  linarith

#check phi_positive
#check below_actual_ceiling
#check contradiction
#print axioms phi_positive
#print axioms below_actual_ceiling
#print axioms contradiction

end Erdos556External.EvenTriangleRamp116
