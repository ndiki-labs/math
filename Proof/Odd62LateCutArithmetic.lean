module
public meta import Lean.PrivateName
import all Odd62LateCuts
import all Erdos556External.FiniteBooleanRows

/-! Closed-form exact ramp caps used in the arithmetic test for the
late separators. Fixing the separator parameter at 29 is safe because
all exact cap functions are nondecreasing. -/
namespace Erdos556External.Odd62LateCutArithmetic

open Odd62Ramp Odd62LateCuts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

macro "rampStep%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62Ramp `Erdos556External.Odd62Ramp.step))

macro "rampIncrement%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62Ramp `Erdos556External.Odd62Ramp.increment))

private def correction (m s : Nat) : Nat :=
  (if 4*m+2≤s then 14 else 0) + (if 4*m+3≤s then 12 else 0) +
  (if 4*m+4≤s then 10 else 0) + (if 4*m+5≤s then (if m=62 then 7 else 6) else 0)

private theorem effect (p cutoff weight : Nat) :
    (if cutoff≤p+1 then weight else 0) =
      (if cutoff≤p then weight else 0)+(if p+1=cutoff then weight else 0) := by
  split_ifs <;> omega

private theorem correction_step (m p : Nat) :
    correction m p + surplus m (p+1) = correction m (p+1)+8 := by
  unfold correction surplus
  rw [effect p (4*m+2),effect p (4*m+3),effect p (4*m+4),effect p (4*m+5)]
  split_ifs <;> omega

private theorem compensated {m : Nat} (lo : 62≤m) (s : Nat) (large : 4*m+1≤s) :
    ceiling m s+(m+7)=VariableHereditaryCore.ceiling m 7 s+correction m s := by
  induction s with
  | zero => omega
  | succ p ih =>
    by_cases first : p+1=4*m+1
    · rw [first,Odd62Ramp.first]
      have initial := VariableHereditaryCore.base_value m 7 (by omega)
      have next := VariableHereditaryCore.ceiling_step m 7 (4*m) (by omega)
      rw [initial,show (4*m+4)/4=m+1 by omega] at next
      have clean : correction m (4*m+1)=0 := by
        unfold correction
        split_ifs <;> omega
      rw [next,clean]
      omega
    have old := ih (by omega)
    have prior := rampStep% m p (by omega)
    have next := VariableHereditaryCore.ceiling_step m 7 p (by omega)
    have inc : rampIncrement% m (p+1)=(p+4)/4+surplus m (p+1)-1 := by rfl
    have diff := correction_step m p
    have positive : 1≤surplus m (p+1) := by unfold surplus;split_ifs <;> omega
    rw [prior,next,inc]
    omega

private def pairs (s : Nat) : Nat := s*(s-1)/2

private theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

def fastCap (m s : Nat) : Nat :=
  if s≤4*m then (if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1))
  else VariableHereditaryCore.ceiling m 7 s+correction m s-(m+7)

theorem fast_eq {m : Nat} (lo : 62≤m) (s : Nat) : fastCap m s=exactCap m s := by
  by_cases small : s≤4*m
  · rw [fastCap,exactCap,ite_eq_left small,ite_eq_left small]
    by_cases low : s≤2*m
    · rw [ite_eq_left low,pairs_eq,AdaptiveCutCaps.cap_small low]
    rw [ite_eq_right low,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) small]
  rw [fastCap,exactCap,ite_eq_right small,ite_eq_right small]
  have same := compensated lo s (by omega)
  omega

private theorem mono_step {m : Nat} (lo : 62≤m) (s : Nat) :
    exactCap m s≤exactCap m (s+1) := by
  by_cases flat : s+1≤4*m
  · rw [exactCap,exactCap,ite_eq_left (by omega : s≤4*m),ite_eq_left flat]
    by_cases small : s+1≤2*m
    · rw [AdaptiveCutCaps.cap_small (by omega : s≤2*m),AdaptiveCutCaps.cap_small small]
      exact Nat.choose_le_choose 2 (by omega)
    · rw [AdaptiveCutCaps.cap_middle (by omega : 2*m≤s) (by omega),
        AdaptiveCutCaps.cap_middle (by omega : 2*m≤s+1) flat]
      have h : Nat.choose (s-2*m+1) 2≤Nat.choose (s+1-2*m+1) 2 := Nat.choose_le_choose 2 (by omega)
      omega
  · have after : exactCap m (s+1)=ceiling m (s+1) := ite_eq_right flat
    rw [after]
    by_cases base : s=4*m
    · rw [base,Odd62Ramp.first,exactCap,ite_eq_left (Nat.le_refl _),
        AdaptiveCutCaps.cap_ramp (by omega) (Nat.le_refl _),
        VariableHereditaryCore.base_value m 13 (by omega)]
      omega
    rw [exactCap,ite_eq_right (by omega : ¬s≤4*m),rampStep% m s (by omega)]
    omega

theorem mono {m : Nat} (lo : 62≤m) {a b : Nat} (ordered : a≤b) :
    exactCap m a≤exactCap m b := by
  induction b with
  | zero =>
    have same : a=0 := by omega
    rw [same]
  | succ b ih =>
    by_cases same : a=b+1
    · subst a
      exact Nat.le_refl _
    exact (ih (by omega)).trans (mono_step lo b)

#print axioms fast_eq
#print axioms mono
end Erdos556External.Odd62LateCutArithmetic
