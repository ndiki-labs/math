module
import all Odd58Ramp

/-! Closed form for the late C117 cap. Surplus seven reduces the
uniform surplus-eight cap by one at the specified residue classes. -/
namespace Erdos556External.Odd58LateCap

open Odd58Ramp
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev cap (s : Nat) : Nat := ceiling 58 s

def countSeven (s : Nat) : Nat := (s-237)/4+min 8 ((s-426)/4)

def effectiveSeven (s : Nat) : Prop := Odd58Ramp.seven 58 s ∧ 241≤s

instance (s : Nat) : Decidable (effectiveSeven s) := by unfold effectiveSeven; infer_instance

private theorem count_step (s : Nat) :
    countSeven (s+1)=countSeven s+(if effectiveSeven (s+1) then 1 else 0) := by
  have first : (s+1-237)/4=(s-237)/4+
      (if (s+1)%4=1 ∧ 241≤s+1 then 1 else 0) := by split_ifs <;> omega
  have second : min 8 ((s+1-426)/4)=min 8 ((s-426)/4)+
      (if (s+1)%4=2 ∧ 430≤s+1 ∧ s+1≤458 then 1 else 0) := by
    rw [Nat.min_def,Nat.min_def]
    split_ifs <;> omega
  unfold countSeven
  rw [first,second]
  have choice : effectiveSeven (s+1) ↔
      ((s+1)%4=1 ∧ 241≤s+1) ∨ ((s+1)%4=2 ∧ 430≤s+1 ∧ s+1≤458) := by
    unfold effectiveSeven Odd58Ramp.seven
    omega
  simp only [choice]
  split_ifs <;> omega

private theorem effective_iff {s : Nat} (later : 238≤s) :
    effectiveSeven s ↔ Odd58Ramp.seven 58 s := by
  unfold effectiveSeven Odd58Ramp.seven
  omega

private theorem step_degree {s : Nat} (late : 237≤s) :
    minimumDegree 58 s=(s+3)/4+(if effectiveSeven s then 7 else 8) := by
  by_cases early : s=237
  · subst s
    decide +kernel
  have later : 238≤s := by omega
  simp only [effective_iff later]
  unfold minimumDegree
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  apply max_eq_right
  by_cases reduced : Odd58Ramp.seven 58 s
  · rw [ite_eq_left reduced]
    have enough := ((effective_iff later).mpr reduced).2
    omega
  rw [ite_eq_right reduced]
  omega

theorem late_degree {s : Nat} (late : 240≤s) :
    minimumDegree 58 s=(s+3)/4+(if Odd58Ramp.seven 58 s then 7 else 8) := by
  rw [step_degree (by omega)]
  simp only [effective_iff (by omega : 238≤s)]

theorem compensated (s : Nat) (late : 236≤s) :
    cap s+71+countSeven s=VariableHereditaryCore.ceiling 58 7 s := by
  induction s with
  | zero => omega
  | succ p ih =>
    by_cases boundary : p+1=236
    · rw [boundary]
      decide +kernel
    have old := ih (by omega)
    have actual := step 58 p (by omega)
    have generic := VariableHereditaryCore.ceiling_step 58 7 p (by omega)
    change cap (p+1)=cap p+(minimumDegree 58 (p+1)-1) at actual
    rw [step_degree (by omega : 237≤p+1)] at actual
    rw [actual,generic,count_step]
    split_ifs <;> omega

def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

def fastCap (s : Nat) : Nat :=
  if s<232 then
    if s≤116 then pairs s else pairs 116+pairs (s-116+1)
  else if s<236 then cap s else VariableHereditaryCore.ceiling 58 7 s-71-countSeven s

theorem fastCap_eq (s : Nat) : fastCap s=cap s := by
  by_cases small : s<232
  · rw [fastCap,ite_eq_left small,cap,Odd58Ramp.below_first (by omega)]
    by_cases tiny : s≤116
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small (by omega : s≤2*58)]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,
      AdaptiveCutCaps.cap_middle (by omega : 2*58≤s) (by omega : s≤4*58)]
  rw [fastCap,ite_eq_right small]
  by_cases before : s<236
  · exact ite_eq_left before
  rw [ite_eq_right before,←compensated s (by omega)]
  omega

private theorem cap_step_mono (s : Nat) : cap s≤cap (s+1) := by
  by_cases before : s+1<232
  · rw [cap,cap,
      Odd58Ramp.below_first (by omega : s<4*58),Odd58Ramp.below_first (by omega : s+1<4*58)]
    by_cases tiny : s+1≤116
    · rw [AdaptiveCutCaps.cap_small (by omega : s≤2*58),AdaptiveCutCaps.cap_small (by omega : s+1≤2*58)]
      exact Nat.choose_le_choose 2 (by omega)
    rw [AdaptiveCutCaps.cap_middle (by omega : 2*58≤s) (by omega : s≤4*58),
      AdaptiveCutCaps.cap_middle (by omega : 2*58≤s+1) (by omega : s+1≤4*58)]
    exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _
  by_cases boundary : s+1=232
  · have h : s=231 := by omega
    rw [h]
    decide +kernel
  change ceiling 58 s≤ceiling 58 (s+1)
  rw [step 58 s (by omega)]
  exact Nat.le_add_right _ _

theorem cap_mono {a b : Nat} (h : a≤b) : cap a≤cap b := by
  induction b with
  | zero =>
    have eq : a=0 := by omega
    rw [eq]
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq]
    exact (ih (by omega)).trans (cap_step_mono b)

#print axioms compensated
#print axioms fastCap_eq
end Erdos556External.Odd58LateCap
