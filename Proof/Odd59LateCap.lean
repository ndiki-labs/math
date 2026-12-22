module
import all Odd59Ramp

/-! Closed form for the late C119 cap. Surplus seven reduces the
uniform surplus-eight cap by one at each fourth order from 257. -/
namespace Erdos556External.Odd59LateCap

open Odd59Ramp
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev cap (s : Nat) : Nat := ceiling 59 s

def countSeven (s : Nat) : Nat := (s-253)/4

private theorem count_step (s : Nat) :
    countSeven (s+1)=countSeven s+(if Odd59Ramp.seven 59 (s+1) then 1 else 0) := by
  by_cases placed : Odd59Ramp.seven 59 (s+1)
  · rw [if_pos placed]
    obtain ⟨_,residue,lower⟩ := placed
    unfold countSeven
    omega
  rw [if_neg placed]
  have outside : ¬((s+1)%4=1 ∧ 257≤s+1) :=
    fun h=>placed ⟨rfl,h.1,h.2⟩
  unfold countSeven
  omega

theorem late_degree {s : Nat} (late : 241≤s) :
    minimumDegree 59 s=(s+3)/4+(if Odd59Ramp.seven 59 s then 7 else 8) := by
  unfold minimumDegree
  split_ifs <;> omega

theorem compensated (s : Nat) (late : 240≤s) :
    cap s+73+countSeven s=VariableHereditaryCore.ceiling 59 7 s := by
  induction s with
  | zero => omega
  | succ p ih =>
    by_cases boundary : p+1=240
    · rw [boundary]
      decide +kernel
    have old := ih (by omega)
    have actual := step 59 p (by omega)
    have generic := VariableHereditaryCore.ceiling_step 59 7 p (by omega)
    change cap (p+1)=cap p+(minimumDegree 59 (p+1)-1) at actual
    rw [late_degree (by omega : 241≤p+1)] at actual
    rw [actual,generic,count_step]
    split_ifs <;> omega

def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

def fastCap (s : Nat) : Nat :=
  if s<236 then
    if s≤118 then pairs s else pairs 118+pairs (s-118+1)
  else if s<240 then cap s else VariableHereditaryCore.ceiling 59 7 s-73-countSeven s

theorem fastCap_eq (s : Nat) : fastCap s=cap s := by
  by_cases small : s<236
  · rw [fastCap,ite_eq_left small,cap,Odd59Ramp.below_first (by omega)]
    by_cases tiny : s≤118
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small (by omega : s≤2*59)]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,
      AdaptiveCutCaps.cap_middle (by omega : 2*59≤s) (by omega : s≤4*59)]
  rw [fastCap,ite_eq_right small]
  by_cases before : s<240
  · exact ite_eq_left before
  rw [ite_eq_right before,←compensated s (by omega)]
  omega

private theorem cap_step_mono (s : Nat) : cap s≤cap (s+1) := by
  by_cases before : s+1<236
  · rw [cap,cap,
      Odd59Ramp.below_first (by omega : s<4*59),Odd59Ramp.below_first (by omega : s+1<4*59)]
    by_cases tiny : s+1≤118
    · rw [AdaptiveCutCaps.cap_small (by omega : s≤2*59),AdaptiveCutCaps.cap_small (by omega : s+1≤2*59)]
      exact Nat.choose_le_choose 2 (by omega)
    rw [AdaptiveCutCaps.cap_middle (by omega : 2*59≤s) (by omega : s≤4*59),
      AdaptiveCutCaps.cap_middle (by omega : 2*59≤s+1) (by omega : s+1≤4*59)]
    exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _
  by_cases boundary : s+1=236
  · have h : s=235 := by omega
    rw [h]
    decide +kernel
  change ceiling 59 s≤ceiling 59 (s+1)
  rw [step 59 s (by omega)]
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
end Erdos556External.Odd59LateCap
