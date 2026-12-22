module
import all Odd60RaisedRamp

/-! Closed form for the late C121 cap. Surplus seven reduces the
uniform surplus-eight cap by one at each of the 51 named residues. -/
namespace Erdos556External.Odd60LateCap

open Odd60RaisedRamp
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev cap (s : Nat) : Nat := ceiling 60 s

def countSeven (s : Nat) : Nat :=
  min 15 ((s-257)/4)+min 36 ((s-337)/4)

private theorem streak_step (start count s : Nat) (residue : start%4=1) :
    min count ((s+1-start)/4) = min count ((s-start)/4)+
      (if (s+1)%4=1 ∧ start+4≤s+1 ∧ s+1≤start+4*count then 1 else 0) := by
  rw [Nat.min_def,Nat.min_def]
  split_ifs <;> omega

private theorem count_step (s : Nat) :
    countSeven (s+1)=countSeven s+(if Odd60Ramp.seven 60 (s+1) then 1 else 0) := by
  have A := streak_step 257 15 s (by decide)
  have B := streak_step 337 36 s (by decide)
  unfold countSeven
  rw [A,B]
  by_cases member : Odd60Ramp.seven 60 (s+1)
  · rw [ite_eq_left member]
    obtain ⟨_,residue,first | second⟩ := member
    · have yes : (s+1)%4=1 ∧ 257+4≤s+1 ∧ s+1≤257+4*15 := ⟨residue,by omega,by omega⟩
      have no : ¬((s+1)%4=1 ∧ 337+4≤s+1 ∧ s+1≤337+4*36) := by omega
      rw [ite_eq_left yes,ite_eq_right no]
      omega
    · have no : ¬((s+1)%4=1 ∧ 257+4≤s+1 ∧ s+1≤257+4*15) := by omega
      have yes : (s+1)%4=1 ∧ 337+4≤s+1 ∧ s+1≤337+4*36 := ⟨residue,by omega,by omega⟩
      rw [ite_eq_left yes,ite_eq_right no]
      omega
  rw [ite_eq_right member]
  have noA : ¬((s+1)%4=1 ∧ 257+4≤s+1 ∧ s+1≤257+4*15) := by
    intro h
    exact member ⟨rfl,h.1,Or.inl ⟨h.2.1,h.2.2⟩⟩
  have noB : ¬((s+1)%4=1 ∧ 337+4≤s+1 ∧ s+1≤337+4*36) := by
    intro h
    exact member ⟨rfl,h.1,Or.inr ⟨h.2.1,h.2.2⟩⟩
  rw [ite_eq_right noA,ite_eq_right noB]
  omega

theorem late_degree {s : Nat} (late : 247≤s) :
    minimumDegree 60 s=(s+3)/4+(if Odd60Ramp.seven 60 s then 7 else 8) := by
  unfold minimumDegree Odd60Ramp.minimumDegree Odd60Ramp.surplus
  split_ifs <;> omega

theorem compensated (s : Nat) (late : 246≤s) :
    cap s+48+countSeven s=VariableHereditaryCore.ceiling 60 7 s := by
  induction s with
  | zero => omega
  | succ p ih =>
    by_cases boundary : p+1=246
    · rw [boundary]
      decide +kernel
    have old := ih (by omega)
    have actual := step 60 p (by omega)
    have generic := VariableHereditaryCore.ceiling_step 60 7 p (by omega)
    change cap (p+1)=cap p+(minimumDegree 60 (p+1)-1) at actual
    rw [late_degree (by omega : 247≤p+1)] at actual
    rw [actual,generic,count_step]
    split_ifs <;> omega

def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

def fastCap (s : Nat) : Nat :=
  if s<240 then
    if s≤120 then pairs s else pairs 120+pairs (s-120+1)
  else if s<246 then cap s else VariableHereditaryCore.ceiling 60 7 s-48-countSeven s

theorem fastCap_eq (s : Nat) : fastCap s=cap s := by
  by_cases small : s<240
  · rw [fastCap,ite_eq_left small,cap,before_raise 60 s (by omega),Odd60Ramp.below_first (by omega)]
    by_cases tiny : s≤120
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small (by omega : s≤2*60)]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,
      AdaptiveCutCaps.cap_middle (by omega : 2*60≤s) (by omega : s≤4*60)]
  rw [fastCap,ite_eq_right small]
  by_cases before : s<246
  · exact ite_eq_left before
  rw [ite_eq_right before,←compensated s (by omega)]
  omega

private theorem cap_step_mono (s : Nat) : cap s≤cap (s+1) := by
  by_cases before : s+1<240
  · rw [cap,cap,before_raise 60 s (by omega),before_raise 60 (s+1) (by omega),
      Odd60Ramp.below_first (by omega : s<4*60),Odd60Ramp.below_first (by omega : s+1<4*60)]
    by_cases tiny : s+1≤120
    · rw [AdaptiveCutCaps.cap_small (by omega : s≤2*60),AdaptiveCutCaps.cap_small (by omega : s+1≤2*60)]
      exact Nat.choose_le_choose 2 (by omega)
    rw [AdaptiveCutCaps.cap_middle (by omega : 2*60≤s) (by omega : s≤4*60),
      AdaptiveCutCaps.cap_middle (by omega : 2*60≤s+1) (by omega : s+1≤4*60)]
    exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _
  by_cases boundary : s+1=240
  · have h : s=239 := by omega
    rw [h]
    decide +kernel
  change ceiling 60 s≤ceiling 60 (s+1)
  rw [step 60 s (by omega)]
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
end Erdos556External.Odd60LateCap
