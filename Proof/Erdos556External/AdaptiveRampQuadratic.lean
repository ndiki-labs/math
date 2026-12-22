module
import all Erdos556External.OddFixedCutCaps188
import all Erdos556External.AdaptiveCutCaps

/-! Christian Hissibini, private. The exact quadratic lower bound
for a variable ramp and the two upper bounds below 4m. -/
namespace Erdos556External.AdaptiveRampQuadratic

open Erdos556 RamseyC9 VariableHereditaryCore
open OddFixedCutCaps188 (choose_two)
set_option autoImplicit false

private theorem ramp_at {m C : Nat} (room : 2*C+1≤m) (d : Nat) :
    4*(m : ℚ)^2+((m : ℚ)+(C : ℚ))*(d : ℚ)+(d : ℚ)^2/8≤
      (ceiling m C (4*m+d) : ℚ) := by
  induction d with
  | zero =>
    have atBase := base_value m C room
    simp only [Nat.add_zero,Nat.cast_zero,mul_zero,zero_pow (by decide : (2 : Nat)≠0),
      zero_div,add_zero]
    rw [atBase]
    push_cast
    ring_nf
    exact le_rfl
  | succ d ih =>
    let increment := (4*m+d+4)/4
    have naturalStep := ceiling_step m C (4*m+d) (by omega)
    have step : ceiling m C (4*m+(d+1))=ceiling m C (4*m+d)+increment+C := by
      simpa only [increment,Nat.add_assoc] using naturalStep
    have inc := Nat.le_of_lt_succ (show 4*m+d+1 < 4*increment+1 by dsimp only [increment];omega)
    have incZ : 4*(m : ℚ)+(d : ℚ)+1≤4*(increment : ℚ) := by exact_mod_cast inc
    rw [step]
    push_cast
    nlinarith only [ih,incZ]

theorem ramp_lower {m C s : Nat} (room : 2*C+1≤m) (lower : 4*m≤s) :
    (m : ℚ)*(s : ℚ)+(C : ℚ)*((s : ℚ)-4*(m : ℚ))+((s : ℚ)-4*(m : ℚ))^2/8≤
      (ceiling m C s : ℚ) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lower
  have result := ramp_at room d
  push_cast
  nlinarith only [result]

theorem short_cap {N m : Nat} (large : 128≤m) (colour : Erdos556.EdgeColouring N)
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬ MonochromaticCycle (2*m+1) colour) (xs : List (Fin N)) (nd : xs.Nodup)
    (lower : m≤xs.length) (upper : xs.length≤3*m) :
    ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      3*(m : ℚ)*(xs.length : ℚ)/2-(m : ℚ)^2 := by
  let M : ℚ := m
  let X : ℚ := xs.length
  have l : M≤X := by dsimp only [M,X];exact_mod_cast lower
  have u : X≤3*M := by dsimp only [M,X];exact_mod_cast upper
  have mPos : 0<M := by dsimp only [M,X];exact_mod_cast (show 0<m by omega)
  by_cases small : xs.length≤2*m
  · have cover := InitialHereditaryCore.complete_bound (colourGraph colour sym c) xs
    have got : ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤Nat.choose xs.length 2 := by
      exact_mod_cast cover
    have twice := choose_two (n := xs.length) (by omega)
    have high : X≤2*M := by dsimp only [M,X];exact_mod_cast small
    have factor := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr high)
    change 2*(Nat.choose xs.length 2 : ℚ)=X*(X-1) at twice
    change _≤3*M*X/2-M^2
    nlinarith only [got,twice,factor,l,mPos]
  have outside := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m)
    xs nd (by omega) (by omega) colour sym c absence
  have lift : ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      (Nat.choose (2*m) 2 : ℚ)+(Nat.choose (xs.length-2*m+1) 2 : ℚ) := by exact_mod_cast outside
  have first := choose_two (n := 2*m) (by omega)
  have last := choose_two (n := xs.length-2*m+1) (by omega)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at first
  simp only [Nat.cast_add,Nat.cast_sub (show 2*m≤xs.length by omega),Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] at last
  change 2*(Nat.choose (2*m) 2 : ℚ)=2*M*(2*M-1) at first
  change 2*(Nat.choose (xs.length-2*m+1) 2 : ℚ)=(X-2*M+1)*(X-2*M+1-1) at last
  have lo : 2*M≤X := by dsimp only [M,X];exact_mod_cast (show 2*m≤xs.length by omega)
  have factor := mul_nonneg (sub_nonneg.mpr lo) (show 0≤5*M-X-1 by
    have lowerM : (128 : ℚ)≤M := by dsimp only [M,X];exact_mod_cast large
    linarith)
  change _≤3*M*X/2-M^2
  nlinarith only [lift,first,last,factor,mPos]

theorem exact_cap {N m : Nat} (large : 128≤m) (colour : Erdos556.EdgeColouring N)
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (xs : List (Fin N)) (nd : xs.Nodup)
    (lower : 2*m≤xs.length) (upper : xs.length≤4*m) :
    2*((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      2*(m : ℚ)*(2*(m : ℚ)-1)+((xs.length : ℚ)-2*m)*((xs.length : ℚ)-2*m+1) := by
  have natural := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m)
    xs nd lower upper colour sym c absence
  have count : ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      (Nat.choose (2*m) 2 : ℚ)+(Nat.choose (xs.length-2*m+1) 2 : ℚ) := by exact_mod_cast natural
  have first := choose_two (n := 2*m) (by omega)
  have last := choose_two (n := xs.length-2*m+1) (by omega)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at first
  simp only [Nat.cast_add,Nat.cast_sub lower,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at last
  nlinarith only [first,last,count]

#print axioms ramp_lower
#print axioms short_cap
#print axioms exact_cap

end Erdos556External.AdaptiveRampQuadratic
