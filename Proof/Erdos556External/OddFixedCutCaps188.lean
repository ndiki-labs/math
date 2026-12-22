module
import all Erdos556External.OddFixedTripleArithmetic188
import all Erdos556External.OddFixedRamp188
import all Erdos556External.VariableSmallCutBudget

/-! Christian Hissibini, private. The three-group comparison uses the
exact fixed ramp and the true bound for the orders below its base. -/
namespace Erdos556External.OddFixedCutCaps188

open Erdos556 RamseyC9 VariableHereditaryCore
set_option autoImplicit false

private theorem ramp_at {m : Nat} (room : 45≤m) (d : Nat) :
    4*(m : ℚ)^2+((m : ℚ)+22)*(d : ℚ)+(d : ℚ)^2/8≤
      (ceiling m 22 (4*m+d) : ℚ) := by
  induction d with
  | zero =>
    have atBase := base_value m 22 room
    simp only [Nat.add_zero,Nat.cast_zero,mul_zero,zero_pow (by decide : (2 : Nat)≠0),
      zero_div,add_zero]
    rw [atBase]
    push_cast
    ring_nf
    exact le_rfl
  | succ d ih =>
    let increment := (4*m+d+4)/4
    have naturalStep := ceiling_step m 22 (4*m+d) (by omega)
    have step : ceiling m 22 (4*m+(d+1))=ceiling m 22 (4*m+d)+increment+22 := by
      simpa only [increment,Nat.add_assoc] using naturalStep
    have inc := Nat.le_of_lt_succ (show 4*m+d+1 < 4*increment+1 by dsimp only [increment];omega)
    have incZ : 4*(m : ℚ)+(d : ℚ)+1≤4*(increment : ℚ) := by exact_mod_cast inc
    rw [step]
    push_cast
    nlinarith only [ih,incZ]

theorem ramp_lower {m s : Nat} (large : 184≤m) (lower : 4*m≤s) :
    (m : ℚ)*(s : ℚ)+22*((s : ℚ)-4*(m : ℚ))+((s : ℚ)-4*(m : ℚ))^2/8≤
      (ceiling m 22 s : ℚ) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lower
  have result := ramp_at (m := m) (by omega) d
  push_cast
  nlinarith only [result]

theorem choose_two {n : Nat} (positive : 1≤n) :
    2*(Nat.choose n 2 : ℚ)=(n : ℚ)*((n : ℚ)-1) := by
  have natural := InitialHereditaryCore.choose_twice n
  have lift : ((2*Nat.choose n 2 : Nat) : ℚ)=((n*(n-1) : Nat) : ℚ) := by exact_mod_cast natural
  have difference : ((n-1 : Nat) : ℚ)=(n : ℚ)-1 := by
    rw [Nat.cast_sub positive]
    norm_num
  calc
    _ = ((2*Nat.choose n 2 : Nat) : ℚ) := by rw [Nat.cast_mul]; norm_num
    _ = ((n*(n-1) : Nat) : ℚ) := lift
    _ = _ := by rw [Nat.cast_mul,difference]

theorem short_cap {N m : Nat} (large : 184≤m) (colour : Erdos556.EdgeColouring N)
    (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬ MonochromaticCycle (2*m+1) colour) (xs : List (Fin N)) (nd : xs.Nodup)
    (lower : m≤xs.length) (upper : xs.length≤3*m) :
    ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤
      3*(m : ℚ)*(xs.length : ℚ)/2-(m : ℚ)^2 := by
  let M : ℚ := m
  let X : ℚ := xs.length
  have l : M≤X := by dsimp only [M,X]; exact_mod_cast lower
  have u : X≤3*M := by dsimp only [M,X]; exact_mod_cast upper
  have mPos : 0<M := by dsimp only [M]; exact_mod_cast (show 0<m by omega)
  by_cases small : xs.length≤2*m
  · have cover := InitialHereditaryCore.complete_bound (colourGraph colour sym c) xs
    have got : ((colourGraph colour sym c).edgeCountIn xs : ℚ)≤Nat.choose xs.length 2 := by
      exact_mod_cast cover
    have twice := choose_two (n := xs.length) (by omega)
    have high : X≤2*M := by dsimp only [M,X]; exact_mod_cast small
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
  have lo : 2*M≤X := by dsimp only [M,X]; exact_mod_cast (show 2*m≤xs.length by omega)
  have factor := mul_nonneg (sub_nonneg.mpr lo) (show 0≤5*M-X-1 by
    have lowerM : (184 : ℚ)≤M := by dsimp only [M]; exact_mod_cast large
    linarith)
  change _≤3*M*X/2-M^2
  nlinarith only [lift,first,last,factor,mPos]

#print axioms ramp_lower
#print axioms short_cap

end Erdos556External.OddFixedCutCaps188
