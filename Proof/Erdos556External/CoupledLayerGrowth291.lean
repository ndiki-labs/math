module
import all Erdos556External.ActualLayerBudget
import all Erdos556External.ExteriorStrictQuarter
import all Erdos556External.CoupledLayerLengths291
import all Erdos556External.BalancedCutProduct
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! R67 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower701 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualSaturatedStage291.recruit. -/

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-REDUCTION-COUCHES.md, first phase of the actual layers.
Selected target: while 4m+1 <= t <=293m/50, the next REAL cut increase
is at least five. The exterior bound is proved, not a supplied premise.
Initial departure, dominant-colour choice and side ceiling are explicit.
New sufficient profile for m>=291; required support, not an independent progress unit.
-/
namespace Erdos556External.CoupledLayerGrowth291
open RamseyC9 Erdos556 BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

private theorem choose_twice (r : Nat) :
    2*(Nat.choose r 2 : Int)=(r : Int)*((r : Int)-1) := by
  by_cases zero : r=0
  · simp [zero]
  · have positive : 1 ≤ r := by omega
    have raw : 2*Nat.choose r 2=r*(r-1) := by
      have h := (Nat.add_one_mul_choose_eq (r-1) 1).symm
      have pred : r-1+1=r := by omega
      simpa only [Nat.choose_one_right,pred,Nat.mul_comm] using h
    have lifted := congrArg (fun x : Nat => (x : Int)) raw
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub positive,Nat.cast_one] using lifted

private theorem first_phase_impossible (m t z q e : Nat) (tail : 291 ≤ m)
    (total : t+z=8*m+1) (lower : 4*m+1 ≤ t) (upper : 50*t ≤ 293*m) (small : q ≤ 4)
    (dense : 32*m*m+4*m ≤ 3*e)
    (budget : e ≤ t*t/4+z+(4*m-5)*q+Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2) : False := by
  have zLower : 2*m ≤ z := by omega
  have sidePositive : 5 ≤ 4*m := by omega
  have floor : 4*(t*t/4) ≤ t*t := by omega
  have qCap := Nat.mul_le_mul_left (4*m-5) small
  have scaled : 4*e ≤ t*t+4*z+16*(4*m-5)+4*Nat.choose (2*m) 2+4*Nat.choose (z-2*m+1) 2 := by omega
  have bound := Int.ofNat_le.mpr scaled
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub sidePositive] at bound
  have first := choose_twice (2*m)
  have second := choose_twice (z-2*m+1)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub zLower] at first second
  let M : Int := m
  let T : Int := t
  let E : Int := e
  have zEq : (z : Int)=8*M+1-T := by dsimp only [M];omega
  have capFormula : 4*(Nat.choose (2*m) 2 : Int)+4*(Nat.choose (z-2*m+1) 2 : Int)=
      8*M*M-4*M+2*(8*M+1-T-2*M+1)*(8*M+1-T-2*M) := by
    calc
      _ = 2*(2*(Nat.choose (2*m) 2 : Int))+2*(2*(Nat.choose (z-2*m+1) 2 : Int)) := by ring
      _ = _ := by rw [first,second,zEq];dsimp only [M];ring
  let P := 3*T*T-(24*M+10)*T+80*M*M+128*M-72
  have normalize : P=T*T+4*(z : Int)+16*(4*M-5)+
      4*(Nat.choose (2*m) 2 : Int)+4*(Nat.choose (z-2*m+1) 2 : Int) := by
    calc
      _ = T*T+4*(z : Int)+16*(4*M-5)+
          (4*(Nat.choose (2*m) 2 : Int)+4*(Nat.choose (z-2*m+1) 2 : Int)) := by
        rw [capFormula,zEq];dsimp only [P];ring
      _ = _ := by ring
  have b : 4*E ≤ P := by dsimp only [E,T,M] at normalize ⊢;omega
  have d := Int.ofNat_le.mpr dense
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
  change 32*M*M+4*M ≤ 3*E at d
  let A := T-(4*M+1)
  let B := 293*M-50*T
  let W := 93*M-50
  let DL := (32*M-248)*M+237
  let DU := (2159*M-480500)*M+540000
  let D := -9*T*T+(72*M+30)*T-112*M*M-368*M+216
  have mPos : 0 < M := by dsimp only [M];omega
  have aNonnegative : 0 ≤ A := by dsimp only [A,T,M];omega
  have bNonnegative : 0 ≤ B := by dsimp only [B,T,M];omega
  have wPositive : 0 < W := by dsimp only [W,M];omega
  have dlPositive : 0 < DL := by
    have h : 0 ≤ (32*M-248)*M := mul_nonneg (by dsimp only [M];omega) (by omega)
    dsimp only [DL];omega
  have duPositive : 0 < DU := by
    have h : 0 ≤ (2159*M-480500)*M := mul_nonneg (by dsimp only [M];omega) (by omega)
    dsimp only [DU];omega
  have weights : B+50*A=W := by dsimp only [A,B,W];ring
  have positiveWeight : 0 < B*2500*DL+50*A*DU := by
    have firstNonnegative : 0 ≤ B*2500*DL := mul_nonneg (mul_nonneg bNonnegative (by decide)) (by omega)
    have secondNonnegative : 0 ≤ 50*A*DU := mul_nonneg (mul_nonneg (by decide) aNonnegative) (by omega)
    by_cases zero : A=0
    · have bPositive : 0 < B := by omega
      have firstPositive := mul_pos (mul_pos bPositive (by decide : (0 : Int) < 2500)) dlPositive
      omega
    · have aPositive : 0 < A := by omega
      have secondPositive := mul_pos (mul_pos (by decide : (0 : Int) < 50) aPositive) duPositive
      omega
  have convexTerm : 0 ≤ 450*W*A*B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by decide) (by omega)) aNonnegative) bNonnegative
  have identity : 2500*W*D=B*2500*DL+50*A*DU+450*W*A*B := by
    dsimp only [W,D,B,DL,A,DU];ring
  have positiveD : 0 < D := by
    apply lt_of_not_ge
    intro nonpositive
    have nonpositiveProduct : 2500*W*D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by decide) (by omega)) nonpositive
    omega
  have difference : D=128*(M*M)+16*M-3*P := by dsimp only [D,P];ring
  have scaleB := mul_le_mul_of_nonneg_left b (by decide : (0 : Int) ≤ 3)
  have scaleD := mul_le_mul_of_nonneg_left d (by decide : (0 : Int) ≤ 4)
  have lowBound : 128*(M*M)+16*M ≤ 12*E := by
    calc
      _ = 4*(32*M*M+4*M) := by ring
      _ ≤ 4*(3*E) := scaleD
      _ = _ := by ring
  have upperBound : 12*E ≤ 3*P := by
    calc
      _ = 3*(4*E) := by ring
      _ ≤ _ := scaleB
  omega

theorem actual_first_phase_adds_five {m j : Nat} (tail : 291 ≤ m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (stepBudget : j ≤ CoupledLayerLengths291.sourceSteps m)
    (sideSizes : ∀ i,(stage initial colour blue j i).length ≤ 4*m-4)
    (dominant : (32*m*m+4*m+2)/3 ≤ (colourGraph colour symmetric blue).edgeCount)
    (lower : 4*m+1 ≤ (pool (stage initial colour blue j)).length)
    (upper : 50*(pool (stage initial colour blue j)).length ≤ 293*m) :
    (pool (stage initial colour blue j)).length+5 ≤ (pool (stage initial colour blue (j+1))).length := by
  let sides := stage initial colour blue j
  let t := (pool sides).length
  let z := (exterior sides).length
  let q := (pool (stage initial colour blue (j+1))).length-t
  have room := (CoupledLayerLengths291.retained_J_paths_after_tail_steps tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree stepBudget).1
  obtain ⟨distinct,apart,_,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  have cutDistinct : (pool sides).Nodup := List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have total : t+z=8*m+1 := by
    have h := (exterior_partition sides cutDistinct).length_eq
    simpa only [List.length_append,List.length_finRange] using h
  change 4*m+1 ≤ t at lower
  change 50*t ≤ 293*m at upper
  have exteriorBound := ExteriorStrictQuarter.source_exterior_bound (by omega : 2 ≤ m) (exterior sides)
    ((List.nodup_finRange _).filter _) (by change 2*m ≤ z;omega) (by change z ≤ 4*m;omega)
    colour symmetric blue cycleFree
  change (colourGraph colour symmetric blue).edgeCountIn (exterior sides) ≤
    Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2 at exteriorBound
  have actualBudget := ActualLayerBudget.actual_stage_budget (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree
    (4*m-4) (by omega) sideSizes
  have cutProduct := BalancedCutProduct.product_cap (sides false).length (sides true).length
  have sidesTotal : (sides false).length+(sides true).length=t := by
    simp only [t,pool,List.length_append]
  rw [sidesTotal] at cutProduct
  have capSub : 4*m-4-1=4*m-5 := by omega
  have count : (colourGraph colour symmetric blue).edgeCount ≤
      t*t/4+z+(4*m-5)*q+Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2 := by
    change (colourGraph colour symmetric blue).edgeCount ≤
      (sides false).length*(sides true).length+z+(4*m-4-1)*q+
      (colourGraph colour symmetric blue).edgeCountIn (exterior sides) at actualBudget
    rw [capSub] at actualBudget
    omega
  have growth := exact_growth initial colour blue j
  by_cases small : q ≤ 4
  · exact False.elim (first_phase_impossible m t z q _ tail total lower upper small (by omega) count)
  · change t+5 ≤ _
    dsimp only [q,t,sides] at small ⊢
    omega


theorem actual_first_threshold_crossing {m : Nat} (tail : 291 ≤ m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1 ≤ (pool initial).length)
    (sideSizes : ∀ j,j ≤ (93*m+249)/250 → ∀ i,(stage initial colour blue j i).length ≤ 4*m-4)
    (dominant : (32*m*m+4*m+2)/3 ≤ (colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j ≤ (93*m+249)/250 ∧ 293*m < 50*(pool (stage initial colour blue j)).length := by
  classical
  apply Classical.byContradiction
  intro none
  let b := (93*m+249)/250
  let order (j : Nat) := (pool (stage initial colour blue j)).length
  have noCrossing (j : Nat) (bound : j ≤ b) : 50*order j ≤ 293*m :=
    Nat.le_of_not_gt (fun high => none ⟨j,bound,high⟩)
  have start : 4*m+1 ≤ order 0 := initialLower
  have iterated : ∀ j,j ≤ b → order 0+5*j ≤ order j := by
    intro j
    induction j with
    | zero => intro _;omega
    | succ j ih =>
      intro within
      have previous := ih (by omega)
      have growth := actual_first_phase_adds_five tail initial colour symmetric blue initialPaths
        initialDistinct initialApart initialIndependent cycleFree
        (by dsimp only [b,CoupledLayerLengths291.sourceSteps] at *;omega)
        (sideSizes j (by omega)) dominant (by change 4*m+1 ≤ order j;omega)
        (noCrossing j (by omega))
      change order j+5 ≤ order (j+1) at growth
      omega
  have last := iterated b (Nat.le_refl _)
  have cap := noCrossing b (Nat.le_refl _)
  have ceiling : 93*m ≤ 250*b := by dsimp only [b];omega
  omega


private theorem second_band_below_six (m t : Nat) (positive : 1 ≤ m)
    (threshold : 9*((t-4*m)*(t-4*m)) ≤ 32*(m*m)) : t < 6*m+1 := by
  apply lt_of_not_ge
  intro large
  have gap : 2*m ≤ t-4*m := by omega
  have squares := Nat.mul_le_mul gap gap
  have scaled := Nat.mul_le_mul_left 9 squares
  have same : 9*((2*m)*(2*m))=36*(m*m) := by ring
  rw [same] at scaled
  have nonzero : 0 < m*m := Nat.mul_pos (by omega) (by omega)
  omega

private theorem second_phase_impossible (m t z e : Nat) (tail : 291 ≤ m)
    (total : t+z=8*m+1) (lower : 293*m < 50*t)
    (threshold : 9*((t-4*m)*(t-4*m)) ≤ 32*(m*m))
    (dense : 32*m*m+4*m ≤ 3*e)
    (budget : e ≤ t*t/4+z+Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2) : False := by
  have upper := second_band_below_six m t (by omega) threshold
  have zLower : 2*m ≤ z := by omega
  have tLower : 4*m ≤ t := by omega
  have floor : 4*(t*t/4) ≤ t*t := by omega
  have scaled : 4*e ≤ t*t+4*z+4*Nat.choose (2*m) 2+4*Nat.choose (z-2*m+1) 2 := by omega
  have bound := Int.ofNat_le.mpr scaled
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at bound
  have first := choose_twice (2*m)
  have second := choose_twice (z-2*m+1)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub zLower] at first second
  let M : Int := m
  let T : Int := t
  let E : Int := e
  have zEq : (z : Int)=8*M+1-T := by dsimp only [M];omega
  have capFormula : 4*(Nat.choose (2*m) 2 : Int)+4*(Nat.choose (z-2*m+1) 2 : Int)=
      8*M*M-4*M+2*(8*M+1-T-2*M+1)*(8*M+1-T-2*M) := by
    calc
      _ = 2*(2*(Nat.choose (2*m) 2 : Int))+2*(2*(Nat.choose (z-2*m+1) 2 : Int)) := by ring
      _ = _ := by rw [first,second,zEq];dsimp only [M];ring
  let P := 3*T*T-(24*M+10)*T+80*M*M+64*M+8
  have normalize : P=T*T+4*(z : Int)+
      4*(Nat.choose (2*m) 2 : Int)+4*(Nat.choose (z-2*m+1) 2 : Int) := by
    calc
      _ = T*T+4*(z : Int)+
          (4*(Nat.choose (2*m) 2 : Int)+4*(Nat.choose (z-2*m+1) 2 : Int)) := by
        rw [capFormula,zEq];dsimp only [P];ring
      _ = _ := by ring
  have b : 4*E ≤ P := by dsimp only [E,T,M] at normalize ⊢;omega
  have d := Int.ofNat_le.mpr dense
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
  change 32*M*M+4*M ≤ 3*E at d
  have quad := Int.ofNat_le.mpr threshold
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub tLower] at quad
  change 9*((T-4*M)*(T-4*M)) ≤ 32*(M*M) at quad
  have positiveD : 0 < (32*(M*M)-9*((T-4*M)*(T-4*M)))+30*T-176*M-24 := by
    by_cases high : 147*M<25*T
    · have correction : 0<30*T-176*M-24 := by dsimp only [M] at *;omega
      omega
    · have below : 25*(T-4*M)≤47*M := by omega
      have nonnegative : 0≤25*(T-4*M) := by dsimp only [M,T] at *;omega
      have squares := mul_le_mul below below nonnegative (by dsimp only [M];omega : 0≤47*M)
      have scaled := mul_le_mul_of_nonneg_left squares (by decide : (0 : Int)≤9)
      have gap : 119*(M*M)≤625*(32*(M*M)-9*((T-4*M)*(T-4*M))) := by
        ring_nf at scaled ⊢
        omega
      have correction : -M-120≤5*(30*T-176*M-24) := by dsimp only [M,T] at *;omega
      have correctionScale := mul_le_mul_of_nonneg_left correction (by decide : (0 : Int)≤125)
      have base : 0≤(119*M-177)*M := mul_nonneg (by dsimp only [M];omega) (by dsimp only [M];omega)
      have linear : 15000<52*M := by dsimp only [M];omega
      have positive : 0<119*(M*M)-125*M-15000 := by ring_nf at base ⊢;omega
      apply lt_of_not_ge
      intro nonpositive
      have cap := mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int)≤625) nonpositive
      ring_nf at gap correctionScale cap positive
      omega
  have difference : 128*(M*M)+16*M-3*P=
      (32*(M*M)-9*((T-4*M)*(T-4*M)))+30*T-176*M-24 := by dsimp only [P];ring
  have lowerBound : 128*(M*M)+16*M ≤ 12*E := by
    calc
      _ = 4*(32*M*M+4*M) := by ring
      _ ≤ 4*(3*E) := mul_le_mul_of_nonneg_left d (by decide)
      _ = _ := by ring
  have upperBound : 12*E ≤ 3*P := by
    calc
      _ = 3*(4*E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by decide)
  omega

theorem actual_second_phase_adds_one {m j : Nat} (tail : 291 ≤ m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (stepBudget : j ≤ CoupledLayerLengths291.sourceSteps m)
    (sideSizes : ∀ i,(stage initial colour blue j i).length ≤ 4*m-4)
    (dominant : (32*m*m+4*m+2)/3 ≤ (colourGraph colour symmetric blue).edgeCount)
    (lower : 293*m < 50*(pool (stage initial colour blue j)).length)
    (threshold : 9*(((pool (stage initial colour blue j)).length-4*m)*
      ((pool (stage initial colour blue j)).length-4*m)) ≤ 32*(m*m)) :
    (pool (stage initial colour blue j)).length+1 ≤ (pool (stage initial colour blue (j+1))).length := by
  let sides := stage initial colour blue j
  let t := (pool sides).length
  let z := (exterior sides).length
  let q := (pool (stage initial colour blue (j+1))).length-t
  change 293*m < 50*t at lower
  change 9*((t-4*m)*(t-4*m)) ≤ 32*(m*m) at threshold
  have upper := second_band_below_six m t (by omega) threshold
  have room := (CoupledLayerLengths291.retained_J_paths_after_tail_steps tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree stepBudget).1
  obtain ⟨distinct,apart,_,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  have cutDistinct : (pool sides).Nodup := List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have total : t+z=8*m+1 := by
    have h := (exterior_partition sides cutDistinct).length_eq
    simpa only [List.length_append,List.length_finRange] using h
  have exteriorBound := ExteriorStrictQuarter.source_exterior_bound (by omega : 2 ≤ m) (exterior sides)
    ((List.nodup_finRange _).filter _) (by change 2*m ≤ z;omega) (by change z ≤ 4*m;omega)
    colour symmetric blue cycleFree
  change (colourGraph colour symmetric blue).edgeCountIn (exterior sides) ≤
    Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2 at exteriorBound
  have actualBudget := ActualLayerBudget.actual_stage_budget (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree
    (4*m-4) (by omega) sideSizes
  have cutProduct := BalancedCutProduct.product_cap (sides false).length (sides true).length
  have sidesTotal : (sides false).length+(sides true).length=t := by simp only [t,pool,List.length_append]
  rw [sidesTotal] at cutProduct
  have growth := exact_growth initial colour blue j
  by_cases zero : q=0
  · have count : (colourGraph colour symmetric blue).edgeCount ≤
        t*t/4+z+Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2 := by
      change (colourGraph colour symmetric blue).edgeCount ≤
        (sides false).length*(sides true).length+z+(4*m-4-1)*q+
        (colourGraph colour symmetric blue).edgeCountIn (exterior sides) at actualBudget
      simp only [zero,Nat.mul_zero,Nat.add_zero] at actualBudget
      omega
    exact False.elim (second_phase_impossible m t z _ tail total lower threshold (by omega) count)
  · change t+1 ≤ _
    dsimp only [q,t,sides] at zero ⊢
    omega

#check actual_second_phase_adds_one
#print axioms actual_second_phase_adds_one

#check actual_first_threshold_crossing
#print axioms actual_first_threshold_crossing

#check actual_first_phase_adds_five
#print axioms actual_first_phase_adds_five
end Erdos556External.CoupledLayerGrowth291

