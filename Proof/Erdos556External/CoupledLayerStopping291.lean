module
import all Erdos556External.CoupledLayerGrowth291

/-! R67 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower291 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualSaturatedStage291.recruit. -/

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-REDUCTION-COUCHES, actual three-phase tail budget.
The algebraic second threshold is9(t-4m)^2>32m², equivalent to the
source alpha threshold for t>=4m. No rounded substitute is used.
The final alternative retains the real large-order branch explicitly.
-/
namespace Erdos556External.CoupledLayerStopping291
open RamseyC9 Erdos556 BipartiteLayerTransport ActualBipartiteLayers CoupledLayerGrowth291
set_option autoImplicit false

private theorem stage_size_mono {N : Nat} (initial : Bool → List (Fin N))
    (colour : Erdos556.EdgeColouring N) (blue : Fin 3) (a b : Nat) (below : a ≤ b) :
    (pool (stage initial colour blue a)).length ≤ (pool (stage initial colour blue b)).length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le below
  induction d with
  | zero => simp
  | succ d ih =>
    have next := exact_growth initial colour blue (a+d)
    have same : a+(d+1)=a+d+1 := by omega
    rw [same]
    omega

private theorem quadratic_threshold_mono (m a b : Nat) (below : a ≤ b) :
    9*((a-4*m)*(a-4*m)) ≤ 9*((b-4*m)*(b-4*m)) :=
  Nat.mul_le_mul_left 9 (Nat.mul_le_mul (Nat.sub_le_sub_right below _) (Nat.sub_le_sub_right below _))

private theorem quadratic_above_589 (m t : Nat) (positive : 1 ≤ m) (high : 589*m < 100*t) :
    32*(m*m) < 9*((t-4*m)*(t-4*m)) := by
  let x := t-4*m
  have lower : 4*m ≤ t := by omega
  have gap : 189*m < 100*x := by dsimp only [x];omega
  have first := Nat.mul_lt_mul_of_pos_right gap (by omega : 0 < 189*m)
  have second := Nat.mul_le_mul_left (100*x) (Nat.le_of_lt gap)
  have squares := Nat.lt_of_lt_of_le first second
  have left : (189*m)*(189*m)=35721*(m*m) := by ring
  have right : (100*x)*(100*x)=10000*(x*x) := by ring
  rw [left,right] at squares
  change 32*(m*m) < 9*(x*x)
  have nonzero : 0 < m*m := Nat.mul_pos (by omega) (by omega)
  omega

private theorem quadratic_above_147 (m t : Nat) (positive : 1 ≤ m)
    (lower : 293*m < 50*t) (threshold : 32*(m*m) < 9*((t-4*m)*(t-4*m))) :
    147*m < 25*t := by
  apply lt_of_not_ge
  intro upper
  have floor : 4*m ≤ t := by omega
  have gap : 25*(t-4*m) ≤ 47*m := by omega
  have square := Nat.mul_le_mul gap gap
  have scaled := Nat.mul_le_mul_left 9 square
  have lhs : 9*((25*(t-4*m))*(25*(t-4*m)))=625*(9*((t-4*m)*(t-4*m))) := by ring
  have rhs : 9*((47*m)*(47*m))=19881*(m*m) := by ring
  rw [lhs,rhs] at scaled
  have strict := Nat.mul_lt_mul_of_pos_left threshold (by decide : 0 < 625)
  have target : 625*(32*(m*m))=20000*(m*m) := by ring
  rw [target] at strict
  omega

theorem actual_second_threshold_crossing {m : Nat} (tail : 291 ≤ m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1 ≤ (pool initial).length)
    (sideSizes : ∀ j,j ≤ (93*m+249)/250+(3*m+99)/100 → ∀ i,(stage initial colour blue j i).length ≤ 4*m-4)
    (dominant : (32*m*m+4*m+2)/3 ≤ (colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j ≤ (93*m+249)/250+(3*m+99)/100 ∧ 147*m < 25*(pool (stage initial colour blue j)).length ∧
      32*(m*m) < 9*(((pool (stage initial colour blue j)).length-4*m)*
        ((pool (stage initial colour blue j)).length-4*m)) := by
  classical
  apply Classical.byContradiction
  intro none
  let b1 := (93*m+249)/250
  let b2 := (3*m+99)/100
  let order (j : Nat) := (pool (stage initial colour blue j)).length
  obtain ⟨j0,within,first⟩ := actual_first_threshold_crossing tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower
    (fun j bound => sideSizes j (by omega)) dominant
  change j0 ≤ b1 at within
  change 293*m < 50*order j0 at first
  have noCrossing (j : Nat) (bound : j ≤ b1+b2) (lower : 293*m < 50*order j) :
      9*((order j-4*m)*(order j-4*m)) ≤ 32*(m*m) :=
    Nat.le_of_not_gt (fun high => none ⟨j,bound,quadratic_above_147 m (order j) (by omega) lower high,high⟩)
  have iterated : ∀ k,k ≤ b2 → order j0+k ≤ order (j0+k) := by
    intro k
    induction k with
    | zero => intro _;simp
    | succ k ih =>
      intro bound
      have previous := ih (by omega)
      have low : 293*m < 50*order (j0+k) := by omega
      have growth := actual_second_phase_adds_one tail initial colour symmetric blue initialPaths
        initialDistinct initialApart initialIndependent cycleFree
        (by dsimp only [b1,b2,CoupledLayerLengths291.sourceSteps] at *;omega)
        (sideSizes (j0+k) (by omega)) dominant low (noCrossing (j0+k) (by omega) low)
      change order (j0+k)+1 ≤ order (j0+k+1) at growth
      have same : j0+(k+1)=j0+k+1 := by omega
      rw [same]
      omega
  have last := iterated b2 (Nat.le_refl _)
  have ceiling : 3*m ≤ 100*b2 := by dsimp only [b2];omega
  have high : 589*m < 100*order (j0+b2) := by omega
  have crossed := quadratic_above_589 m (order (j0+b2)) (by omega) high
  have cap := noCrossing (j0+b2) (by omega) (by omega)
  omega

theorem actual_sparse_or_large_within_budget {m : Nat} (tail : 291 ≤ m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1 ≤ (pool initial).length)
    (sideSizes : ∀ j,j ≤ CoupledLayerLengths291.sourceSteps m → ∀ i,(stage initial colour blue j i).length ≤ 4*m-4)
    (dominant : (32*m*m+4*m+2)/3 ≤ (colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j ≤ CoupledLayerLengths291.sourceSteps m ∧ 147*m < 25*(pool (stage initial colour blue j)).length ∧
      32*(m*m) < 9*(((pool (stage initial colour blue j)).length-4*m)*
        ((pool (stage initial colour blue j)).length-4*m)) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length ≤ 1 ∨
        7*m-4 ≤ (pool (stage initial colour blue j)).length) := by
  classical
  apply Classical.byContradiction
  intro none
  let b1 := (93*m+249)/250
  let b2 := (3*m+99)/100
  let b3 := (14*m+24)/25
  let order (j : Nat) := (pool (stage initial colour blue j)).length
  obtain ⟨j0,within,first,threshold⟩ := actual_second_threshold_crossing tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower
    (fun j bound => sideSizes j (by unfold CoupledLayerLengths291.sourceSteps;omega)) dominant
  change j0 ≤ b1+b2 at within
  change 147*m < 25*order j0 at first
  change 32*(m*m) < 9*((order j0-4*m)*(order j0-4*m)) at threshold
  have requirements (k : Nat) (bound : k ≤ b3) :
      j0+k ≤ CoupledLayerLengths291.sourceSteps m ∧ 147*m < 25*order (j0+k) ∧
        32*(m*m) < 9*((order (j0+k)-4*m)*(order (j0+k)-4*m)) := by
    have mono := stage_size_mono initial colour blue j0 (j0+k) (by omega)
    change order j0 ≤ order (j0+k) at mono
    have quad := quadratic_threshold_mono m (order j0) (order (j0+k)) mono
    refine ⟨?_,by omega,by omega⟩
    dsimp only [b1,b2,b3,CoupledLayerLengths291.sourceSteps] at *;omega
  have forbidden (k : Nat) (bound : k ≤ b3) :
      ¬ (order (j0+k+1)-order (j0+k) ≤ 1 ∨ 7*m-4 ≤ order (j0+k)) := by
    intro branch
    obtain ⟨budget,low,high⟩ := requirements k bound
    exact none ⟨j0+k,budget,low,high,branch⟩
  have iterated : ∀ k,k ≤ b3 → order j0+2*k ≤ order (j0+k) := by
    intro k
    induction k with
    | zero => intro _;simp
    | succ k ih =>
      intro bound
      have previous := ih (by omega)
      have growing : 2 ≤ order (j0+k+1)-order (j0+k) := by
        have notSmall : ¬ order (j0+k+1)-order (j0+k) ≤ 1 :=
          fun small => forbidden k (by omega) (Or.inl small)
        omega
      have same : j0+(k+1)=j0+k+1 := by omega
      rw [same]
      omega
  have last := iterated b3 (Nat.le_refl _)
  have ceiling : 14*m ≤ 25*b3 := by dsimp only [b3];omega
  have big : 7*m-4 ≤ order (j0+b3) := by omega
  exact forbidden b3 (Nat.le_refl _) (Or.inr big)


/-- A genuinely recruited stage within the three phase budgets, with
the two actual J-cleaning path lengths. The large-order alternative is
kept in the conclusion; its Ramsey exclusion is not assumed proved. -/
theorem actual_stop_or_large_with_J_paths {m : Nat} (tail : 291 ≤ m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x ∈ initial i,∀ y ∈ initial (!i),x ≠ y)
    (initialIndependent : ∀ i,∀ x ∈ initial i,∀ y ∈ initial i,x ≠ y → colour x y ≠ blue)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1 ≤ (pool initial).length)
    (sideSizes : ∀ j,j ≤ CoupledLayerLengths291.sourceSteps m → ∀ i,(stage initial colour blue j i).length ≤ 4*m-4)
    (dominant : (32*m*m+4*m+2)/3 ≤ (colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j ≤ CoupledLayerLengths291.sourceSteps m ∧
      147*m < 25*(pool (stage initial colour blue j)).length ∧
      32*(m*m) < 9*(((pool (stage initial colour blue j)).length-4*m)*
        ((pool (stage initial colour blue j)).length-4*m)) ∧
      6+2*j ≤ 2*m-4 ∧
      (∀ i,(stage initial colour blue j i).Nodup) ∧
      (∀ i,∀ x ∈ stage initial colour blue j i,∀ y ∈ stage initial colour blue j (!i),x ≠ y) ∧
      (∀ i,∀ x ∈ stage initial colour blue j i,∀ y ∈ stage initial colour blue j i,
        x ≠ y → colour x y ≠ blue) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length ≤ 1 ∨
        7*m-4 ≤ (pool (stage initial colour blue j)).length) := by
  obtain ⟨j,budget,low,high,branch⟩ := actual_sparse_or_large_within_budget tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower sideSizes dominant
  obtain ⟨room,paths⟩ := CoupledLayerLengths291.retained_J_paths_after_tail_steps tail initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent cycleFree budget
  obtain ⟨distinct,apart,independent,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  exact ⟨j,budget,low,high,room,distinct,apart,independent,paths,branch⟩

#check actual_stop_or_large_with_J_paths
#print axioms actual_stop_or_large_with_J_paths

#check actual_second_threshold_crossing
#print axioms actual_second_threshold_crossing
#check actual_sparse_or_large_within_budget
#print axioms actual_sparse_or_large_within_budget
end Erdos556External.CoupledLayerStopping291

