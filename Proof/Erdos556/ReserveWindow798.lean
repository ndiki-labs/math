module
import all Erdos556.ReservePools
import all Erdos556.ReserveMonotonicity
import all Erdos556.ReserveRoots798
import Init.Data.Nat.Sqrt

/-! Private #556, Christian Hissibini.
Exact source formulas from verifier-bloc2-798.py, m=798..1322.
The strict finite count is reflected through the proved fast binomial code;
normalized monotonicity keeps the actual universe, without restricting its
common-neighbour pools. Recruitment and the layer lower bound stay explicit.
-/
namespace Erdos556.ReserveWindow798

open BinomialCertificates ReserveMonotonicity

def witnessOrder (m : Nat) : Nat := (7*m+11)/12
def gap (m : Nat) : Nat := 2*m+1-2*witnessOrder m
def freeOrder (m : Nat) : Nat := 2*m+(gap m+(witnessOrder m-2)/2)/2
def rootCandidate (m : Nat) : Nat := ReserveRoots798.roots.getD (m-798) 0
def minimumOrder (m : Nat) : Nat := m+rootCandidate m-135
def reserveOrder (m : Nat) : Nat := minimumOrder m-freeOrder m
def ordinaryMarked (m : Nat) : Nat := 37*m/100-134
def pivotMarked (m : Nat) : Nat := 74*m/100-135
def ordinaryEvents (m : Nat) : Nat := 3*(witnessOrder m-1)

def Valid (m : Nat) : Prop :=
  rootCandidate m*rootCandidate m ≤ 32*m*m/9 ∧
  32*m*m/9 < (rootCandidate m+1)*(rootCandidate m+1) ∧
  reserveOrder m ≤ minimumOrder m ∧
  ordinaryMarked m ≤ minimumOrder m ∧ pivotMarked m ≤ minimumOrder m ∧
  3 ≤ reserveOrder m+1 ∧ 1 ≤ ordinaryMarked m ∧ 2 ≤ pivotMarked m ∧
  minimumOrder m+1 ≤ ordinaryMarked m*(reserveOrder m+1) ∧
  2*(minimumOrder m+1) ≤ pivotMarked m*(reserveOrder m+1) ∧
  reserveOrder m+freeOrder m=minimumOrder m ∧
  ordinaryEvents m*badFast (minimumOrder m) (reserveOrder m) (ordinaryMarked m) 2 +
    3*badFast (minimumOrder m) (reserveOrder m) (pivotMarked m) 3 <
      chooseFast (minimumOrder m) (reserveOrder m)

instance decidableValid (m : Nat) : Decidable (Valid m) := by
  unfold Valid
  infer_instance

def validB (m : Nat) : Bool := decide (Valid m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem profiles_check : (List.range 525).all (fun i => validB (798+i)) = true := by
  decide

theorem all_525_profiles : ∀ i : Fin 525, Valid (798+i.val) := by
  intro i
  have member : i.val ∈ List.range 525 := List.mem_range.mpr i.isLt
  have truth := (List.all_eq_true.mp profiles_check) i.val member
  exact of_decide_eq_true truth

theorem profile_valid (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322) : Valid m := by
  let i : Fin 525 := ⟨m-798, by omega⟩
  have checked := all_525_profiles i
  simpa [i, show 798+(m-798)=m by omega] using checked

theorem rootCandidate_correct (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322) :
    rootCandidate m=Nat.sqrt (32*m*m/9) := by
  obtain ⟨below, above, _⟩ := profile_valid m lower upper
  have actualBelow := Nat.sqrt_le (32*m*m/9)
  have actualAbove : 32*m*m/9 <
      (Nat.sqrt (32*m*m/9)+1)*(Nat.sqrt (32*m*m/9)+1) := Nat.lt_succ_sqrt (32*m*m/9)
  by_cases small : rootCandidate m < Nat.sqrt (32*m*m/9)
  · have le : rootCandidate m+1 ≤ Nat.sqrt (32*m*m/9) := by omega
    have bound := Nat.le_trans (Nat.mul_le_mul le le) actualBelow
    omega
  · by_cases large : Nat.sqrt (32*m*m/9) < rootCandidate m
    · have le : Nat.sqrt (32*m*m/9)+1 ≤ rootCandidate m := by omega
      have bound := Nat.le_trans (Nat.mul_le_mul le le) below
      omega
    · omega

theorem minimumOrder_source (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322) :
    minimumOrder m=m+Nat.sqrt (32*m*m/9)-135 := by
  unfold minimumOrder
  rw [rootCandidate_correct m lower upper]

/-- All 525 source profiles produce reserves on every actual larger side.
The actual pools and their codegrees are never replaced by an arbitrary
restriction. Only their actual minimum mark bounds are premises.
-/
theorem reserve_on_actual_side [DecidableEq V] (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices : List V) (distinct : vertices.Nodup) (sideBound : minimumOrder m ≤ vertices.length)
    (ordinary : Fin (ordinaryEvents m) → List V) (pivot : Fin 3 → List V)
    (ordinaryDistinct : ∀ i, (ordinary i).Nodup) (pivotDistinct : ∀ i, (pivot i).Nodup)
    (ordinarySubset : ∀ i, ordinary i ⊆ vertices) (pivotSubset : ∀ i, pivot i ⊆ vertices)
    (ordinaryEnough : ∀ i, ordinaryMarked m ≤ (ordinary i).length)
    (pivotEnough : ∀ i, pivotMarked m ≤ (pivot i).length) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=vertices.length-freeOrder m ∧
      (∀ i, 2 ≤ (reserve.filter (fun x => decide (x ∈ ordinary i))).length) ∧
      (∀ i, 3 ≤ (reserve.filter (fun x => decide (x ∈ pivot i))).length) := by
  obtain ⟨_, _, room, marks, pivotMarks, guard, drift, pivotDrift, mean, pivotMean, freeEq, strict⟩ :=
    profile_valid m lower upper
  let extra := vertices.length-minimumOrder m
  have actualN : minimumOrder m+extra=vertices.length := by dsimp [extra]; omega
  have actualR : reserveOrder m+extra=vertices.length-freeOrder m := by dsimp [extra]; omega
  have grown := two_family_fast_growth (minimumOrder m) (reserveOrder m) (ordinaryMarked m)
    (pivotMarked m) (ordinaryEvents m) 3 extra room marks pivotMarks guard drift pivotDrift
    mean pivotMean strict
  apply ReservePools.reserve_two_pool_families vertices distinct (vertices.length-freeOrder m)
    (ordinaryMarked m) (pivotMarked m) ordinary pivot ordinaryDistinct pivotDistinct ordinarySubset
    pivotSubset ordinaryEnough pivotEnough
  simpa [actualN, actualR] using grown

end Erdos556.ReserveWindow798
