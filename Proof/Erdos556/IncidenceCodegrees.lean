module
import all Erdos556.BinomialCertificates
import all Erdos556.MinimalPathCover

/-! Private #556, Christian Hissibini.
Source r85, uniform J return: double-count common neighbours of65 witnesses.
The integer inequality C(j,2)>=32j-528 implies at least512N common-neighbour
incidences when all65 degrees reach N/2. This is a proof on arbitrary finite
incidence relations; the only finite reflection is a local66-value inequality.
-/
namespace Erdos556.IncidenceCodegrees

open FiniteReserves BinomialCertificates

def degree (anchors : List A) (adj : V → A → Bool) (u : V) : Nat :=
  (anchors.filter (adj u)).length

def codegree (anchors : List A) (adj : V → A → Bool) (u v : V) : Nat :=
  (anchors.filter (fun x => adj u x && adj v x)).length

def cross (anchors : List A) (adj : V → A → Bool) (u : V) (others : List V) : Nat :=
  (others.map (codegree anchors adj u)).sum

def pairs (anchors : List A) (adj : V → A → Bool) : List V → Nat
  | [] => 0
  | u::us => cross anchors adj u us + pairs anchors adj us

theorem cross_cons (a : A) (anchors : List A) (adj : V → A → Bool)
    (u : V) (others : List V) :
    cross (a::anchors) adj u others=
      (if adj u a then (others.filter (fun v => adj v a)).length else 0)+cross anchors adj u others := by
  induction others with
  | nil => simp [cross]
  | cons v vs ih =>
    cases hu : adj u a <;> cases hv : adj v a <;>
      simp [cross, codegree, hu, hv] at * <;> omega

theorem pairs_cons_anchor (a : A) (anchors : List A) (adj : V → A → Bool) (ws : List V) :
    pairs (a::anchors) adj ws=
      chooseCount ((ws.filter (fun v => adj v a)).length) 2+pairs anchors adj ws := by
  induction ws with
  | nil => simp [pairs, chooseCount]
  | cons u us ih =>
    rw [pairs, cross_cons, ih, pairs]
    cases hu : adj u a <;>
      simp [hu, chooseCount, chooseCount_one] <;> omega

theorem row_sum_cons (a : A) (anchors : List A) (adj : V → A → Bool) (ws : List V) :
    (ws.map (degree (a::anchors) adj)).sum=
      (ws.filter (fun v => adj v a)).length+(ws.map (degree anchors adj)).sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    cases hu : adj u a <;> simp [degree, hu] at * <;> omega

theorem row_sum_swap (anchors : List A) (adj : V → A → Bool) (ws : List V) :
    (ws.map (degree anchors adj)).sum=
      (anchors.map (fun a => (ws.filter (fun v => adj v a)).length)).sum := by
  induction anchors with
  | nil =>
    induction ws with
    | nil => rfl
    | cons u us ih => simpa [degree] using ih
  | cons a as ih =>
    rw [row_sum_cons, ih]
    simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem linear_binomial_65 (j : Nat) (bound : j ≤ 65) :
    32*j ≤ chooseCount j 2+528 := by
  have checked : ∀ i : Fin 66, 32*i.val ≤ chooseCount i.val 2+528 := by decide
  exact checked ⟨j, by omega⟩

theorem aggregate_linear (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (small : ws.length ≤ 65) :
    32*(anchors.map (fun a => (ws.filter (fun v => adj v a)).length)).sum ≤
      pairs anchors adj ws+528*anchors.length := by
  induction anchors with
  | nil => simp
  | cons a as ih =>
    have localBound := linear_binomial_65 ((ws.filter (fun v => adj v a)).length)
      (Nat.le_trans (List.length_filter_le _ _) small)
    rw [pairs_cons_anchor]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

theorem majority_sum (anchors : List A) (adj : V → A → Bool) (ws : List V)
    (majority : ∀ u ∈ ws, anchors.length ≤ 2*degree anchors adj u) :
    ws.length*anchors.length ≤ 2*(ws.map (degree anchors adj)).sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have head := majority u (by simp)
    have tail := ih (fun v hv => majority v (List.mem_cons_of_mem u hv))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.mul_add]
    omega

theorem common_sum_lower_65 (anchors : List A) (adj : V → A → Bool) (ws : List V)
    (size : ws.length=65)
    (majority : ∀ u ∈ ws, anchors.length ≤ 2*degree anchors adj u) :
    512*anchors.length ≤ pairs anchors adj ws := by
  have first := majority_sum anchors adj ws majority
  have second := aggregate_linear anchors adj ws (by omega)
  rw [← row_sum_swap] at second
  rw [size] at first
  omega

theorem cross_upper (anchors : List A) (adj : V → A → Bool) (u : V) (others : List V)
    (bound : Nat) (small : ∀ v ∈ others, codegree anchors adj u v ≤ bound) :
    cross anchors adj u others ≤ others.length*bound := by
  induction others with
  | nil => simp [cross]
  | cons v vs ih =>
    have head := small v (by simp)
    have tail := ih (fun w hw => small w (List.mem_cons_of_mem v hw))
    simp only [cross, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem common_sum_upper (anchors : List A) (adj : V → A → Bool) (ws : List V)
    (distinct : ws.Nodup) (bound : Nat)
    (small : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → codegree anchors adj u v ≤ bound) :
    pairs anchors adj ws ≤ chooseCount ws.length 2*bound := by
  induction ws with
  | nil => simp [pairs, chooseCount]
  | cons u us ih =>
    have nd := List.nodup_cons.mp distinct
    have tail := ih nd.2 (fun v hv w hw different =>
      small v (List.mem_cons_of_mem u hv) w (List.mem_cons_of_mem u hw) different)
    have head := cross_upper anchors adj u us bound (fun v hv =>
      small u (by simp) v (List.mem_cons_of_mem u hv) (fun equal => nd.1 (by simpa [equal] using hv)))
    simp only [pairs, List.length_cons, chooseCount, chooseCount_one]
    change cross anchors adj u us+pairs anchors adj us ≤
      (chooseCount us.length 2+us.length)*bound
    rw [Nat.add_mul]
    omega

theorem strong_pair_65 (anchors : List A) (adj : V → A → Bool) (ws : List V)
    (distinct : ws.Nodup) (size : ws.length=65) (bound : Nat)
    (majority : ∀ u ∈ ws, anchors.length ≤ 2*degree anchors adj u)
    (margin : 2080*bound < 512*anchors.length) :
    ∃ u ∈ ws, ∃ v ∈ ws, u ≠ v ∧ bound+1 ≤ codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → codegree anchors adj u v ≤ bound := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro bigger
    exact absent ⟨u, hu, v, hv, different, by omega⟩
  have lower := common_sum_lower_65 anchors adj ws size majority
  have upper := common_sum_upper anchors adj ws distinct bound small
  rw [size] at upper
  have count : chooseCount 65 2=2080 := by decide
  rw [count] at upper
  omega

end Erdos556.IncidenceCodegrees
