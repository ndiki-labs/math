module
import all Erdos556.BinomialCertificates

/-! Christian Hissibini, private #556.
Turn actual common-neighbour pools with lower bounds into exact marked
subsets, then apply the faithful finite reserve count. This is the bridge
from a numeric bad-reserve certificate to one reserve in the real graph.
-/
namespace Erdos556.ReservePools

open FiniteReserves BinomialCertificates

theorem mark_subset_exact (vertices pool : List V) (c : Nat)
    (distinct : vertices.Nodup) (poolDistinct : pool.Nodup)
    (subset : pool ⊆ vertices) (enough : c ≤ pool.length) :
    ∃ marked : V → Bool, (vertices.filter marked).length=c ∧
      ∀ x, marked x=true → x ∈ pool := by
  classical
  let chosen := pool.take c
  have chosenDistinct : chosen.Nodup := (List.take_sublist c pool).nodup poolDistinct
  have chosenSize : chosen.length=c := by simp [chosen, Nat.min_eq_left enough]
  have chosenSubset : chosen ⊆ vertices := fun _ hx => subset (List.mem_of_mem_take hx)
  let marked := fun x => decide (x ∈ chosen)
  have perm : (vertices.filter marked).Perm chosen := by
    apply (List.perm_ext_iff_of_nodup (distinct.filter _) chosenDistinct).mpr
    intro x
    simp only [marked, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨chosenSubset h, h⟩⟩
  refine ⟨marked, perm.length_eq.trans chosenSize, ?_⟩
  intro x hx
  have member : x ∈ chosen := by simpa [marked] using hx
  exact List.mem_of_mem_take member

theorem filter_length_mono (vertices : List V) (p q : V → Bool)
    (imp : ∀ x ∈ vertices, p x=true → q x=true) :
    (vertices.filter p).length ≤ (vertices.filter q).length := by
  induction vertices with
  | nil => simp
  | cons x xs ih =>
    have tailImp : ∀ y ∈ xs, p y=true → q y=true := fun y hy => imp y (by simp [hy])
    have bound := ih tailImp
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at * <;> try omega

/-- Same universe, actual pools and one common reserve for all events.
Only the lower mark bounds and the certified strict numerical sum are used;
exact-count mark sets are selected INSIDE each actual pool by the proof.
-/
theorem reserve_from_pools [DecidableEq V] {t : Nat}
    (vertices : List V) (distinct : vertices.Nodup) (r : Nat)
    (pools : Fin t → List V) (marks quotas : Fin t → Nat)
    (poolDistinct : ∀ i, (pools i).Nodup) (subset : ∀ i, pools i ⊆ vertices)
    (enough : ∀ i, marks i ≤ (pools i).length)
    (strict : (List.ofFn (fun i => badFast vertices.length r (marks i) (quotas i))).sum <
      chooseFast vertices.length r) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=r ∧
      ∀ i, quotas i ≤ (reserve.filter (fun x => decide (x ∈ pools i))).length := by
  classical
  have family : ∀ i, ∃ marked : V → Bool, (vertices.filter marked).length=marks i ∧
      ∀ x, marked x=true → x ∈ pools i := by
    intro i
    exact mark_subset_exact vertices (pools i) (marks i) distinct (poolDistinct i)
      (subset i) (enough i)
  let marked := fun i => Classical.choose (family i)
  have count : ∀ i, (vertices.filter (marked i)).length=marks i :=
    fun i => (Classical.choose_spec (family i)).1
  have contained : ∀ i x, marked i x=true → x ∈ pools i :=
    fun i => (Classical.choose_spec (family i)).2
  let events := List.ofFn (fun i => ReserveEvent.mk (marked i) (quotas i))
  have numerical : (events.map (fun event => badFast vertices.length r
      (vertices.filter event.marked).length event.cutoff)).sum < chooseFast vertices.length r := by
    simpa [events, List.map_ofFn, Function.comp_def, count] using strict
  obtain ⟨reserve, reserveDistinct, reserveSubset, reserveSize, good⟩ :=
    reserve_exists_of_fast vertices distinct r events numerical
  refine ⟨reserve, reserveDistinct, reserveSubset, reserveSize, ?_⟩
  intro i
  have quota := good (ReserveEvent.mk (marked i) (quotas i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  apply Nat.le_trans quota
  apply filter_length_mono
  intro x _ hx
  simpa using contained i x hx

theorem sum_ofFn_const (n a : Nat) : (List.ofFn (fun _ : Fin n => a)).sum=n*a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih, Nat.add_mul, Nat.add_comm]

/-- Exactly the two event families used by the coupled-order verifier:
ordinary pivot transitions need two choices, bypass pairs need three.
-/
theorem reserve_two_pool_families [DecidableEq V] {a b : Nat}
    (vertices : List V) (distinct : vertices.Nodup) (r c cp : Nat)
    (ordinary : Fin a → List V) (pivot : Fin b → List V)
    (ordinaryDistinct : ∀ i, (ordinary i).Nodup) (pivotDistinct : ∀ i, (pivot i).Nodup)
    (ordinarySubset : ∀ i, ordinary i ⊆ vertices) (pivotSubset : ∀ i, pivot i ⊆ vertices)
    (ordinaryEnough : ∀ i, c ≤ (ordinary i).length) (pivotEnough : ∀ i, cp ≤ (pivot i).length)
    (strict : a*badFast vertices.length r c 2 + b*badFast vertices.length r cp 3 <
      chooseFast vertices.length r) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=r ∧
      (∀ i, 2 ≤ (reserve.filter (fun x => decide (x ∈ ordinary i))).length) ∧
      (∀ i, 3 ≤ (reserve.filter (fun x => decide (x ∈ pivot i))).length) := by
  let pools : Fin (a+b) → List V := Fin.addCases ordinary pivot
  let marks : Fin (a+b) → Nat := Fin.addCases (fun _ => c) (fun _ => cp)
  let quotas : Fin (a+b) → Nat := Fin.addCases (fun _ => 2) (fun _ => 3)
  have poolDistinct : ∀ i, (pools i).Nodup := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [pools] using ordinaryDistinct j
    · intro j; simpa [pools] using pivotDistinct j
  have subset : ∀ i, pools i ⊆ vertices := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [pools] using ordinarySubset j
    · intro j; simpa [pools] using pivotSubset j
  have enough : ∀ i, marks i ≤ (pools i).length := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [pools, marks] using ordinaryEnough j
    · intro j; simpa [pools, marks] using pivotEnough j
  have numerical : (List.ofFn (fun i => badFast vertices.length r (marks i) (quotas i))).sum <
      chooseFast vertices.length r := by
    have castEq : ∀ j : Fin a, j.castLE (Nat.le_add_right a b)=Fin.castAdd b j := fun _ => rfl
    simpa [marks, quotas, List.ofFn_add, castEq, sum_ofFn_const] using strict
  obtain ⟨reserve, good, contained, size, quotasMet⟩ :=
    reserve_from_pools vertices distinct r pools marks quotas poolDistinct subset enough numerical
  refine ⟨reserve, good, contained, size, ?_, ?_⟩
  · intro i
    simpa [pools, quotas] using quotasMet (Fin.castAdd b i)
  · intro i
    simpa [pools, quotas] using quotasMet (Fin.natAdd a i)

end Erdos556.ReservePools
