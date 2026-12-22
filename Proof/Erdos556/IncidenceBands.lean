module
import all Erdos556.IncidenceCodegrees
import all Erdos556.StrongPathCover

/-! Private #556, Christian Hissibini.
Source r85, threshold798: in the low-degree band N/2-(37/100)m,
17 witnesses force codegree>=m+1 and3 force codegree>=306. These are actual
double-counting lemmas on the full cut, upstream of the still-open low-family
cap. They do not assert that cap or close a Ramsey window.
-/
namespace Erdos556.IncidenceBands

open IncidenceCodegrees FiniteReserves BinomialCertificates ReserveWindow798

theorem aggregate_from_linear (anchors : List A) (adj : V → A → Bool) (ws : List V)
    (a b : Nat) (linear : ∀ j, j ≤ ws.length → a*j ≤ chooseCount j 2+b) :
    a*(anchors.map (fun x => (ws.filter (fun v => adj v x)).length)).sum ≤
      pairs anchors adj ws+b*anchors.length := by
  induction anchors with
  | nil => simp
  | cons x xs ih =>
    have localBound := linear ((ws.filter (fun v => adj v x)).length) (List.length_filter_le _ _)
    rw [pairs_cons_anchor]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_succ]
    omega

theorem band_sum (anchors : List A) (adj : V → A → Bool) (ws : List V) (m : Nat)
    (band : ∀ u ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj u+740*m) :
    1000*ws.length*anchors.length ≤ 2000*(ws.map (degree anchors adj)).sum+740*ws.length*m := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have head := band u (by simp)
    have tail := ih (fun v hv => band v (List.mem_cons_of_mem u hv))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, Nat.add_mul, Nat.mul_add]
    omega

set_option maxRecDepth 4096 in
theorem linear_17 (j : Nat) (bound : j ≤ 17) : 7*j ≤ chooseCount j 2+28 := by
  have checked : ∀ i : Fin 18, 7*i.val ≤ chooseCount i.val 2+28 := by decide
  exact checked ⟨j, by omega⟩

theorem linear_3 (j : Nat) (bound : j ≤ 3) : j ≤ chooseCount j 2+1 := by
  have checked : ∀ i : Fin 4, i.val ≤ chooseCount i.val 2+1 := by decide
  exact checked ⟨j, by omega⟩

theorem strong_pair_17 (anchors : List A) (adj : V → A → Bool) (ws : List V) (m : Nat)
    (distinct : ws.Nodup) (size : ws.length=17)
    (band : ∀ u ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj u+740*m)
    (margin : 360060*m < 63000*anchors.length) :
    ∃ u ∈ ws, ∃ v ∈ ws, u ≠ v ∧ m+1 ≤ codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → codegree anchors adj u v ≤ m := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u, hu, v, hv, different, by omega⟩
  have upper := common_sum_upper anchors adj ws distinct m small
  have count : chooseCount 17 2=136 := by decide
  rw [size, count] at upper
  have total := band_sum anchors adj ws m band
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 7 28 (fun j hj => linear_17 j (by omega))
  rw [← row_sum_swap] at lower
  omega

theorem pair_306_in_three (anchors : List A) (adj : V → A → Bool) (ws : List V) (m : Nat)
    (distinct : ws.Nodup) (size : ws.length=3)
    (band : ∀ u ∈ ws, 1000*anchors.length ≤ 2000*degree anchors adj u+740*m)
    (margin : 2220*m+1830000 < 1000*anchors.length) :
    ∃ u ∈ ws, ∃ v ∈ ws, u ≠ v ∧ 306 ≤ codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u ∈ ws, ∀ v ∈ ws, u ≠ v → codegree anchors adj u v ≤ 305 := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u, hu, v, hv, different, by omega⟩
  have upper := common_sum_upper anchors adj ws distinct 305 small
  have count : chooseCount 3 2=3 := by decide
  rw [size, count] at upper
  have total := band_sum anchors adj ws m band
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 1 1 (fun j hj => by
    have h := linear_3 j (by omega)
    simpa using h)
  rw [← row_sum_swap] at lower
  omega

theorem independence_of_local_pairs {V : Type u} (edge : V → V → Prop)
    (vertices : List V) (bound : Nat)
    (localPairs : ∀ ys : List V, ys ⊆ vertices → ys.Nodup → ys.length=bound+1 →
      ∃ u ∈ ys, ∃ v ∈ ys, u ≠ v ∧ edge u v)
    (xs : List V) (subset : xs ⊆ vertices) (distinct : xs.Nodup)
    (independent : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → ¬ edge u v) : xs.length ≤ bound := by
  apply Nat.le_of_not_lt
  intro many
  let ys := xs.take (bound+1)
  have ysSubset : ys ⊆ vertices := fun _ hx => subset (List.mem_of_mem_take hx)
  have ysDistinct : ys.Nodup := (List.take_sublist _ xs).nodup distinct
  have ysSize : ys.length=bound+1 := by simp [ys]; omega
  obtain ⟨u, hu, v, hv, different, adjacent⟩ := localPairs ys ysSubset ysDistinct ysSize
  exact independent u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) different adjacent

def marginsB (m : Nat) : Bool := decide
  (360060*m < 63000*(2*(minimumOrder m+134)) ∧
   2220*m+1830000 < 1000*(2*(minimumOrder m+134)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem margins_check : (List.range 525).all (fun i => marginsB (798+i))=true := by decide

theorem margins_798 (m N : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (cutOrder : 2*(minimumOrder m+134) ≤ N) :
    360060*m < 63000*N ∧ 2220*m+1830000 < 1000*N := by
  have member : m-798 ∈ List.range 525 := List.mem_range.mpr (by omega)
  have checked := (List.all_eq_true.mp margins_check) (m-798) member
  have valid : 360060*m < 63000*(2*(minimumOrder m+134)) ∧
      2220*m+1830000 < 1000*(2*(minimumOrder m+134)) := by
    have h := of_decide_eq_true checked
    simpa [marginsB, show 798+(m-798)=m by omega] using h
  omega

theorem band_independence_798 {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ witnesses, 1000*vertices.length ≤
      2000*(CommonNeighbourPools.neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    (∀ xs : List (Fin N), xs ⊆ witnesses → xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
        ¬ (m+1 ≤ (CommonNeighbourPools.common vertices colour c u v).length)) → xs.length ≤ 16) ∧
    (∀ xs : List (Fin N), xs ⊆ witnesses → xs.Nodup →
      (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
        ¬ (306 ≤ (CommonNeighbourPools.common vertices colour c u v).length)) → xs.length ≤ 2) := by
  have margins := margins_798 m vertices.length lower upper cutOrder
  let adj := fun u x => decide (colour u x=c)
  constructor
  · apply independence_of_local_pairs (fun u v => m+1 ≤ codegree vertices adj u v) witnesses 16
    intro ys subset distinct size
    exact strong_pair_17 vertices adj ys m distinct size (fun u hu => band u (subset hu)) margins.1
  · apply independence_of_local_pairs (fun u v => 306 ≤ codegree vertices adj u v) witnesses 2
    intro ys subset distinct size
    exact pair_306_in_three vertices adj ys m distinct size (fun u hu => band u (subset hu)) margins.2

end Erdos556.IncidenceBands
