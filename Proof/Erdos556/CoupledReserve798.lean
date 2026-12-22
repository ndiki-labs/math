module
import all Erdos556.ReserveWindow798
import all Erdos556.CommonNeighbourPools

/-! Private #556, Christian Hissibini.
The reserve is recruited from actual degree bounds on the real cut, not from
assumed common-pool cardinalities. Source: r85 threshold 798, R0≤134, rho=370.
The full other side outside R0 remains available for every replacement.
-/
namespace Erdos556.CoupledReserve798

open CommonNeighbourPools

theorem common_pool_subset {N : Nat} (vertices banned : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (u v : Fin N) (side : Fin N → Bool) :
    freePool (common vertices colour c u v) banned side ⊆ freePool vertices banned side := by
  intro x hx
  have h := (mem_freePool _ _ _ x).mp hx
  exact (mem_freePool _ _ _ x).mpr
    ⟨((mem_common vertices colour c u v x).mp h.1).1, h.2⟩

def effectivePool (sideVertices actual other : List V) (quota : Nat) : List V :=
  if other.length < quota then actual else sideVertices

theorem quota_from_effective {N : Nat} (vertices banned reserve : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (u v : Fin N) (left right : Fin N → Bool)
    (distinct : vertices.Nodup) (reserveDistinct : reserve.Nodup) (quota : Nat)
    (met : quota ≤ (reserve.filter (fun x => decide (x ∈ effectivePool
      (freePool vertices banned left) (freePool (common vertices colour c u v) banned left)
      (freePool (common vertices colour c u v) banned right) quota))).length) :
    quota ≤ (common (reserve++freePool vertices banned right) colour c u v).length := by
  let inside := freePool (common vertices colour c u v) banned left
  let other := freePool (common vertices colour c u v) banned right
  by_cases few : other.length < quota
  · have good : quota ≤ (reserve.filter (fun x => decide (x ∈ inside))).length := by
      simpa [inside, other, effectivePool, few] using met
    have subset : reserve.filter (fun x => decide (x ∈ inside)) ⊆
        common (reserve++freePool vertices banned right) colour c u v := by
      intro x hx
      have selected := List.mem_filter.mp hx
      have inPool : x ∈ inside := by simpa using selected.2
      have raw := (mem_freePool _ _ _ x).mp inPool
      have edges := (mem_common vertices colour c u v x).mp raw.1
      exact (mem_common _ colour c u v x).mpr
        ⟨List.mem_append_left _ selected.1, edges.2⟩
    have selectedDistinct : (reserve.filter (fun x => decide (x ∈ inside))).Nodup := reserveDistinct.filter _
    exact Nat.le_trans good (selectedDistinct.length_le_of_subset subset)
  · have otherDistinct : other.Nodup := freePool_distinct _ _ _
      (common_distinct vertices colour c u v distinct)
    have subset : other ⊆ common (reserve++freePool vertices banned right) colour c u v := by
      intro x hx
      have raw := (mem_freePool _ _ _ x).mp hx
      have edges := (mem_common vertices colour c u v x).mp raw.1
      have inSide := common_pool_subset vertices banned colour c u v right hx
      exact (mem_common _ colour c u v x).mpr ⟨List.mem_append_right _ inSide, edges.2⟩
    exact Nat.le_trans (Nat.le_of_not_lt few) (otherDistinct.length_le_of_subset subset)

/-- Real common reserves for m=798..1322 from the actual cut degrees.
Only recruitment of the witnesses, their stated degrees, R0 and the side
lower bound remains upstream. No common-neighbour size is an extra premise.
-/
theorem reserve_from_real_degrees {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ 134)
    (sideBound : ReserveWindow798.minimumOrder m ≤ (freePool vertices banned left).length)
    (ordinaryU ordinaryV : Fin (ReserveWindow798.ordinaryEvents m) → Fin N)
    (pivotU pivotV : Fin 3 → Fin N)
    (ordinaryPivot : ∀ i, 2000*(neighbours vertices colour c (ordinaryU i)).length >
      1000*vertices.length+740*m)
    (ordinaryMajority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (ordinaryV i)).length)
    (pivotHighU : ∀ i, 2000*(neighbours vertices colour c (pivotU i)).length >
      1000*vertices.length+740*m)
    (pivotHighV : ∀ i, 2000*(neighbours vertices colour c (pivotV i)).length >
      1000*vertices.length+740*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      reserve.length=(freePool vertices banned left).length-ReserveWindow798.freeOrder m ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (∀ i, 2 ≤ (common (reserve++freePool vertices banned right) colour c (ordinaryU i) (ordinaryV i)).length) ∧
      (∀ i, 3 ≤ (common (reserve++freePool vertices banned right) colour c (pivotU i) (pivotV i)).length) := by
  let sideVertices := freePool vertices banned left
  let ordinary := fun i => effectivePool sideVertices
    (freePool (common vertices colour c (ordinaryU i) (ordinaryV i)) banned left)
    (freePool (common vertices colour c (ordinaryU i) (ordinaryV i)) banned right) 2
  let pivot := fun i => effectivePool sideVertices
    (freePool (common vertices colour c (pivotU i) (pivotV i)) banned left)
    (freePool (common vertices colour c (pivotU i) (pivotV i)) banned right) 3
  have sideVerticesDistinct : sideVertices.Nodup := freePool_distinct _ _ _ distinct
  have ordinaryDistinct : ∀ i, (ordinary i).Nodup := by
    intro i
    dsimp [ordinary, effectivePool]
    split
    · exact freePool_distinct _ _ _ (common_distinct vertices colour c _ _ distinct)
    · exact sideVerticesDistinct
  have pivotDistinct : ∀ i, (pivot i).Nodup := by
    intro i
    dsimp [pivot, effectivePool]
    split
    · exact freePool_distinct _ _ _ (common_distinct vertices colour c _ _ distinct)
    · exact sideVerticesDistinct
  have ordinarySubset : ∀ i, ordinary i ⊆ sideVertices := by
    intro i
    dsimp [ordinary, effectivePool]
    split
    · exact common_pool_subset vertices banned colour c _ _ left
    · exact fun _ hx => hx
  have pivotSubset : ∀ i, pivot i ⊆ sideVertices := by
    intro i
    dsimp [pivot, effectivePool]
    split
    · exact common_pool_subset vertices banned colour c _ _ left
    · exact fun _ hx => hx
  obtain ⟨_, _, _, ordinaryMax, pivotMax, _⟩ := ReserveWindow798.profile_valid m lower upper
  have ordinaryEnough : ∀ i, ReserveWindow798.ordinaryMarked m ≤ (ordinary i).length := by
    intro i
    dsimp [ordinary, effectivePool]
    split
    · rename_i few
      have bound := one_pivot_marks vertices banned colour c (ordinaryU i) (ordinaryV i)
        370 m 134 left right distinct cover (by have h := ordinaryPivot i; omega)
        (ordinaryMajority i) removed few
      unfold ReserveWindow798.ordinaryMarked
      have identity : 370*m/1000=37*m/100 := by omega
      simpa [identity] using bound
    · exact Nat.le_trans ordinaryMax sideBound
  have pivotEnough : ∀ i, ReserveWindow798.pivotMarked m ≤ (pivot i).length := by
    intro i
    dsimp [pivot, effectivePool]
    split
    · rename_i few
      have bound := two_pivot_marks vertices banned colour c (pivotU i) (pivotV i)
        370 m 134 left right distinct cover (by have h := pivotHighU i; omega)
        (by have h := pivotHighV i; omega) removed few
      unfold ReserveWindow798.pivotMarked
      have identity : 2*(370*m)/1000=74*m/100 := by omega
      simpa [identity] using bound
    · exact Nat.le_trans pivotMax sideBound
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, ordinaryMet, pivotMet⟩ :=
    ReserveWindow798.reserve_on_actual_side m lower upper sideVertices sideVerticesDistinct sideBound ordinary pivot
      ordinaryDistinct pivotDistinct ordinarySubset pivotSubset ordinaryEnough pivotEnough
  have unionDistinct : (reserve++freePool vertices banned right).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨reserveDistinct, freePool_distinct _ _ _ distinct, ?_⟩
    intro x hx y hy eq
    have inLeft := (mem_freePool vertices banned left x).mp (reserveSubset hx)
    have inRight := (mem_freePool vertices banned right y).mp hy
    have falseRight := separate x inLeft.1 inLeft.2.2
    rw [← eq] at inRight
    simp [falseRight] at inRight
  refine ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ?_, ?_⟩
  · intro i
    exact quota_from_effective vertices banned reserve colour c (ordinaryU i) (ordinaryV i)
      left right distinct reserveDistinct 2 (ordinaryMet i)
  · intro i
    exact quota_from_effective vertices banned reserve colour c (pivotU i) (pivotV i)
      left right distinct reserveDistinct 3 (pivotMet i)

end Erdos556.CoupledReserve798
