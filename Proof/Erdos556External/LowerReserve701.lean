module
import all Erdos556External.LowerCoupledProfiles701

/-! Private necessary R66 common-reserve construction, Christian Hissibini.
The new176-index strict count is consumed by the existing faithful
binomial-growth and physical reserve constructors. Actual cut degrees
supply the marks; all replacement pairs are covered by the proved three
pivot catalogue. The reserve precedes every later internal path.
Generic effective pools, quotas, replacement-contract type and fresh
anchor allocator are reused without copies. No graph restriction assumed.
-/
namespace Erdos556External.LowerReserve701
open Erdos556 CommonNeighbourPools ReserveWindow798
open BinomialCertificates ReserveMonotonicity SevenPivotOrder TransitionCatalogue
open CoupledReserve798 (effectivePool common_pool_subset quota_from_effective)
open RealReserveContext798 (ReplacementContract available_length_exact)
open OddWindows ReservedReplacementAnchors
set_option autoImplicit false
set_option maxRecDepth 16384
universe u

theorem reserve_on_actual_side {V : Type u} [DecidableEq V] (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices : List V) (distinct : vertices.Nodup) (sideBound : LowerCoupledProfiles701.baseline m ≤ vertices.length)
    (ordinary : Fin (ordinaryEvents m) → List V) (pivot : Fin 3 → List V)
    (ordinaryDistinct : ∀ i, (ordinary i).Nodup) (pivotDistinct : ∀ i, (pivot i).Nodup)
    (ordinarySubset : ∀ i, ordinary i ⊆ vertices) (pivotSubset : ∀ i, pivot i ⊆ vertices)
    (ordinaryEnough : ∀ i, LowerCoupledProfiles701.ordinaryMarked m ≤ (ordinary i).length)
    (pivotEnough : ∀ i, LowerCoupledProfiles701.pivotMarked m ≤ (pivot i).length) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=vertices.length-freeOrder m ∧
      (∀ i, 2 ≤ (reserve.filter (fun x => decide (x ∈ ordinary i))).length) ∧
      (∀ i, 3 ≤ (reserve.filter (fun x => decide (x ∈ pivot i))).length) := by
  obtain ⟨_,_,_,room,marks,pivotMarks,guard,drift,pivotDrift,mean,pivotMean,freeEq,strict⟩ :=
    (LowerCoupledProfiles701.valid_profile lower upper).1
  let extra := vertices.length-LowerCoupledProfiles701.baseline m
  have actualN : LowerCoupledProfiles701.baseline m+extra=vertices.length := by dsimp [extra]; omega
  have actualR : LowerCoupledProfiles701.reserveSize m+extra=vertices.length-freeOrder m := by dsimp [extra]; omega
  have grown := two_family_fast_growth (LowerCoupledProfiles701.baseline m) (LowerCoupledProfiles701.reserveSize m) (LowerCoupledProfiles701.ordinaryMarked m)
    (LowerCoupledProfiles701.pivotMarked m) (ordinaryEvents m) 3 extra room marks pivotMarks guard drift pivotDrift
    mean pivotMean strict
  apply ReservePools.reserve_two_pool_families vertices distinct (vertices.length-freeOrder m)
    (LowerCoupledProfiles701.ordinaryMarked m) (LowerCoupledProfiles701.pivotMarked m) ordinary pivot ordinaryDistinct pivotDistinct ordinarySubset
    pivotSubset ordinaryEnough pivotEnough
  simpa [actualN, actualR] using grown


theorem reserve_from_real_degrees {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ 98)
    (sideBound : LowerCoupledProfiles701.baseline m ≤ (freePool vertices banned left).length)
    (ordinaryU ordinaryV : Fin (ReserveWindow798.ordinaryEvents m) → Fin N)
    (pivotU pivotV : Fin 3 → Fin N)
    (ordinaryPivot : ∀ i, 2000*(neighbours vertices colour c (ordinaryU i)).length >
      1000*vertices.length+780*m)
    (ordinaryMajority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (ordinaryV i)).length)
    (pivotHighU : ∀ i, 2000*(neighbours vertices colour c (pivotU i)).length >
      1000*vertices.length+780*m)
    (pivotHighV : ∀ i, 2000*(neighbours vertices colour c (pivotV i)).length >
      1000*vertices.length+780*m) :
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
  obtain ⟨_,_,_,_,ordinaryMax,pivotMax,_⟩ := (LowerCoupledProfiles701.valid_profile lower upper).1
  have ordinaryEnough : ∀ i, LowerCoupledProfiles701.ordinaryMarked m ≤ (ordinary i).length := by
    intro i
    dsimp [ordinary, effectivePool]
    split
    · rename_i few
      have bound := one_pivot_marks vertices banned colour c (ordinaryU i) (ordinaryV i)
        390 m 98 left right distinct cover (by have h := ordinaryPivot i; omega)
        (ordinaryMajority i) removed few
      unfold LowerCoupledProfiles701.ordinaryMarked
      have identity : 390*m/1000=39*m/100 := by omega
      simpa [identity] using bound
    · exact Nat.le_trans ordinaryMax sideBound
  have pivotEnough : ∀ i, LowerCoupledProfiles701.pivotMarked m ≤ (pivot i).length := by
    intro i
    dsimp [pivot, effectivePool]
    split
    · rename_i few
      have bound := two_pivot_marks vertices banned colour c (pivotU i) (pivotV i)
        390 m 98 left right distinct cover (by have h := pivotHighU i; omega)
        (by have h := pivotHighV i; omega) removed few
      unfold LowerCoupledProfiles701.pivotMarked
      have identity : 2*(390*m)/1000=78*m/100 := by omega
      simpa [identity] using bound
    · exact Nat.le_trans pivotMax sideBound
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, ordinaryMet, pivotMet⟩ :=
    reserve_on_actual_side m lower upper sideVertices sideVerticesDistinct sideBound ordinary pivot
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


theorem reserve_for_all_three_pivots {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ 98)
    (sideBound : LowerCoupledProfiles701.baseline m ≤ (freePool vertices banned left).length)
    (W : Fin (ReserveWindow798.witnessOrder m) → Fin N)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7 ≤ ReserveWindow798.witnessOrder m)
    (blockHigh : ∀ j : Fin (ReserveWindow798.witnessOrder m), k ≤ j.val → j.val < k+7 →
      2000*(neighbours vertices colour c (W j)).length > 1000*vertices.length+780*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      reserve.length=(freePool vertices banned left).length-ReserveWindow798.freeOrder m ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (∀ (i : Fin 3) (j : Fin (ReserveWindow798.witnessOrder m)), pivotIndex k room i ≠ j →
        2 ≤ (common (reserve++freePool vertices banned right) colour c (W (pivotIndex k room i)) (W j)).length) ∧
      (∀ i : Fin 3, 3 ≤ (common (reserve++freePool vertices banned right) colour c
        (W (beforeIndex k room i)) (W (afterIndex k room i))).length) := by
  let ordinaryU : Fin (ReserveWindow798.ordinaryEvents m) → Fin N :=
    fun p => W (ordinaryFirst k room p)
  let ordinaryV : Fin (ReserveWindow798.ordinaryEvents m) → Fin N :=
    fun p => W (ordinarySecond k room p)
  let bypassU := fun i : Fin 3 => W (beforeIndex k room i)
  let bypassV := fun i : Fin 3 => W (afterIndex k room i)
  have ordinaryHigh : ∀ i, 2000*(neighbours vertices colour c (ordinaryU i)).length >
      1000*vertices.length+780*m := by
    intro i
    have member := ordinaryFirst_in_block k room i
    exact blockHigh _ member.1 member.2
  have ordinaryMajority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (ordinaryV i)).length :=
    fun i => majority (ordinarySecond k room i)
  have bypassHighU : ∀ i, 2000*(neighbours vertices colour c (bypassU i)).length >
      1000*vertices.length+780*m := by
    intro i
    have member := before_in_block k room i
    exact blockHigh _ member.1 member.2
  have bypassHighV : ∀ i, 2000*(neighbours vertices colour c (bypassV i)).length >
      1000*vertices.length+780*m := by
    intro i
    have member := after_in_block k room i
    exact blockHigh _ member.1 member.2
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ordinaryMet, bypassMet⟩ :=
    reserve_from_real_degrees m lower upper vertices banned colour c left right
      distinct cover separate removed sideBound ordinaryU ordinaryV bypassU bypassV ordinaryHigh
      ordinaryMajority bypassHighU bypassHighV
  refine ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ?_, ?_⟩
  · intro i j different
    obtain ⟨p, first, second⟩ := ordinary_covers k room i j different
    have bound := ordinaryMet p
    simpa [ordinaryU, ordinaryV, first, second] using bound
  · exact bypassMet


theorem reserve_context {N : Nat} (m : Nat) (lower : 701 ≤ m) (upper : m ≤ 797)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ 98)
    (sideBound : LowerCoupledProfiles701.baseline m ≤ (freePool vertices banned left).length)
    (W : Fin (ReserveWindow798.witnessOrder m) → Fin N)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7 ≤ ReserveWindow798.witnessOrder m)
    (blockHigh : ∀ j : Fin (ReserveWindow798.witnessOrder m), k ≤ j.val → j.val < k+7 →
      2000*(neighbours vertices colour c (W j)).length > 1000*vertices.length+780*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=
        ReserveWindow798.freeOrder m ∧
      ReplacementContract colour c banned reserve (freePool vertices banned left) W k room := by
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, availableDistinct, ordinaryQuota, bypassQuota⟩ :=
    reserve_for_all_three_pivots m lower upper vertices banned colour c left right
      distinct cover separate removed sideBound W majority k room blockHigh
  have freeSize := available_length_exact (freePool vertices banned left) reserve
    (freePool_distinct _ _ _ distinct) reserveDistinct reserveSubset
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sourceSize,_⟩ := (LowerCoupledProfiles701.valid_profile lower upper).1
  have enoughFree : ReserveWindow798.freeOrder m ≤ (freePool vertices banned left).length := by omega
  have exactFree : (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=
      ReserveWindow798.freeOrder m := by omega
  refine ⟨reserve, reserveDistinct, reserveSubset, availableDistinct, exactFree, ?_⟩
  intro q inside pathFree i a b differentA differentB
  have freePath : ∀ j, inside.vertex j ∈ freePool vertices banned left :=
    fun j => ((DistinctRepresentatives.mem_available _ _ _).mp (pathFree j)).1
  have outsideReserve : ∀ j, inside.vertex j ∉ reserve :=
    fun j => ((DistinctRepresentatives.mem_available _ _ _).mp (pathFree j)).2
  exact replacement_anchors vertices banned reserve colour c symmetric left right W inside
    reserveSubset availableDistinct separate outsideW freePath outsideReserve k room ordinaryQuota
    bypassQuota i a b differentA differentB


#check reserve_context
#print axioms reserve_context
end Erdos556External.LowerReserve701
