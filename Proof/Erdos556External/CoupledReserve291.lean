module
import all Erdos556External.LowerReserve701

/-! Private R70 necessary actual common-reserve constructor, Christian Hissibini.
Source r85 coupled reserves, original ordinary/pivot mark formulas.
Parameterize g,R0,one-side baseline and free order. The faithful finite
binomial counts, monotone growth, full transition catalogue and physical
replacement constructor are reused. Both real sides use the SAMEg and
witness order. A reserve precedes ALL future paths. Numeric Valid is not
assumed by the final colouring-only root: its coverage remains OPEN.
Consumer CoupledReturnFactory291 -> CoupledOddBand291; no helper admission.
-/
namespace Erdos556External.CoupledReserve291
open Erdos556 CommonNeighbourPools ReserveWindow798
open BinomialCertificates ReserveMonotonicity SevenPivotOrder TransitionCatalogue
open CoupledReserve798 (effectivePool common_pool_subset quota_from_effective)
open RealReserveContext798 (ReplacementContract available_length_exact)
open OddWindows ReservedReplacementAnchors
set_option autoImplicit false
set_option maxRecDepth 16384
universe u

def ordinaryMarked (m rho R0 : Nat) := rho*m/1000-R0
def pivotMarked (m rho R0 : Nat) := 2*(rho*m)/1000-(R0+1)
def Valid (g n0 free ordinary pivot : Nat) : Prop :=
  n0-free≤n0 ∧ ordinary≤n0 ∧ pivot≤n0 ∧ 3≤n0-free+1 ∧ 1≤ordinary ∧ 2≤pivot ∧
  n0+1≤ordinary*(n0-free+1) ∧ 2*(n0+1)≤pivot*(n0-free+1) ∧ n0-free+free=n0 ∧
  3*(g-1)*badFast n0 (n0-free) ordinary 2+3*badFast n0 (n0-free) pivot 3<chooseFast n0 (n0-free)
instance (g n0 free ordinary pivot : Nat) : Decidable (Valid g n0 free ordinary pivot) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem reserve_on_actual_side {V : Type u} [DecidableEq V] (m rho g R0 n0 free : Nat)
    (profile : Valid g n0 free (ordinaryMarked m rho R0) (pivotMarked m rho R0))
    (vertices : List V) (distinct : vertices.Nodup) (sideBound : n0 ≤ vertices.length)
    (ordinary : Fin ((3*(g-1))) → List V) (pivot : Fin 3 → List V)
    (ordinaryDistinct : ∀ i, (ordinary i).Nodup) (pivotDistinct : ∀ i, (pivot i).Nodup)
    (ordinarySubset : ∀ i, ordinary i ⊆ vertices) (pivotSubset : ∀ i, pivot i ⊆ vertices)
    (ordinaryEnough : ∀ i, ordinaryMarked m rho R0 ≤ (ordinary i).length)
    (pivotEnough : ∀ i, pivotMarked m rho R0 ≤ (pivot i).length) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=vertices.length-free ∧
      (∀ i, 2 ≤ (reserve.filter (fun x => decide (x ∈ ordinary i))).length) ∧
      (∀ i, 3 ≤ (reserve.filter (fun x => decide (x ∈ pivot i))).length) := by
  obtain ⟨room,marks,pivotMarks,guard,drift,pivotDrift,mean,pivotMean,freeEq,strict⟩ :=
    profile
  let extra := vertices.length-n0
  have actualN : n0+extra=vertices.length := by dsimp [extra]; omega
  have actualR : (n0-free)+extra=vertices.length-free := by dsimp [extra]; omega
  have grown := two_family_fast_growth (n0) ((n0-free)) (ordinaryMarked m rho R0)
    (pivotMarked m rho R0) ((3*(g-1))) 3 extra room marks pivotMarks guard drift pivotDrift
    mean pivotMean strict
  apply ReservePools.reserve_two_pool_families vertices distinct (vertices.length-free)
    (ordinaryMarked m rho R0) (pivotMarked m rho R0) ordinary pivot ordinaryDistinct pivotDistinct ordinarySubset
    pivotSubset ordinaryEnough pivotEnough
  simpa [actualN, actualR] using grown


theorem reserve_from_real_degrees {N : Nat} (m rho g R0 n0 free : Nat)
    (profile : Valid g n0 free (ordinaryMarked m rho R0) (pivotMarked m rho R0))
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ R0)
    (sideBound : n0 ≤ (freePool vertices banned left).length)
    (ordinaryU ordinaryV : Fin ((3*(g-1))) → Fin N)
    (pivotU pivotV : Fin 3 → Fin N)
    (ordinaryPivot : ∀ i, 2000*(neighbours vertices colour c (ordinaryU i)).length >
      1000*vertices.length+2*rho*m)
    (ordinaryMajority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (ordinaryV i)).length)
    (pivotHighU : ∀ i, 2000*(neighbours vertices colour c (pivotU i)).length >
      1000*vertices.length+2*rho*m)
    (pivotHighV : ∀ i, 2000*(neighbours vertices colour c (pivotV i)).length >
      1000*vertices.length+2*rho*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      reserve.length=(freePool vertices banned left).length-free ∧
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
  have ordinaryMax := profile.2.1
  have pivotMax := profile.2.2.1
  have ordinaryEnough : ∀ i, ordinaryMarked m rho R0 ≤ (ordinary i).length := by
    intro i
    dsimp [ordinary, effectivePool]
    split
    · rename_i few
      have bound := one_pivot_marks vertices banned colour c (ordinaryU i) (ordinaryV i)
        rho m R0 left right distinct cover (by have h := ordinaryPivot i; simpa only [Nat.mul_assoc] using h)
        (ordinaryMajority i) removed few
      simpa only [ordinaryMarked] using bound
    · exact Nat.le_trans ordinaryMax sideBound
  have pivotEnough : ∀ i, pivotMarked m rho R0 ≤ (pivot i).length := by
    intro i
    dsimp [pivot, effectivePool]
    split
    · rename_i few
      have bound := two_pivot_marks vertices banned colour c (pivotU i) (pivotV i)
        rho m R0 left right distinct cover (by have h := pivotHighU i; simpa only [Nat.mul_assoc] using h)
        (by have h := pivotHighV i; simpa only [Nat.mul_assoc] using h) removed few
      simpa only [pivotMarked] using bound
    · exact Nat.le_trans pivotMax sideBound
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, ordinaryMet, pivotMet⟩ :=
    reserve_on_actual_side m rho g R0 n0 free profile sideVertices sideVerticesDistinct sideBound ordinary pivot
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


theorem reserve_for_all_three_pivots {N : Nat} (m rho g R0 n0 free : Nat)
    (profile : Valid g n0 free (ordinaryMarked m rho R0) (pivotMarked m rho R0))
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ R0)
    (sideBound : n0 ≤ (freePool vertices banned left).length)
    (W : Fin (g) → Fin N)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7 ≤ g)
    (blockHigh : ∀ j : Fin (g), k ≤ j.val → j.val < k+7 →
      2000*(neighbours vertices colour c (W j)).length > 1000*vertices.length+2*rho*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      reserve.length=(freePool vertices banned left).length-free ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (∀ (i : Fin 3) (j : Fin (g)), pivotIndex k room i ≠ j →
        2 ≤ (common (reserve++freePool vertices banned right) colour c (W (pivotIndex k room i)) (W j)).length) ∧
      (∀ i : Fin 3, 3 ≤ (common (reserve++freePool vertices banned right) colour c
        (W (beforeIndex k room i)) (W (afterIndex k room i))).length) := by
  let ordinaryU : Fin ((3*(g-1))) → Fin N :=
    fun p => W (ordinaryFirst k room p)
  let ordinaryV : Fin ((3*(g-1))) → Fin N :=
    fun p => W (ordinarySecond k room p)
  let bypassU := fun i : Fin 3 => W (beforeIndex k room i)
  let bypassV := fun i : Fin 3 => W (afterIndex k room i)
  have ordinaryHigh : ∀ i, 2000*(neighbours vertices colour c (ordinaryU i)).length >
      1000*vertices.length+2*rho*m := by
    intro i
    have member := ordinaryFirst_in_block k room i
    exact blockHigh _ member.1 member.2
  have ordinaryMajority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (ordinaryV i)).length :=
    fun i => majority (ordinarySecond k room i)
  have bypassHighU : ∀ i, 2000*(neighbours vertices colour c (bypassU i)).length >
      1000*vertices.length+2*rho*m := by
    intro i
    have member := before_in_block k room i
    exact blockHigh _ member.1 member.2
  have bypassHighV : ∀ i, 2000*(neighbours vertices colour c (bypassV i)).length >
      1000*vertices.length+2*rho*m := by
    intro i
    have member := after_in_block k room i
    exact blockHigh _ member.1 member.2
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ordinaryMet, bypassMet⟩ :=
    reserve_from_real_degrees m rho g R0 n0 free profile vertices banned colour c left right
      distinct cover separate removed sideBound ordinaryU ordinaryV bypassU bypassV ordinaryHigh
      ordinaryMajority bypassHighU bypassHighV
  refine ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ?_, ?_⟩
  · intro i j different
    obtain ⟨p, first, second⟩ := ordinary_covers k room i j different
    have bound := ordinaryMet p
    simpa [ordinaryU, ordinaryV, first, second] using bound
  · exact bypassMet


theorem reserve_context {N : Nat} (m rho g R0 n0 free : Nat)
    (profile : Valid g n0 free (ordinaryMarked m rho R0) (pivotMarked m rho R0))
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ R0)
    (sideBound : n0 ≤ (freePool vertices banned left).length)
    (W : Fin (g) → Fin N)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7 ≤ g)
    (blockHigh : ∀ j : Fin (g), k ≤ j.val → j.val < k+7 →
      2000*(neighbours vertices colour c (W j)).length > 1000*vertices.length+2*rho*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=
        free ∧
      ReplacementContract colour c banned reserve (freePool vertices banned left) W k room := by
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, availableDistinct, ordinaryQuota, bypassQuota⟩ :=
    reserve_for_all_three_pivots m rho g R0 n0 free profile vertices banned colour c left right
      distinct cover separate removed sideBound W majority k room blockHigh
  have freeSize := available_length_exact (freePool vertices banned left) reserve
    (freePool_distinct _ _ _ distinct) reserveDistinct reserveSubset
  obtain ⟨_,_,_,_,_,_,_,_,sourceSize,_⟩ := profile
  have enoughFree : free ≤ (freePool vertices banned left).length := by omega
  have exactFree : (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=
      free := by omega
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
end Erdos556External.CoupledReserve291
