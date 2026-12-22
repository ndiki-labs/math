module
import all Erdos556.ThreePivotTrace
import all Erdos556.CycleReservationPullback
import all Erdos556.TracedReturnAllocation
import all Erdos556.RealReserveContext798

/-! Private #556, Christian Hissibini.
Realise the return from an actual cyclic order with old weak anchors and the
certified replacement contract. Recruitment of the cycle, its seven high
pivots, the old weak-anchor budget and the internal path remains upstream.
The return itself no longer asks for a global pairwise injective catalogue.
-/
namespace Erdos556.ReservedCycleReturn

open OddWindows OddReturn SevenPivotOrder TracedOpening CommonNeighbourPools
open CycleReservationPullback ReservedReplacementAnchors RealReserveContext798

theorem common_reorient {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (p q u v x : Fin N) (pair : Pair p q u v)
    (member : x ∈ common vertices colour c p q) : x ∈ common vertices colour c u v := by
  rcases pair with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simpa [hu, hv] using member
  · have h := (mem_common vertices colour c p q x).mp member
    apply (mem_common vertices colour c u v x).mpr
    exact ⟨h.1, by simpa [hu] using h.2.2, by simpa [hv] using h.2.1⟩

theorem return_from_reserved_cycle {N q g : Nat}
    (colour : EdgeColouring N) (c : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (vertices banned reserve sideVertices : List (Fin N)) (distinct : vertices.Nodup)
    (sideSubset : sideVertices ⊆ vertices) (sideFresh : ∀ x ∈ sideVertices, x ∉ banned)
    (W : Fin g → Fin N) (injective : Function.Injective W)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (k : Nat) (room : k+7 ≤ g)
    (replacement : ReplacementContract colour c banned reserve sideVertices W k room)
    (inside : Path (fun x y => colour x y=c) q) (positiveQ : 0 < q)
    (pathFree : ∀ j, inside.vertex j ∈ DistinctRepresentatives.available sideVertices reserve)
    (base : Fin g → Option (Fin N))
    (baseDistinct : ∀ i j x, base i=some x → base j=some x → i=j)
    (baseBanned : ∀ i x, base i=some x → x ∈ banned)
    (baseMember : ∀ i x, base i=some x → x ∈ common vertices colour c (W i) (W (next i)))
    (strong : ∀ i, base i=none → q+(g-1) ≤ (common vertices colour c (W i) (W (next i))).length)
    (u v : Fin g) (different : u ≠ v)
    (exit : colour (inside.vertex ⟨q-1, by omega⟩) (W u)=c)
    (enter : colour (W v) (inside.vertex ⟨0, positiveQ⟩)=c) :
    Nonempty (ReturnFor colour c inside W) := by
  classical
  have positiveG : 0 < g := by omega
  obtain ⟨i, a, b, order, notA, notB, _, _, _, firstEnd, lastEnd, family⟩ :=
    ThreePivotTrace.open_three_traced W injective k room u v different
  obtain ⟨first, second, bypass, differentFS, differentFB, differentSB,
    firstEdges, secondEdges, bypassEdges, firstFresh, secondFresh, bypassFresh⟩ :=
    replacement q inside pathFree i a b notA notB
  let pool := (List.ofFn (fun x : Fin N => x)).filter (fun x => decide (∀ j, x ≠ W j))
  have poolDistinct : pool.Nodup := (cycleList_simple (fun x : Fin N => x)
    (fun _ _ equal => equal)).1.filter _
  have poolMember (x : Fin N) : x ∈ pool ↔ ∀ j, x ≠ W j := by
    simp [pool]
  have wholeInPool : vertices ⊆ pool := by
    intro x hx
    exact (poolMember x).mpr (outsideW x hx)
  have poolOutside : ∀ x ∈ pool, ∀ j, x ≠ W j := by
    intro x hx
    exact (poolMember x).mp hx
  let choices := fun j : Fin (g-1) => common pool colour c
    (order.vertex ⟨j.val, by omega⟩) (order.vertex ⟨j.val+1, by omega⟩)
  let oldFixed := fun j : Fin (g-1) => pull W base
    (order.vertex ⟨j.val, by omega⟩) (order.vertex ⟨j.val+1, by omega⟩)
  have transfer (p r x : Fin N) (j : Fin (g-1))
      (pair : Pair p r (order.vertex ⟨j.val, by omega⟩) (order.vertex ⟨j.val+1, by omega⟩))
      (member : x ∈ common vertices colour c p r) : x ∈ choices j := by
    have h := (mem_common vertices colour c p r x).mp member
    apply common_reorient pool colour c p r _ _ x pair
    exact (mem_common pool colour c p r x).mpr ⟨wholeInPool h.1, h.2⟩
  have oldMember : ∀ j x, oldFixed j=some x → x ∈ choices j := by
    intro j x h
    obtain ⟨r, pair, chosen⟩ := pull_some W base _ _ x h
    exact transfer _ _ x j pair (baseMember r x chosen)
  have oldFresh : ∀ j x, oldFixed j=some x → ∀ l, inside.vertex l ≠ x := by
    intro j x h l equal
    obtain ⟨r, _, chosen⟩ := pull_some W base _ _ x h
    have inSide := ((DistinctRepresentatives.mem_available _ _ _).mp (pathFree l)).1
    exact sideFresh _ inSide (by simpa [equal] using baseBanned r x chosen)
  have newNotOld : ∀ j, oldFixed j ≠ some first ∧ oldFixed j ≠ some second ∧ oldFixed j ≠ some bypass := by
    intro j
    have bannedOf (x : Fin N) (h : oldFixed j=some x) : x ∈ banned := by
      obtain ⟨r, _, chosen⟩ := pull_some W base _ _ x h
      exact baseBanned r x chosen
    exact ⟨fun h => firstFresh.1 (bannedOf _ h),
      fun h => secondFresh.1 (bannedOf _ h), fun h => bypassFresh.1 (bannedOf _ h)⟩
  have newMember (p r x : Fin N) (edges : colour p x=c ∧ colour x r=c)
      (inPool : x ∈ pool) (j : Fin (g-1))
      (pair : Pair p r (order.vertex ⟨j.val, by omega⟩) (order.vertex ⟨j.val+1, by omega⟩)) :
      x ∈ choices j := by
    apply common_reorient pool colour c p r _ _ x pair
    exact (mem_common pool colour c p r x).mpr ⟨inPool, edges.1,
      (symmetric r x).trans edges.2⟩
  refine TracedReturnAllocation.return_from_traced_order colour c inside W (cycleRelation W)
    (W a) (W b) (W (pivotIndex k room i)) (W (beforeIndex k room i))
    (W (afterIndex k room i)) order positiveG positiveQ family ?_ choices ?_ ?_ ?_
    oldFixed (pulled_distinct W base order baseDistinct) oldMember oldFresh ?_
    first second bypass differentFS differentFB differentSB newNotOld
    (newMember _ _ first firstEdges ((poolMember first).mpr firstFresh.2.1))
    (newMember _ _ second secondEdges ((poolMember second).mpr secondFresh.2.1))
    (newMember _ _ bypass bypassEdges ((poolMember bypass).mpr bypassFresh.2.1))
    (fun j equal => firstFresh.2.2 j equal.symm)
    (fun j equal => secondFresh.2.2 j equal.symm)
    (fun j equal => bypassFresh.2.2 j equal.symm) ?_ ?_
  · intro l j equal
    obtain ⟨r, eq⟩ := family j
    have inSide := ((DistinctRepresentatives.mem_available _ _ _).mp (pathFree l)).1
    exact outsideW _ (sideSubset inSide) r (equal.trans eq)
  · intro j
    exact common_distinct pool colour c _ _ poolDistinct
  · intro j x hx
    exact common_transition pool colour symmetric c _ _ x hx
  · intro j x hx l equal
    have inPool := ((mem_common pool colour c _ _ x).mp hx).1
    obtain ⟨r, eq⟩ := family l
    exact poolOutside x inPool r (equal.symm.trans eq)
  · intro j retained none
    obtain ⟨r, pair, absent⟩ := pull_none W base _ _ retained none
    have count := (common_distinct vertices colour c (W r) (W (next r)) distinct).length_le_of_subset
      (fun x hx => transfer _ _ x j pair hx)
    exact Nat.le_trans (strong r absent) count
  · simpa [firstEnd] using exit
  · simpa [lastEnd] using enter

end Erdos556.ReservedCycleReturn
