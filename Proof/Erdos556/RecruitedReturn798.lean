module
import all Erdos556.OldAnchorRecruitment
import all Erdos556.ReservedCycleReturn

/-! Private #556, Christian Hissibini.
Source r85, IMPAIRS-BLOC2-SEUIL-798 / verifier-bloc2-798, rho=370, budget134.
Recruit R0 and the common reserve BEFORE any internal path, then construct
the actual return at arbitrary distinct prescribed witnesses. This closes
the allocation/opening consumer, not the witness-order/weak-family or FLPS
recruitment and not the whole 291..1498 coupled window.
-/
namespace Erdos556.RecruitedReturn798

open CommonNeighbourPools SevenPivotOrder OddWindows OddReturn ReserveWindow798

theorem freePool_loss (vertices banned : List V) (left : V → Bool)
    (distinct : vertices.Nodup) :
    (vertices.filter left).length ≤ (freePool vertices banned left).length+banned.length := by
  classical
  have equal : DistinctRepresentatives.available (vertices.filter left) banned=
      freePool vertices banned left := by
    simp only [freePool, DistinctRepresentatives.available, List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  have count := DistinctRepresentatives.available_budget (vertices.filter left) banned (distinct.filter _)
  rwa [equal] at count

theorem prepare_all_returns {N t : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (sideOrder : minimumOrder m+134 ≤ (vertices.filter left).length)
    (W : Fin (witnessOrder m) → Fin N) (injective : Function.Injective W)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (high : Fin (witnessOrder m) → Prop)
    (highDegree : ∀ j, high j → 2000*(neighbours vertices colour c (W j)).length >
      1000*vertices.length+740*m)
    (weak : Fin t → Fin (witnessOrder m)) (weakDistinct : Function.Injective weak)
    (budget : t ≤ 134) (incident : ∀ j, high (weak j) ∨ high (next (weak j)))
    (weakCoverage : ∀ j,
      (common vertices colour c (W j) (W (next j))).length < gap m+1+(witnessOrder m-1) →
      ∃ i, weak i=j)
    (k : Nat) (room : k+7 ≤ witnessOrder m)
    (blockHigh : ∀ j : Fin (witnessOrder m), k ≤ j.val → j.val < k+7 → high j) :
    ∃ banned reserve : List (Fin N), banned.Nodup ∧ banned.length ≤ 134 ∧
      reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=freeOrder m ∧
      ∀ (inside : Path (fun x y => colour x y=c) (gap m+1)),
        (∀ j, inside.vertex j ∈ DistinctRepresentatives.available (freePool vertices banned left) reserve) →
        ∀ u v : Fin (witnessOrder m), u ≠ v →
          colour (inside.vertex ⟨gap m, by omega⟩) (W u)=c →
          colour (W v) (inside.vertex ⟨0, by omega⟩)=c →
          Nonempty (ReturnFor colour c inside W) := by
  obtain ⟨banned, base, bannedDistinct, removed, baseDistinct, baseBanned, baseMember, strong⟩ :=
    OldAnchorRecruitment.recruit_old_anchors m (gap m+1) lower vertices distinct colour c W
      majority high highDegree weak weakDistinct budget incident weakCoverage
  have sideBound : minimumOrder m ≤ (freePool vertices banned left).length := by
    have loss := freePool_loss vertices banned left distinct
    omega
  obtain ⟨reserve, reserveDistinct, reserveSubset, _, size, replacement⟩ :=
    RealReserveContext798.reserve_context m lower upper vertices banned colour c symmetric left right
      distinct cover separate removed sideBound W outsideW majority k room
      (fun j hj hj' => highDegree j (blockHigh j hj hj'))
  refine ⟨banned, reserve, bannedDistinct, removed, reserveDistinct, reserveSubset, size, ?_⟩
  intro inside pathFree u v different exit enter
  apply ReservedCycleReturn.return_from_reserved_cycle colour c symmetric vertices banned reserve
    (freePool vertices banned left) distinct
    (fun _ hx => ((mem_freePool _ _ _ _).mp hx).1)
    (fun _ hx => ((mem_freePool _ _ _ _).mp hx).2.1)
    W injective outsideW k room replacement inside (by omega) pathFree base baseDistinct
    baseBanned baseMember strong u v different
  · simpa using exit
  · exact enter

theorem exact_cycle_length (m : Nat) (lower : 798 ≤ m) : gap m+2*witnessOrder m=2*m+1 := by
  unfold gap witnessOrder
  omega

end Erdos556.RecruitedReturn798
