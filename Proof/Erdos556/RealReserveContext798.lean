module
import all Erdos556.ReservedReplacementAnchors

/-! Private #556, Christian Hissibini.
Recruit the reserve before the internal path. The actual free complement
has the certified source order, and every later path in that complement
admits fresh replacement anchors for the three spaced candidates.
-/
namespace Erdos556.RealReserveContext798

open CommonNeighbourPools SevenPivotOrder OddWindows ReservedReplacementAnchors

theorem available_length_exact (vertices reserve : List V)
    (distinct : vertices.Nodup) (reserveDistinct : reserve.Nodup) (subset : reserve ⊆ vertices) :
    (DistinctRepresentatives.available vertices reserve).length=vertices.length-reserve.length := by
  classical
  let removed := vertices.filter (fun x => decide (x ∈ reserve))
  have perm : removed.Perm reserve := by
    apply (List.perm_ext_iff_of_nodup (distinct.filter _) reserveDistinct).mpr
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨subset h, h⟩⟩
  have split : vertices.length=removed.length+(DistinctRepresentatives.available vertices reserve).length := by
    simpa [removed, DistinctRepresentatives.available, List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (fun x => decide (x ∈ reserve)) (l := vertices)
  have size := perm.length_eq
  omega

def ReplacementContract {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (banned reserve sideVertices : List (Fin N)) (W : Fin g → Fin N)
    (k : Nat) (room : k+7 ≤ g) : Prop :=
  ∀ q (inside : Path (fun x y => colour x y=c) q),
    (∀ j, inside.vertex j ∈ DistinctRepresentatives.available sideVertices reserve) →
    ∀ (i : Fin 3) (a b : Fin g), pivotIndex k room i ≠ a → pivotIndex k room i ≠ b →
      ∃ first second bypass : Fin N,
        first ≠ second ∧ first ≠ bypass ∧ second ≠ bypass ∧
        (colour (W a) first=c ∧ colour first (W (pivotIndex k room i))=c) ∧
        (colour (W (pivotIndex k room i)) second=c ∧ colour second (W b)=c) ∧
        (colour (W (beforeIndex k room i)) bypass=c ∧ colour bypass (W (afterIndex k room i))=c) ∧
        Fresh banned inside W first ∧ Fresh banned inside W second ∧ Fresh banned inside W bypass

theorem reserve_context {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ 134)
    (sideBound : ReserveWindow798.minimumOrder m ≤ (freePool vertices banned left).length)
    (W : Fin (ReserveWindow798.witnessOrder m) → Fin N)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7 ≤ ReserveWindow798.witnessOrder m)
    (blockHigh : ∀ j : Fin (ReserveWindow798.witnessOrder m), k ≤ j.val → j.val < k+7 →
      2000*(neighbours vertices colour c (W j)).length > 1000*vertices.length+740*m) :
    ∃ reserve : List (Fin N), reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=
        ReserveWindow798.freeOrder m ∧
      ReplacementContract colour c banned reserve (freePool vertices banned left) W k room := by
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, availableDistinct, ordinaryQuota, bypassQuota⟩ :=
    ThreePivotReserves798.reserve_for_all_three_pivots m lower upper vertices banned colour c left right
      distinct cover separate removed sideBound W majority k room blockHigh
  have freeSize := available_length_exact (freePool vertices banned left) reserve
    (freePool_distinct _ _ _ distinct) reserveDistinct reserveSubset
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sourceSize, _⟩ := ReserveWindow798.profile_valid m lower upper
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

end Erdos556.RealReserveContext798
