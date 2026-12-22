module
import all Erdos556.TransitionCatalogue
import all Erdos556.CoupledReserve798

/-! Private #556, Christian Hissibini.
Instantiate the faithful 3(g-1)+3 reserve union bound with the actual three
spaced candidates of the witness order. Coverage of all replacement pairs is
proved; pair families are no longer independent caller parameters.
-/
namespace Erdos556.ThreePivotReserves798

open CommonNeighbourPools SevenPivotOrder TransitionCatalogue

theorem reserve_for_all_three_pivots {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (removed : banned.length ≤ 134)
    (sideBound : ReserveWindow798.minimumOrder m ≤ (freePool vertices banned left).length)
    (W : Fin (ReserveWindow798.witnessOrder m) → Fin N)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7 ≤ ReserveWindow798.witnessOrder m)
    (blockHigh : ∀ j : Fin (ReserveWindow798.witnessOrder m), k ≤ j.val → j.val < k+7 →
      2000*(neighbours vertices colour c (W j)).length > 1000*vertices.length+740*m) :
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
      1000*vertices.length+740*m := by
    intro i
    have member := ordinaryFirst_in_block k room i
    exact blockHigh _ member.1 member.2
  have ordinaryMajority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (ordinaryV i)).length :=
    fun i => majority (ordinarySecond k room i)
  have bypassHighU : ∀ i, 2000*(neighbours vertices colour c (bypassU i)).length >
      1000*vertices.length+740*m := by
    intro i
    have member := before_in_block k room i
    exact blockHigh _ member.1 member.2
  have bypassHighV : ∀ i, 2000*(neighbours vertices colour c (bypassV i)).length >
      1000*vertices.length+740*m := by
    intro i
    have member := after_in_block k room i
    exact blockHigh _ member.1 member.2
  obtain ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ordinaryMet, bypassMet⟩ :=
    CoupledReserve798.reserve_from_real_degrees m lower upper vertices banned colour c left right
      distinct cover separate removed sideBound ordinaryU ordinaryV bypassU bypassV ordinaryHigh
      ordinaryMajority bypassHighU bypassHighV
  refine ⟨reserve, reserveDistinct, reserveSubset, size, unionDistinct, ?_, ?_⟩
  · intro i j different
    obtain ⟨p, first, second⟩ := ordinary_covers k room i j different
    have bound := ordinaryMet p
    simpa [ordinaryU, ordinaryV, first, second] using bound
  · exact bypassMet

end Erdos556.ThreePivotReserves798
