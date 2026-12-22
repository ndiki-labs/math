module
import all Erdos556External.TailCommonReserve
import all Erdos556.TransitionCatalogue
import all Erdos556.OldAnchorRecruitment
import all Erdos556.ReservedCycleReturn

/-! Private #556, Christian Hissibini. Full J-return development lot.
r85 IMPAIRS-HALL-FERMETURE-UNIFORME.md: actual R0, common reserve,
prescribed opening and three fresh transitions. The whole cut is retained.
The future internal path is quantified AFTER the reserve choice. This
constructs returns for paths in the real free complement; recruiting such
paths, exact FLPS and the master remain separate OPEN obligations.
-/
namespace Erdos556External.TailOldAnchorRecruitment
open Erdos556 CommonNeighbourPools SevenPivotOrder

theorem recruit_old_anchors {N g t : Nat} (m q : Nat) (tail : 1499≤m)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (W : Fin g → Fin N)
    (majority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (W i)).length)
    (high : Fin g → Prop)
    (highDegree : ∀ i, high i → 2000*(neighbours vertices colour c (W i)).length >
      1000*vertices.length+800*m)
    (weak : Fin t → Fin g) (weakDistinct : Function.Injective weak) (budget : t ≤ 137)
    (incident : ∀ j, high (weak j) ∨ high (next (weak j)))
    (coverage : ∀ i, (common vertices colour c (W i) (W (next i))).length < q+(g-1) →
      ∃ j, weak j=i) :
    ∃ (banned : List (Fin N)) (base : Fin g → Option (Fin N)),
      banned.Nodup ∧ banned.length ≤ 137 ∧
      (∀ i j x, base i=some x → base j=some x → i=j) ∧
      (∀ i x, base i=some x → x ∈ banned) ∧
      (∀ i x, base i=some x → x ∈ common vertices colour c (W i) (W (next i))) ∧
      (∀ i, base i=none → q+(g-1) ≤ (common vertices colour c (W i) (W (next i))).length) := by
  let choices := fun j : Fin t => common vertices colour c (W (weak j)) (W (next (weak j)))
  have enough : ∀ j, t ≤ (choices j).length := by
    intro j
    have codegree : 400*m/1000+1 ≤ (choices j).length := by
      rcases incident j with left | right
      · have h := one_pivot_codegree vertices colour c (W (weak j)) (W (next (weak j)))
          400 m (by have h := highDegree _ left; omega) (majority _)
        simpa [choices] using h
      · have h := one_pivot_codegree vertices colour c (W (next (weak j))) (W (weak j))
          400 m (by have h := highDegree _ right; omega) (majority _)
        have same : common vertices colour c (W (next (weak j))) (W (weak j))=
            common vertices colour c (W (weak j)) (W (next (weak j))) := by
          apply List.filter_congr
          intro x _
          exact Bool.and_comm _ _
        rw [same] at h
        exact h
    omega
  obtain ⟨banned, base, bannedDistinct, size, baseDistinct, baseBanned, members, absent⟩ :=
    OldAnchorRecruitment.allocate_indexed weak weakDistinct choices
      (fun j => common_distinct vertices colour c _ _ distinct) enough
  refine ⟨banned, base, bannedDistinct, by omega, baseDistinct, baseBanned, ?_, ?_⟩
  · intro i x hi
    obtain ⟨j, equal, member⟩ := members i x hi
    simpa [choices, equal] using member
  · intro i hi
    have notWeak := (absent i).mp hi
    apply Nat.le_of_not_lt
    intro small
    obtain ⟨j, equal⟩ := coverage i small
    exact notWeak j equal


#print axioms Erdos556External.TailOldAnchorRecruitment.recruit_old_anchors
end Erdos556External.TailOldAnchorRecruitment


namespace Erdos556External.TailThreePivotReserves
open Erdos556 CommonNeighbourPools SevenPivotOrder TransitionCatalogue
open FiniteReserves BinomialCertificates TailReserveCounting
set_option autoImplicit false

theorem catalogue_count {m : Nat} (tail : 1499≤m) :
    ReserveWindow798.ordinaryEvents m+3≤chooseCount (ReserveWindow798.witnessOrder m) 2 := by
  let g := ReserveWindow798.witnessOrder m
  have large : 7≤g := by dsimp [g,ReserveWindow798.witnessOrder];omega
  have doubled := TailReserveCounting.choose_two_mul g
  have factor : 6*g≤g*(g-1) := by
    calc
      _ = g*6 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  change 3*(g-1)+3≤chooseCount g 2
  omega

theorem reserve_for_all_three_pivots {N m : Nat} (tail : 1499≤m)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x∈vertices,(left x || right x)=true)
    (separate : ∀ x∈vertices,left x=true → right x=false)
    (removed : banned.length≤137)
    (sideBound : baseline m≤(freePool vertices banned left).length)
    (W : Fin (ReserveWindow798.witnessOrder m) → Fin N)
    (majority : ∀ j,vertices.length≤2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7≤ReserveWindow798.witnessOrder m)
    (blockHigh : ∀ j : Fin (ReserveWindow798.witnessOrder m),k≤j.val → j.val<k+7 →
      1000*vertices.length+800*m<2000*(neighbours vertices colour c (W j)).length) :
    ∃ reserve : List (Fin N),reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      reserve.length=(freePool vertices banned left).length-freeOrder m ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=freeOrder m ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (∀ i : Fin 3,∀ j : Fin (ReserveWindow798.witnessOrder m),pivotIndex k room i≠j →
        2≤(common (reserve++freePool vertices banned right) colour c (W (pivotIndex k room i)) (W j)).length) ∧
      (∀ i : Fin 3,3≤(common (reserve++freePool vertices banned right) colour c
        (W (beforeIndex k room i)) (W (afterIndex k room i))).length) := by
  let ordinaryU := fun p : Fin (ReserveWindow798.ordinaryEvents m) => W (ordinaryFirst k room p)
  let ordinaryV := fun p : Fin (ReserveWindow798.ordinaryEvents m) => W (ordinarySecond k room p)
  let bypassU := fun i : Fin 3 => W (beforeIndex k room i)
  let bypassV := fun i : Fin 3 => W (afterIndex k room i)
  let U : Fin (ReserveWindow798.ordinaryEvents m+3) → Fin N := Fin.addCases ordinaryU bypassU
  let V : Fin (ReserveWindow798.ordinaryEvents m+3) → Fin N := Fin.addCases ordinaryV bypassV
  have high : ∀ i,1000*vertices.length+800*m<2000*(neighbours vertices colour c (U i)).length := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have inside := ordinaryFirst_in_block k room j
      simpa [U,ordinaryU] using blockHigh _ inside.1 inside.2
    · intro j
      have inside := before_in_block k room j
      simpa [U,bypassU] using blockHigh _ inside.1 inside.2
  have pairedMajority : ∀ i,vertices.length≤2*(neighbours vertices colour c (V i)).length := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j;simpa [V,ordinaryV] using majority (ordinarySecond k room j)
    · intro j;simpa [V,bypassV] using majority (afterIndex k room j)
  obtain ⟨reserve,rd,rs,size,free,unionDistinct,met⟩ := TailCommonReserve.from_actual_degrees tail
    vertices banned colour c left right distinct cover separate removed sideBound U V high pairedMajority (catalogue_count tail)
  refine ⟨reserve,rd,rs,size,free,unionDistinct,?_,?_⟩
  · intro i j different
    obtain ⟨p,first,second⟩ := ordinary_covers k room i j different
    have bound := met (Fin.castAdd 3 p)
    have firstValue : U (Fin.castAdd 3 p)=ordinaryU p := by
      exact Fin.addCases_left (m:=ReserveWindow798.ordinaryEvents m) (n:=3)
        (motive:=fun _ : Fin (ReserveWindow798.ordinaryEvents m+3) => Fin N)
        (left:=ordinaryU) (right:=bypassU) p
    have secondValue : V (Fin.castAdd 3 p)=ordinaryV p := by
      exact Fin.addCases_left (m:=ReserveWindow798.ordinaryEvents m) (n:=3)
        (motive:=fun _ : Fin (ReserveWindow798.ordinaryEvents m+3) => Fin N)
        (left:=ordinaryV) (right:=bypassV) p
    rw [firstValue,secondValue] at bound
    have result : 3≤(common (reserve++freePool vertices banned right) colour c
        (W (pivotIndex k room i)) (W j)).length := by
      simpa only [ordinaryU,ordinaryV,first,second] using bound
    omega
  · intro i
    simpa [U,V,bypassU,bypassV] using met (Fin.natAdd (ReserveWindow798.ordinaryEvents m) i)

#print axioms Erdos556External.TailThreePivotReserves.reserve_for_all_three_pivots
end Erdos556External.TailThreePivotReserves

namespace Erdos556External.TailRealReserveContext
open Erdos556 CommonNeighbourPools SevenPivotOrder OddWindows ReservedReplacementAnchors
open TailReserveCounting
set_option autoImplicit false

theorem reserve_context {N m : Nat} (tail : 1499≤m)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (symmetric : ∀ x y,colour x y=colour y x)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x∈vertices,(left x || right x)=true)
    (separate : ∀ x∈vertices,left x=true → right x=false)
    (removed : banned.length≤137)
    (sideBound : baseline m≤(freePool vertices banned left).length)
    (W : Fin (ReserveWindow798.witnessOrder m) → Fin N)
    (outsideW : ∀ x∈vertices,∀ j,x≠W j)
    (majority : ∀ j,vertices.length≤2*(neighbours vertices colour c (W j)).length)
    (k : Nat) (room : k+7≤ReserveWindow798.witnessOrder m)
    (blockHigh : ∀ j : Fin (ReserveWindow798.witnessOrder m),k≤j.val → j.val<k+7 →
      2000*(neighbours vertices colour c (W j)).length>1000*vertices.length+800*m) :
    ∃ reserve : List (Fin N),reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      (reserve++freePool vertices banned right).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=freeOrder m ∧
      RealReserveContext798.ReplacementContract colour c banned reserve (freePool vertices banned left) W k room := by
  obtain ⟨reserve,rd,rs,_,free,unionDistinct,ordinaryQuota,bypassQuota⟩ :=
    TailThreePivotReserves.reserve_for_all_three_pivots tail vertices banned colour c left right distinct
      cover separate removed sideBound W majority k room blockHigh
  refine ⟨reserve,rd,rs,unionDistinct,free,?_⟩
  intro q inside pathFree i a b differentA differentB
  have freePath : ∀ j,inside.vertex j∈freePool vertices banned left :=
    fun j => ((DistinctRepresentatives.mem_available _ _ _).mp (pathFree j)).1
  have outsideReserve : ∀ j,inside.vertex j∉reserve :=
    fun j => ((DistinctRepresentatives.mem_available _ _ _).mp (pathFree j)).2
  exact replacement_anchors vertices banned reserve colour c symmetric left right W inside
    rs unionDistinct separate outsideW freePath outsideReserve k room ordinaryQuota bypassQuota
      i a b differentA differentB

#print axioms Erdos556External.TailRealReserveContext.reserve_context
end Erdos556External.TailRealReserveContext


namespace Erdos556External.TailPreparedReturns
open Erdos556 CommonNeighbourPools SevenPivotOrder OddWindows OddReturn ReserveWindow798
theorem prepare_all_returns {N t : Nat} (m : Nat) (tail : 1499≤m)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (sideOrder : TailJGeometry.sideLower m ≤ (vertices.filter left).length)
    (W : Fin (witnessOrder m) → Fin N) (injective : Function.Injective W)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (majority : ∀ j, vertices.length ≤ 2*(neighbours vertices colour c (W j)).length)
    (high : Fin (witnessOrder m) → Prop)
    (highDegree : ∀ j, high j → 2000*(neighbours vertices colour c (W j)).length >
      1000*vertices.length+800*m)
    (weak : Fin t → Fin (witnessOrder m)) (weakDistinct : Function.Injective weak)
    (budget : t ≤ 137) (incident : ∀ j, high (weak j) ∨ high (next (weak j)))
    (weakCoverage : ∀ j,
      (common vertices colour c (W j) (W (next j))).length < gap m+1+(witnessOrder m-1) →
      ∃ i, weak i=j)
    (k : Nat) (room : k+7 ≤ witnessOrder m)
    (blockHigh : ∀ j : Fin (witnessOrder m), k ≤ j.val → j.val < k+7 → high j) :
    ∃ banned reserve : List (Fin N), banned.Nodup ∧ banned.length ≤ 137 ∧
      reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=TailReserveCounting.freeOrder m ∧
      ∀ (inside : Path (fun x y => colour x y=c) (gap m+1)),
        (∀ j, inside.vertex j ∈ DistinctRepresentatives.available (freePool vertices banned left) reserve) →
        ∀ u v : Fin (witnessOrder m), u ≠ v →
          colour (inside.vertex ⟨gap m, by omega⟩) (W u)=c →
          colour (W v) (inside.vertex ⟨0, by omega⟩)=c →
          Nonempty (ReturnFor colour c inside W) := by
  obtain ⟨banned, base, bannedDistinct, removed, baseDistinct, baseBanned, baseMember, strong⟩ :=
    TailOldAnchorRecruitment.recruit_old_anchors m (gap m+1) tail vertices distinct colour c W
      majority high highDegree weak weakDistinct budget incident weakCoverage
  have sideBound : TailReserveCounting.baseline m ≤ (freePool vertices banned left).length := by
    have loss := RecruitedReturn798.freePool_loss vertices banned left distinct
    unfold TailReserveCounting.baseline
    omega
  obtain ⟨reserve, reserveDistinct, reserveSubset, _, size, replacement⟩ :=
    TailRealReserveContext.reserve_context tail vertices banned colour c symmetric left right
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

#print axioms Erdos556External.TailPreparedReturns.prepare_all_returns
end Erdos556External.TailPreparedReturns
