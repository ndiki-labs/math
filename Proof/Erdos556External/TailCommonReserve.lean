module
import all Erdos556External.TailReserveCounting
import all Erdos556.CoupledReserve798

/-! Private #556, Christian Hissibini. Full J-return development lot.
Recruit a real common reserve from actual high/majority degree pairs on
the full cut, preserving the full opposite side outside R0. The faithful
finite choice theorem supplies three choices for each actual listed pair.
No common-pool size, mark sets or ready reserve is supplied. The catalogue
coverage and final opening/return consumer are connected separately.
-/
namespace Erdos556External.TailCommonReserve
open Erdos556 Erdos556Splices CommonNeighbourPools CoupledReserve798
open FiniteReserves BinomialCertificates TailReserveCounting
set_option autoImplicit false

theorem from_actual_degrees {N m t : Nat} (tail : 1499≤m)
    (vertices banned : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (left right : Fin N → Bool) (distinct : vertices.Nodup)
    (cover : ∀ x∈vertices,(left x || right x)=true)
    (separate : ∀ x∈vertices,left x=true → right x=false)
    (removed : banned.length≤137)
    (sideBound : baseline m≤(freePool vertices banned left).length)
    (U V : Fin t → Fin N)
    (high : ∀ i,1000*vertices.length+800*m<2000*(neighbours vertices colour c (U i)).length)
    (majority : ∀ i,vertices.length≤2*(neighbours vertices colour c (V i)).length)
    (count : t≤chooseCount (ReserveWindow798.witnessOrder m) 2) :
    ∃ reserve : List (Fin N),reserve.Nodup ∧ reserve ⊆ freePool vertices banned left ∧
      reserve.length=(freePool vertices banned left).length-freeOrder m ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=freeOrder m ∧
      (reserve++freePool vertices banned right).Nodup ∧
      ∀ i,3≤(common (reserve++freePool vertices banned right) colour c (U i) (V i)).length := by
  let sideVertices := freePool vertices banned left
  let pools := fun i => effectivePool sideVertices
    (freePool (common vertices colour c (U i) (V i)) banned left)
    (freePool (common vertices colour c (U i) (V i)) banned right) 3
  have sideDistinct : sideVertices.Nodup := freePool_distinct _ _ _ distinct
  have poolDistinct : ∀ i,(pools i).Nodup := by
    intro i
    dsimp [pools,effectivePool]
    split
    · exact freePool_distinct _ _ _ (common_distinct vertices colour c _ _ distinct)
    · exact sideDistinct
  have subset : ∀ i,pools i ⊆ sideVertices := by
    intro i
    dsimp [pools,effectivePool]
    split
    · exact common_pool_subset vertices banned colour c _ _ left
    · exact fun _ hx => hx
  have enough : ∀ i,TailReserveInequality.marks m≤(pools i).length := by
    intro i
    dsimp [pools,effectivePool]
    split
    · rename_i few
      have commonLower := TailJReturnRecruitment.high_common vertices colour c (U i) (V i) (high i) (majority i)
      have markBound := marked_pool_bound (common vertices colour c (U i) (V i)) banned left right
        (common_distinct vertices colour c _ _ distinct)
        (fun x hx => cover x ((mem_common vertices colour c _ _ x).mp hx).1)
        (2*m/5+1) 137 3 commonLower removed few
      unfold TailReserveInequality.marks
      omega
    · exact (parameters tail sideBound).2.1
  obtain ⟨reserve,reserveDistinct,reserveSubset,size,free,met⟩ := reserve_from_actual_pools tail
    sideVertices sideDistinct sideBound pools poolDistinct subset enough count
  have unionDistinct : (reserve++freePool vertices banned right).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨reserveDistinct,freePool_distinct _ _ _ distinct,?_⟩
    intro x hx y hy equal
    have inLeft := (mem_freePool vertices banned left x).mp (reserveSubset hx)
    have inRight := (mem_freePool vertices banned right y).mp hy
    have falseRight := separate x inLeft.1 inLeft.2.2
    rw [← equal] at inRight
    simp [falseRight] at inRight
  refine ⟨reserve,reserveDistinct,reserveSubset,size,free,unionDistinct,?_⟩
  intro i
  exact quota_from_effective vertices banned reserve colour c (U i) (V i) left right distinct reserveDistinct 3 (met i)

#print axioms Erdos556External.TailCommonReserve.from_actual_degrees
end Erdos556External.TailCommonReserve
