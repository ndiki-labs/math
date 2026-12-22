module
import all Erdos556External.TailPreparedReturns
import all Erdos556External.CleanedJReturn798

/-! Private #556, Christian Hissibini. Full structural J-return lot.
r85 IMPAIRS-HALL-FERMETURE-UNIFORME: the SAME actual J/order, one shared
R0, both actual side reserves, exact free complements, and real returns
for every later attached simple path in a free complement. No witnesses,
anchor catalogue, pools, reserves or ReturnFor are supplied.
This is a RETURN FACTORY. Existence/recruitment of the required attached
free paths (including FLPS and seed branches) and the master remain OPEN.
-/
namespace Erdos556External.ActualTailReturnFactory
open Erdos556 Erdos556Splices BipartiteLayerTransport DominantBudgetRecruitment
open CommonNeighbourPools ReserveWindow798 SevenPivotOrder
set_option autoImplicit false

def sideTest {N : Nat} (sides : Bool → List (Fin N)) (side : Bool) (x : Fin N) : Bool :=
  decide (x∈sides side)

theorem actual_side_filter {N : Nat} (sides : Bool → List (Fin N))
    (distinct : (pool sides).Nodup) (side : Bool) :
    (pool sides).filter (sideTest sides side)=sides side := by
  let ss : Fin 2 → List (Fin N) := fun i => if i=0 then sides false else sides true
  have apart : Disjoint (ss 0) (ss 1) := (List.nodup_append.mp distinct).2.2
  have equal := CleanedJReturn798.actual_side_filters ss apart
  cases side
  · exact equal.1
  · exact equal.2

structure Factory {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)) where
  chosen : Fin 3
  choice : chosen=red ∨ chosen=green
  W : Fin (witnessOrder m) → Fin N
  injective : Function.Injective W
  inJ : ∀ i,∃ j,W i=frame.labels j
  banned : List (Fin N)
  bannedDistinct : banned.Nodup
  bannedBudget : banned.length≤137
  reserve : Bool → List (Fin N)
  reserveDistinct : ∀ side,(reserve side).Nodup
  reservesApart : Disjoint (reserve false) (reserve true)
  reserveInside : ∀ side,reserve side ⊆ freePool (pool frame.clean) banned (sideTest frame.clean side)
  freeSize : ∀ side,
    (DistinctRepresentatives.available (freePool (pool frame.clean) banned (sideTest frame.clean side))
      (reserve side)).length=TailReserveCounting.freeOrder m
  returns : ∀ side (inside : OddWindows.Path (fun x y => colour x y=chosen) (gap m+1)),
    (∀ j,inside.vertex j∈DistinctRepresentatives.available
      (freePool (pool frame.clean) banned (sideTest frame.clean side)) (reserve side)) →
    ∀ u v : Fin (witnessOrder m),u≠v →
      colour (inside.vertex ⟨gap m,by omega⟩) (W u)=chosen →
      colour (W v) (inside.vertex ⟨0,by omega⟩)=chosen →
      Nonempty (OddReturn.ReturnFor colour chosen inside W)

theorem make_from_actual_J {N m : Nat} (tail : 1499≤m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (sizes : ∀ i,72*m<25*(frame.clean i).length+50)
    (upper : ∀ i,(frame.clean i).length≤3*m+1)
    (many : CoreBudgetTail.cutoff m+2≤frame.order)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (Factory frame) := by
  classical
  let vertices := pool frame.clean
  obtain ⟨chosen,W,t,weak,choice,injective,inJ,budget,weakDistinct,majority,incident,coverage,block,_⟩ :=
    TailJReturnRecruitment.recruit_order_from_actual_J tail sides exterior colour symmetric
      red green blue different frame sizes upper many cycleFree
  let high := fun i => 1000*vertices.length+800*m<2000*(neighbours vertices colour chosen (W i)).length
  have strongThreshold : gap m+1+(witnessOrder m-1)=2*m-witnessOrder m+1 := by
    unfold gap witnessOrder
    omega
  have weakCoverage : ∀ i,(common vertices colour chosen (W i) (W (next i))).length<
      (gap m+1)+(witnessOrder m-1) → ∃ j,weak j=i := by
    intro i small
    apply coverage i
    intro strong
    rw [strongThreshold] at small
    exact Nat.not_lt_of_ge strong.2 small
  obtain ⟨banned,base,bannedDistinct,removed,baseDistinct,baseBanned,baseMember,strong⟩ :=
    TailOldAnchorRecruitment.recruit_old_anchors m (gap m+1) tail vertices frame.distinct
      colour chosen W majority high (fun _ h => h) weak weakDistinct budget incident weakCoverage
  have outsideW : ∀ x∈vertices,∀ j,x≠W j := by
    intro x hx j
    obtain ⟨a,equal⟩ := inJ j
    rw [equal]
    exact frame.outside x hx a
  have covers : ∀ side x,x∈vertices →
      (sideTest frame.clean side x || sideTest frame.clean (!side) x)=true := by
    intro side x hx
    change x∈frame.clean false++frame.clean true at hx
    cases side <;> rcases List.mem_append.mp hx with h | h <;> simp [sideTest,h]
  have separates : ∀ side x,x∈vertices → sideTest frame.clean side x=true →
      sideTest frame.clean (!side) x=false := by
    intro side x _ hx
    have member : x∈frame.clean side := of_decide_eq_true hx
    have apart := (List.nodup_append.mp frame.distinct).2.2
    cases side
    · have absent : x∉frame.clean true := fun ht => apart x member x ht rfl
      simp [sideTest,absent]
    · have absent : x∉frame.clean false := fun ht => apart x ht x member rfl
      simp [sideTest,absent]
  have lowerSide : ∀ side,TailJGeometry.sideLower m≤(vertices.filter (sideTest frame.clean side)).length := by
    intro side
    rw [actual_side_filter frame.clean frame.distinct]
    have bound := sizes side
    unfold TailJGeometry.sideLower
    omega
  have freeLower : ∀ side,TailReserveCounting.baseline m≤
      (freePool vertices banned (sideTest frame.clean side)).length := by
    intro side
    have loss := RecruitedReturn798.freePool_loss vertices banned (sideTest frame.clean side) frame.distinct
    have lower := lowerSide side
    unfold TailReserveCounting.baseline
    omega
  have room : 0+7≤witnessOrder m := by unfold witnessOrder;omega
  have blockHigh : ∀ j : Fin (witnessOrder m),0≤j.val → j.val<0+7 → high j := by
    intro j _ hj
    exact block j (by omega)
  have each : ∀ side,∃ reserve : List (Fin N),reserve.Nodup ∧
      reserve ⊆ freePool vertices banned (sideTest frame.clean side) ∧
      (reserve++freePool vertices banned (sideTest frame.clean (!side))).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices banned (sideTest frame.clean side)) reserve).length=
        TailReserveCounting.freeOrder m ∧
      RealReserveContext798.ReplacementContract colour chosen banned reserve
        (freePool vertices banned (sideTest frame.clean side)) W 0 room := by
    intro side
    exact TailRealReserveContext.reserve_context tail vertices banned colour chosen symmetric
      (sideTest frame.clean side) (sideTest frame.clean (!side)) frame.distinct
      (covers side) (separates side) removed (freeLower side) W outsideW majority 0 room blockHigh
  let reserve := fun side => Classical.choose (each side)
  have spec := fun side => Classical.choose_spec (each side)
  have apartReserves : Disjoint (reserve false) (reserve true) := by
    intro x hx y hy equal
    have left := (mem_freePool vertices banned (sideTest frame.clean false) x).mp ((spec false).2.1 hx)
    have right := (mem_freePool vertices banned (sideTest frame.clean true) y).mp ((spec true).2.1 hy)
    have leftIn : x∈frame.clean false := of_decide_eq_true left.2.2
    have rightIn : y∈frame.clean true := of_decide_eq_true right.2.2
    exact (List.nodup_append.mp frame.distinct).2.2 x leftIn y rightIn equal
  refine ⟨{
    chosen := chosen
    choice := choice
    W := W
    injective := injective
    inJ := inJ
    banned := banned
    bannedDistinct := bannedDistinct
    bannedBudget := removed
    reserve := reserve
    reserveDistinct := fun side => (spec side).1
    reservesApart := apartReserves
    reserveInside := fun side => (spec side).2.1
    freeSize := fun side => (spec side).2.2.2.1
    returns := ?_ }⟩
  intro side inside pathFree u v differentUV exit enter
  apply ReservedCycleReturn.return_from_reserved_cycle colour chosen symmetric vertices banned (reserve side)
    (freePool vertices banned (sideTest frame.clean side)) frame.distinct
    (fun _ hx => ((mem_freePool _ _ _ _).mp hx).1)
    (fun _ hx => ((mem_freePool _ _ _ _).mp hx).2.1)
    W injective outsideW 0 room (spec side).2.2.2.2 inside (by omega) pathFree
      base baseDistinct baseBanned baseMember strong u v differentUV
  · simpa using exit
  · exact enter

#print axioms Erdos556External.ActualTailReturnFactory.make_from_actual_J

open ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget ActualTailJFromSparse

theorem recruit_same_stage_return_factory {m : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (initialLower : 4*m+1≤(pool initial).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    ∃ j,j≤TailLayerLengths.sourceSteps m ∧
      147*m<25*(pool (stage initial colour blue j)).length ∧
      (pool (stage initial colour blue j)).length<7*m-4 ∧
      (pool (stage initial colour blue j)).Nodup ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
      ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
      ((pool (stage initial colour blue (j+1))).length-(pool (stage initial colour blue j)).length≤1) ∧
      (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
      ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
         (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
         (∀ i,72*m<25*(frame.clean i).length+50) ∧
         (∀ i,(frame.clean i).length≤3*m+1) ∧
         CoreBudgetTail.cutoff m+2≤frame.order ∧ Nonempty (Factory frame) := by
  obtain ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many⟩ :=
    ActualTailJWithoutNucleus.recruit_same_stage_with_J tail initial colour symmetric red green blue
      rg rb gb initialPaths initialDistinct initialApart initialIndependent cycleFree initialLower stableCap dominant
  exact ⟨j,budget,large,cap,distinct,fullPaths,shortPaths,sparse,both,frame,sizes,upper,many,
    make_from_actual_J tail (stage initial colour blue j) (exterior (stage initial colour blue j))
      colour symmetric red green blue rg frame sizes upper many cycleFree⟩

#check Erdos556External.ActualTailReturnFactory.recruit_same_stage_return_factory
#print axioms Erdos556External.ActualTailReturnFactory.recruit_same_stage_return_factory
end Erdos556External.ActualTailReturnFactory
