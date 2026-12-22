module
import all Erdos556External.ActualCleanedProfile798
import all Erdos556External.CleanedJReturn798

/-! Private necessary candidate for ActualCoupledReturns798.recruit.
Christian Hissibini. One actual W and one R0 shared by both sides.
Both reserves are chosen before every future attached internal path.
Unelaborated candidate; no scientific admission claimed.
-/
namespace Erdos556External.CoupledReturnFactory798
open Erdos556 Erdos556Splices BipartiteLayerTransport DominantBudgetRecruitment
open CommonNeighbourPools ReserveWindow798 SevenPivotOrder
open ActualTailReturnFactory
set_option autoImplicit false

structure Factory {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {outside : List (Fin N)}
    (frame : CleanCut colour red green blue sides outside (CoreBudgetTail.cutoff m)) where
  chosen : Fin 3
  choice : chosen=red ∨ chosen=green
  W : Fin (witnessOrder m) → Fin N
  injective : Function.Injective W
  inJ : ∀ i,∃ j,W i=frame.labels j
  banned : List (Fin N)
  bannedDistinct : banned.Nodup
  bannedBudget : banned.length≤134
  reserve : Bool → List (Fin N)
  reserveDistinct : ∀ side,(reserve side).Nodup
  reservesApart : Disjoint (reserve false) (reserve true)
  reserveInside : ∀ side,reserve side ⊆ freePool (pool frame.clean) banned (sideTest frame.clean side)
  freeSize : ∀ side,
    (DistinctRepresentatives.available (freePool (pool frame.clean) banned (sideTest frame.clean side))
      (reserve side)).length=freeOrder m
  returns : ∀ side,ReturnFactories798.Ready m colour chosen W
    (DistinctRepresentatives.available (freePool (pool frame.clean) banned (sideTest frame.clean side))
      (reserve side))

theorem make_from_actual_J {N m : Nat} (lower : 798≤m) (upperM : m≤1322)
    (sides : Bool → List (Fin N)) (outside : List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (frame : CleanCut colour red green blue sides outside (CoreBudgetTail.cutoff m))
    (large : 147*m<25*(pool sides).length)
    (threshold : 32*(m*m)<9*(((pool sides).length-4*m)*((pool sides).length-4*m)))
    (sizes : ∀ i,(frame.clean i).length≤3*m+1)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (Factory frame) := by
  classical
  obtain ⟨sideSize,cliqueSide,cutUpper,many⟩ := ActualCleanedProfile798.bounds lower upperM frame large threshold sizes
  have cliqueBound := ActualCleanedProfile798.clique_bounds lower upperM colour symmetric red green blue
    different sides outside frame cliqueSide many cycleFree
  let J := ActualCleanedProfile798.witnesses frame
  let vertices := pool frame.clean
  let bit : Fin 2 → Bool := fun i => if i=0 then false else true
  let ss : Fin 2 → List (Fin N) := fun i => frame.clean (bit i)
  have apart : Disjoint (ss 0) (ss 1) := (List.nodup_append.mp frame.distinct).2.2
  have poolMember (side : Bool) (x : Fin N) (hx : x∈frame.clean side) : x∈vertices := by
    cases side
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  have cutPalette : ∀ i,∀ x∈ss i,∀ w∈J,colour x w=red ∨ colour x w=green := by
    intro i x hx w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact frame.cutPalette (bit i) x hx j
  have outsideJ : ∀ i,∀ w∈J,∀ x∈ss i,w≠x := by
    intro i w hw x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact (frame.outside x (poolMember (bit i) x hx) j).symm
  obtain ⟨capR,capG⟩ := LowCaps798.both_low_family_caps lower upperM ss J
    (fun i => frame.eachDistinct (bit i)) apart (fun i => sideSize (bit i)) cutUpper colour symmetric red green
    different outsideJ (fun i => frame.internalPalette (bit i)) cutPalette
    (fun i => cliqueBound (bit i)) cycleFree
  have bicolour : ∀ w∈J,∀ x∈vertices,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    rcases List.mem_append.mp hx with left|right
    · exact frame.cutPalette false x left j
    · exact frame.cutPalette true x right j
  obtain ⟨chosen,pivots,remaining,choice,pivotSize,witnessSize,witnessDistinct,subset,majority,highDegree⟩ :=
    JWitnessRecruitment798.recruit_witnesses m lower vertices J (List.nodup_ofFn.mpr frame.injective)
      colour red green different bicolour capR capG many
  let good := fun u v => u≠v ∧ 2*m-witnessOrder m+1≤(common vertices colour chosen u v).length
  have cutOrder : 2*(minimumOrder m+134)≤vertices.length := by
    have first := sideSize false
    have last := sideSize true
    change 2*(minimumOrder m+134)≤(frame.clean false++frame.clean true).length
    rw [List.length_append]
    omega
  obtain ⟨paths,pathCover,few⟩ := StrongPathCover.strong_path_cover_798 m lower upperM vertices remaining
    colour chosen (List.nodup_append.mp witnessDistinct).2.1
    (fun w hw => majority w (List.mem_append_right pivots hw)) cutOrder
  obtain ⟨W,t,weak,WDistinct,WFamily,budget,weakDistinct,incident,coverage,block⟩ :=
    SevenPivotRecruitment.recruit_order (good:=good) (fun x => x∈pivots) pivots remaining
      (witnessOrder m) witnessSize witnessDistinct pivotSize (fun _ hx => hx) paths pathCover few
  have memberW (i) : W i∈pivots++remaining := WFamily.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have inJ (i) : ∃ j,W i=frame.labels j := by
    have member := subset (memberW i)
    obtain ⟨j,equal⟩ := List.mem_ofFn.mp member
    exact ⟨j,equal.symm⟩
  have outsideW : ∀ x∈vertices,∀ i,x≠W i := by
    intro x hx i
    obtain ⟨j,equal⟩ := inJ i
    rw [equal]
    exact frame.outside x hx j
  have room : 0+7≤witnessOrder m := by unfold witnessOrder;omega
  let high := fun i => W i∈pivots
  have strongThreshold := PreparedReturns798.strong_threshold m lower
  have weakCoverage : ∀ i,(common vertices colour chosen (W i) (W (next i))).length<
      gap m+1+(witnessOrder m-1) → ∃ j,weak j=i := by
    intro i small
    apply coverage i
    intro strong
    exact Nat.not_lt_of_ge strong.2 (by simpa only [strongThreshold] using small)
  obtain ⟨banned,base,bannedDistinct,removed,baseDistinct,baseBanned,baseMember,strong⟩ :=
    OldAnchorRecruitment.recruit_old_anchors m (gap m+1) lower vertices frame.distinct colour chosen W
      (fun j => majority (W j) (memberW j)) high (fun j hj => highDegree (W j) hj)
      weak weakDistinct budget incident weakCoverage
  have covers : ∀ side x,x∈vertices →
      (sideTest frame.clean side x || sideTest frame.clean (!side) x)=true := by
    intro side x hx
    change x∈frame.clean false++frame.clean true at hx
    cases side <;> rcases List.mem_append.mp hx with h|h <;> simp [sideTest,h]
  have separates : ∀ side x,x∈vertices → sideTest frame.clean side x=true →
      sideTest frame.clean (!side) x=false := by
    intro side x _ hx
    have member : x∈frame.clean side := of_decide_eq_true hx
    have disjoint := (List.nodup_append.mp frame.distinct).2.2
    cases side
    · have absent : x∉frame.clean true := fun ht => disjoint x member x ht rfl
      simp [sideTest,absent]
    · have absent : x∉frame.clean false := fun ht => disjoint x ht x member rfl
      simp [sideTest,absent]
  have each : ∀ side,∃ reserve : List (Fin N),reserve.Nodup ∧
      reserve ⊆ freePool vertices banned (sideTest frame.clean side) ∧
      (reserve++freePool vertices banned (sideTest frame.clean (!side))).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices banned (sideTest frame.clean side)) reserve).length=freeOrder m ∧
      RealReserveContext798.ReplacementContract colour chosen banned reserve
        (freePool vertices banned (sideTest frame.clean side)) W 0 room := by
    intro side
    have loss := RecruitedReturn798.freePool_loss vertices banned (sideTest frame.clean side) frame.distinct
    have actualSize := sideSize side
    have actualFilter := actual_side_filter frame.clean frame.distinct side
    have sideBound : minimumOrder m≤(freePool vertices banned (sideTest frame.clean side)).length := by
      change ((pool frame.clean).filter (sideTest frame.clean side)).length≤_ at loss
      rw [actualFilter] at loss
      omega
    exact RealReserveContext798.reserve_context m lower upperM vertices banned colour chosen symmetric
      (sideTest frame.clean side) (sideTest frame.clean (!side)) frame.distinct (covers side) (separates side)
      removed sideBound W outsideW (fun j => majority (W j) (memberW j)) 0 room
      (fun j _ hj => highDegree (W j) (block j hj))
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
    injective := WDistinct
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
    W WDistinct outsideW 0 room (spec side).2.2.2.2 inside (by omega) pathFree
      base baseDistinct baseBanned baseMember strong u v differentUV
  · simpa using exit
  · exact enter

#check make_from_actual_J
#print axioms make_from_actual_J
end Erdos556External.CoupledReturnFactory798
