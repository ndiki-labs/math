module
import all C39RelaxedStop
import all OddGeneralLayerSchedule
import all Odd62ActualLayerStop

/-! The existing layer recurrence with the C39 secondary target weakened by one vertex. -/
namespace Erdos556External.C39RelaxedLayerStop

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open ExteriorPartitionBudget SaturatedExterior OddFixedLayerGrowth188 OddFixedActualLayerStop188
open OddGeneralLayerSchedule (shoreCheck)
open Odd62LayerSchedule (scheduleOK sparse_stage_of_schedule outsideCap)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

structure Profile where
  m : Nat
  edgeFloor : Nat
  target : Nat
  steps : List Nat
  schedule : scheduleOK m edgeFloor target (4*m-1) steps=true
  room : steps.length+(7*m-4-target+1)/2≤m-5
  target_enough : 23*m/4≤target ∧ 4*m+6≤target ∧ 10≤m
  shore_checked : shoreCheck m edgeFloor target=true

def Profile.bound (p : Profile) : Nat := p.steps.length+(7*p.m-4-p.target+1)/2

theorem Profile.bound_le (p : Profile) : p.bound≤p.m-5 := p.room

theorem Profile.small_shore_excluded (p : Profile) {t : Nat}
    (lower : p.target≤t) (upper : t<6*p.m) :
    (2*p.m+3)*(t-(2*p.m+3))+(8*p.m+1-t)+(4*p.m-5)+outsideCap p.m (8*p.m+1-t)<p.edgeFloor := by
  have member : t-p.target∈List.range (6*p.m-p.target) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp p.shore_checked (t-p.target) member
  rw [show p.target+(t-p.target)=t by omega] at row
  exact of_decide_eq_true row

theorem Profile.sparse_stage (p : Profile) (order : Nat → Nat)
    (initial : 4*p.m-1≤order 0)
    (monotone : ∀ j,order j≤order (j+1))
    (budget : ∀ j, j≤p.m-5 → order j<p.target →
      p.edgeFloor≤Odd62LayerSchedule.baseline p.m (order j)+(4*p.m-5)*(order (j+1)-order j))
    (noLarge : ∀ j,j≤p.m-5 → order j<7*p.m-4) :
    ∃ j, j≤p.bound ∧ p.target≤order j ∧ order (j+1)-order j≤1 :=
  sparse_stage_of_schedule p.schedule p.bound_le order initial monotone budget noLarge

private theorem product_with_small_shore {l r a : Nat} (small : l≤a) (large : a≤r) :
    l*r≤a*(l+r-a) := by
  have pulled : l+(a-l)=a := by omega
  have pushed : l+r-a+(a-l)=r := by omega
  have compare := Nat.mul_le_mul_right (a-l) (show l≤l+r-a by omega)
  calc
    l*r = l*((l+r-a)+(a-l)) := congrArg (fun t => l*t) pushed.symm
    _ = l*(l+r-a)+l*(a-l) := Nat.mul_add _ _ _
    _ ≤ l*(l+r-a)+(l+r-a)*(a-l) := Nat.add_le_add_left compare _
    _ = a*(l+r-a) := by rw [Nat.mul_comm (l+r-a),←Nat.add_mul,pulled]

theorem from_initial (profile : Profile)
    (colour : Erdos556.EdgeColouring (8*profile.m+1))
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*profile.m+1) colour)
    (density : profile.edgeFloor≤(colourGraph colour symmetric c).edgeCount)
    (departure : Odd62ActualLayerStop.InitialData (m:=profile.m) colour c) : Nonempty (C39RelaxedStop.Stop colour c) := by
  classical
  let m := profile.m
  have mLower : 10≤m := profile.target_enough.2.2
  obtain ⟨initial,initialPaths,initialDistinct,initialApart,initialIndependent,initialLower⟩ := departure
  obtain ⟨d,e,de,dc,ec⟩ := UniformOddTail.palette c
  have stableCap := ActualOddStableCap.stable_cap (by omega : 10≤m) (Nat.le_refl (8*m+1))
    colour symmetric c d e dc.symm ec.symm de absence
  let S := stage initial colour c
  let order (j : Nat) := (pool (S j)).length
  let rest (j : Nat) := (exterior (S j)).length
  let q (j : Nat) := order (j+1)-order j
  have mono (j : Nat) : order j≤order (j+1) := by
    have step := exact_growth initial colour c j
    change order (j+1)=order j+_ at step
    omega
  have pathsAt (j : Nat) (bound : j≤m-5) :=
    clean_actual_layers (by omega : 2≤m) initial colour symmetric c initialPaths
      initialDistinct initialApart initialIndependent (Nat.le_refl _) absence j (by omega)
  have cutDistinct (j : Nat) (bound : j≤m-5) : (pool (S j)).Nodup := by
    obtain ⟨distinct,apart,_,_⟩ := pathsAt j bound
    exact List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have cover (j : Nat) (bound : j≤m-5) : order j+rest j=8*m+1 := by
    have length := (exterior_partition (S j) (cutDistinct j bound)).length_eq
    simpa only [List.length_append,List.length_finRange] using length
  have stableShore (j : Nat) (bound : j≤m-5) (i : Bool) : (S j i).length≤4*m-4 := by
    obtain ⟨distinct,_,independent,_⟩ := pathsAt j bound
    exact stableCap (S j i) (distinct i) (independent i)
  have noLarge (j : Nat) (bound : j≤m-5) : order j<7*m-4 := by
    obtain ⟨_,_,independent,paths⟩ := pathsAt j bound
    exact ActualLargeCutExclusion.order_bound (by omega : 6≤m)
      (S j) (cutDistinct j bound) colour symmetric c independent paths
      (by omega) (Nat.le_refl _) absence stableCap
  have budget (j : Nat) (bound : j≤m-5) :
      (colourGraph colour symmetric c).edgeCount≤
        (S j false).length*(S j true).length+rest j+(4*m-5)*q j+outsideCap m (rest j) := by
    have actual := ActualLayerBudget.actual_stage_budget (by omega : 2≤m)
      initial colour symmetric c initialPaths initialDistinct initialApart initialIndependent
      (by omega : 6+2*j≤2*m-1) absence (4*m-4) (by omega) (stableShore j bound)
    change _≤_+_+(4*m-4-1)*q j+_ at actual
    have outside := Odd62ExteriorBound.exact_actual_exterior (by omega : 2≤m)
      (exterior (S j)) ((List.nodup_finRange _).filter _) colour symmetric c absence
    rw [show 4*m-4-1=4*m-5 by omega] at actual
    exact actual.trans (by gcongr)
  have orderSides (j : Nat) : order j=(S j false).length+(S j true).length := by
    simp only [order,pool,List.length_append]
  have bounds (j : Nat) (bound : j≤m-5) (_early : order j<profile.target) :
      profile.edgeFloor≤Odd62LayerSchedule.baseline m (order j)+(4*m-5)*q j := by
    have actual := budget j bound
    have maximum := BalancedCutProduct.product_cap (S j false).length (S j true).length
    rw [←orderSides j] at maximum
    have ext : rest j=8*m+1-order j := by have total:=cover j bound;omega
    unfold Odd62LayerSchedule.baseline
    dsimp only
    rw [←ext]
    omega
  obtain ⟨j,within,reached,small⟩ := profile.sparse_stage order initialLower mono bounds noLarge
  have bound : j≤m-5 := within.trans profile.bound_le
  obtain ⟨distinct,apart,independent,paths⟩ := pathsAt j bound
  have noDuplicate := MultipleLayerBudget.multiple_union_distinct (by omega : 2≤m) (S j)
    (exterior (S j)) ((List.nodup_finRange _).filter _) apart
    (fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2)
    colour symmetric c paths (by omega) (Nat.le_refl _) absence
  have domain := (MultipleLayerBudget.union_perm_domain (S j) (exterior (S j))
    colour c ((List.nodup_finRange _).filter _) noDuplicate).length_eq
  have stageGrowth : order (j+1)=order j+
      (multiple (S j) (exterior (S j)) colour c false++
        multiple (S j) (exterior (S j)) colour c true).length :=
    exact_growth initial colour c j
  rw [domain] at stageGrowth
  have few : (multipleDomain (S j) (exterior (S j)) colour c).length≤1 := by omega
  have shore (side : Bool) : 2*m+4≤(S j side).length := by
    by_contra! short
    let l := (S j side).length
    let r := (S j (!side)).length
    have size : order j=l+r := by cases side <;> simp [l,r,orderSides,Nat.add_comm]
    have stock : r≤4*m-4 := stableShore j bound (!side)
    have short' : l≤2*m+3 := by omega
    have roof : order j<6*m := by omega
    have target := profile.target_enough.2.1
    have other : 2*m+3≤r := by omega
    have cross := product_with_small_shore short' other
    rw [←size] at cross
    have eBudget := budget j bound
    have ep : (S j false).length*(S j true).length=l*r := by cases side <;> simp [l,r,Nat.mul_comm]
    have product : (S j false).length*(S j true).length≤(2*m+3)*(order j-(2*m+3)) :=
      ep.trans_le cross
    have room := Nat.mul_le_mul_left (4*m-5) (show q j≤1 from small)
    rw [Nat.mul_one] at room
    have ext : rest j=8*m+1-order j := by have total:=cover j bound;omega
    have eSmall := profile.small_shore_excluded reached roof
    change (2*m+3)*(order j-(2*m+3))+(8*m+1-order j)+(4*m-5)+
      outsideCap m (8*m+1-order j)<profile.edgeFloor at eSmall
    rw [←ext] at eSmall
    omega
  have reaches : 23*m/4≤order j := profile.target_enough.1.trans reached
  exact ⟨⟨S j,6+2*j,by omega,cutDistinct j bound,independent,paths,reaches,
    shore,stableShore j bound,few⟩⟩

#print axioms from_initial

end Erdos556External.C39RelaxedLayerStop
