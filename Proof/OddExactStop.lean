module
import all OddExactSchedule
import all Odd62ActualLayerStop

/-! Transport the checked stopping schedules to the actual colour graph.
The initial path data and the resulting stopping contract are shared
with the verified construction for m=62 and 63. -/
namespace Erdos556External.OddExactStop

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open ExteriorPartitionBudget SaturatedExterior OddFixedLayerGrowth188 OddFixedActualLayerStop188
open OddTightSchedule
open OddTightActualStop (optimize)
set_option maxHeartbeats 5000000
open Odd62LayerSchedule (outsideCap)
set_option autoImplicit false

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

theorem from_initial (profile : Profile) (large : 12≤profile.m)
    (space : profile.steps.length+(6*profile.m-profile.target)+1≤profile.m-6)
    (colour : Erdos556.EdgeColouring (8*profile.m+1))
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*profile.m+1) colour)
    (density : profile.edgeFloor≤(colourGraph colour symmetric c).edgeCount)
    (departure : Odd62ActualLayerStop.InitialData (m:=profile.m) colour c) : ∃ S : Stop (m:=profile.m) colour c,
        (multipleDomain S.sides (exterior S.sides) colour c).length=0 := by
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
  have minimum (j : Nat) : 1≤order j := by
    induction j with
    | zero =>
      have h : 4*m-1≤order 0 := initialLower
      omega
    | succ j ih =>exact ih.trans (mono j)
  have bounds (j : Nat) (bound : j≤m-5) (_early : order j<profile.target) :
      profile.edgeFloor≤OddTightSchedule.bound m (order j) (order (j+1)) := by
    let l := (S j false).length
    let r := (S j true).length
    have sides : order j=l+r := orderSides j
    have pos := minimum j
    have high : 1≤max l r := by omega
    have size (i : Bool) : (S j i).length≤max l r := by
      cases i
      · exact Nat.le_max_left _ _
      exact Nat.le_max_right _ _
    have actual := ActualLayerBudget.actual_stage_budget (by omega : 2≤m)
      initial colour symmetric c initialPaths initialDistinct initialApart initialIndependent
      (by omega : 6+2*j≤2*m-1) absence (max l r) high size
    have outside := Odd62ExteriorBound.exact_actual_exterior (by omega : 2≤m)
      (exterior (S j)) ((List.nodup_finRange _).filter _) colour symmetric c absence
    have rough : profile.edgeFloor≤l*r+rest j+(max l r-1)*q j+outsideCap m (rest j) :=
      density.trans (actual.trans (by gcongr))
    have op := optimize l r (q j) (by omega)
    have grow : order (j+1)=l+r+q j := by unfold q;have := mono j;omega
    have ext : rest j=8*m+1-order j := by have total:=cover j bound;omega
    have total := cover j bound
    unfold OddTightSchedule.bound
    rw [←ext,grow]
    omega
  have multiple_count (j : Nat) (bound : j≤m-5) :
      order (j+1)=order j+(multipleDomain (S j) (exterior (S j)) colour c).length := by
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
    exact stageGrowth
  have cap (j : Nat) (room : j≤m-6) : order j≤6*m := by
    have bound : j≤m-5 := by omega
    have next := noLarge (j+1) (by omega)
    have grow := multiple_count j bound
    have total := cover j bound
    obtain ⟨distinct,apart,independent,paths⟩ := pathsAt j bound
    let W := exterior (S j)
    let Z := simpleDomain (S j) W colour c
    have extDistinct : W.Nodup := (List.nodup_finRange _).filter _
    have extOutside : ∀ x∈W,x∉pool (S j) :=
      fun x hx=>((DistinctRepresentatives.mem_available _ _ _).mp hx).2
    obtain ⟨zDistinct,_,_,zOutside,zOne⟩ := simple_domain_data (by omega : 2≤m)
      (S j) W extDistinct apart extOutside colour symmetric c paths (by omega) (Nat.le_refl _) absence
    have partition := (actual_partition (S j) W colour c).length_eq
    change (Z++multipleDomain (S j) (exterior (S j)) colour c).length=rest j at partition
    rw [List.length_append] at partition
    have zStock : m+5≤Z.length := by omega
    by_contra! big
    have sides := orderSides j
    obtain ⟨i,wide⟩ : ∃ i,3*m+1≤(S j i).length := by
      by_cases high : 3*m+1≤(S j true).length
      · exact ⟨true,high⟩
      exact ⟨false,by omega⟩
    have size : order j=(S j i).length+(S j (!i)).length := by cases i <;> simp [orderSides,Nat.add_comm]
    have stable := stableShore j bound i
    have together : S j i++S j (!i) ⊆ pool (S j) := by
      intro x hx
      cases i <;> simp only [pool,Bool.not_true,Bool.not_false,List.mem_append] at hx ⊢
      · exact hx
      exact hx.symm
    exact OddSmallWitnessFrame.impossible large colour symmetric c absence
      (S j i) (S j (!i)) Z (distinct i) (distinct (!i)) zDistinct
      wide (by omega) zStock (independent i) (independent (!i)) (apart i)
      (fun w hw ha=>zOutside _ hw (together ha))
      (fun w hw x hx y hy=>zOne _ hw x (together hx) y (together hy))
  obtain ⟨j,within,reached,same⟩ := OddExactSchedule.stop profile space order initialLower mono bounds cap
  have bound : j≤m-5 := by omega
  obtain ⟨distinct,apart,independent,paths⟩ := pathsAt j bound
  have growth := multiple_count j bound
  have few : (multipleDomain (S j) (exterior (S j)) colour c).length=0 := by omega
  have small : order (j+1)-order j≤1 := by omega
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
  have reaches : sharedTarget m≤order j := profile.target_enough.1.trans reached
  have exteriorSmall : 4*rest j≤9*m+3 := by
    have mass := cover j bound
    unfold sharedTarget at reaches
    omega
  exact ⟨⟨S j,6+2*j,by omega,cutDistinct j bound,independent,paths,reaches,
    shore,stableShore j bound,by omega,exteriorSmall⟩,few⟩

#print axioms from_initial

end Erdos556External.OddExactStop
