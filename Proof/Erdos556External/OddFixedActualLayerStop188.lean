module
import all Erdos556External.OddFixedLayerStop188
import all Erdos556External.ActualLayerBudget
import all Erdos556External.ActualLargeCutWithoutUpper
import all Erdos556External.BalancedCutProduct
import all Erdos556External.VariableInitialPaths
import all Erdos556External.ExteriorStrictQuarter
import all Erdos556External.UniformOddTail

/-! Christian Hissibini, private. Follow the true bipartite layers of one
prescribed colour using the common profile from both density thresholds.
This proves the actual stopping contract after a bipartite departure. -/
namespace Erdos556External.OddFixedActualLayerStop188

open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open ExteriorPartitionBudget SaturatedExterior OddFixedLayerGrowth188
set_option autoImplicit false

structure Stop {m : Nat} (colour : Erdos556.EdgeColouring (8*m+1)) (c : Fin 3) where
  sides : Bool → List (Fin (8*m+1))
  lower : Nat
  room : lower≤2*m-4
  distinct : (pool sides).Nodup
  independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y → colour x y≠c
  paths : ExactPaths (fun x y => colour x y=c) sides lower (2*m-1)
  enough : sharedTarget m≤(pool sides).length
  shoreLower : ∀ i,2*m+4≤(sides i).length
  shoreUpper : ∀ i,(sides i).length≤4*m-4
  few : (multipleDomain sides (exterior sides) colour c).length≤1
  smallRest : 4*(exterior sides).length≤9*m+3

private theorem outside_count {m : Nat} (two : 2≤m)
    (xs : List (Fin (8*m+1))) (distinct : xs.Nodup)
    (lower : 2*m≤xs.length) (upper : xs.length≤4*m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y, colour x y=colour y x)
    (c : Fin 3) (absence : ¬ MonochromaticCycle (2*m+1) colour) :
    (colourGraph colour symmetric c).edgeCountIn xs≤
      OddCutBudgetArithmetic188.outsideEdges m (xs.length-2*m) := by
  have actual := ExteriorStrictQuarter.source_exterior_bound two xs distinct lower upper
    colour symmetric c absence
  have first := InitialHereditaryCore.choose_twice (2*m)
  have last := InitialHereditaryCore.choose_twice (xs.length-2*m+1)
  rw [show xs.length-2*m+1-1=xs.length-2*m by omega,
    Nat.mul_comm (xs.length-2*m+1) (xs.length-2*m)] at last
  unfold OddCutBudgetArithmetic188.outsideEdges
  omega

theorem from_initial_profile {m phaseOneAmount : Nat} (large : 87≤m)
    (growFirst : ∀ {t p q e : Nat}, t+p=8*m+1 → 4*m+1≤t → t<firstTarget m →
      medium m≤e → e≤baseline m t p+(4*m-5)*q → phaseOneAmount≤q)
    (stopAt : ∀ order : Nat → Nat, Monotone order → 4*m+1≤order 0 →
      (∀ j,j≤m-5 → order j<firstTarget m → order j+phaseOneAmount≤order (j+1)) →
      (∀ j,j≤m-5 → order j<sharedTarget m → order j+1≤order (j+1)) →
      (∀ j,j≤m-5 → order j<7*m-4) →
      ∃ j,j≤m-5 ∧ sharedTarget m≤order j ∧ order (j+1)-order j≤1)
    (colour : Erdos556.EdgeColouring (8*m+1))
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : medium m≤(colourGraph colour symmetric c).edgeCount)
    (departure : VariableInitialPaths.InitialData (m:=m) colour c) :
    Nonempty (Stop colour c) := by
  classical
  obtain ⟨initial,initialPaths,initialDistinct,initialApart,initialIndependent,initialLower⟩ := departure
  obtain ⟨d,e,de,dc,ec⟩ := UniformOddTail.palette c
  have stableCap := ActualOddStableCap.stable_cap (by omega : 10≤m) (Nat.le_refl (8*m+1))
    colour symmetric c d e dc.symm ec.symm de absence
  let S := stage initial colour c
  let order (j : Nat) := (pool (S j)).length
  let rest (j : Nat) := (exterior (S j)).length
  let q (j : Nat) := order (j+1)-order j
  have mono : Monotone order := by
    apply monotone_nat_of_le_succ
    intro j
    have step := exact_growth initial colour c j
    change order (j+1)=order j+_ at step
    omega
  have start : 4*m+1≤order 0 := initialLower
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
  have restBounds (j : Nat) (bound : j≤m-5) :
      (colourGraph colour symmetric c).edgeCount≤
        (S j false).length*(S j true).length+rest j+(4*m-5)*q j+
        (colourGraph colour symmetric c).edgeCountIn (exterior (S j)) := by
    have actual := ActualLayerBudget.actual_stage_budget (by omega : 2≤m)
      initial colour symmetric c initialPaths initialDistinct initialApart initialIndependent
      (by omega : 6+2*j≤2*m-1) absence (4*m-4) (by omega) (stableShore j bound)
    simpa only [show 4*m-4-1=4*m-5 by omega] using actual
  have exteriorCap (j : Nat) (bound : j≤m-5) (lower : 2*m≤rest j) :
      (colourGraph colour symmetric c).edgeCountIn (exterior (S j))≤
        OddCutBudgetArithmetic188.outsideEdges m (rest j-2*m) := by
    have current := start.trans (mono (Nat.zero_le j))
    have whole := cover j bound
    exact outside_count (by omega : 2≤m) (exterior (S j))
      ((List.nodup_finRange _).filter _) lower (by change rest j≤4*m; omega) colour symmetric c absence
  have baselineBudget (j : Nat) (bound : j≤m-5) (early : order j<sharedTarget m) :
      (colourGraph colour symmetric c).edgeCount≤baseline m (order j) (rest j)+(4*m-5)*q j := by
    have whole := cover j bound
    have enoughRest : 2*m≤rest j := by unfold sharedTarget at early; omega
    have ext := exteriorCap j bound enoughRest
    have both := restBounds j bound
    have sizes : order j=(S j false).length+(S j true).length := by simp only [order,pool,List.length_append]
    have largest := BalancedCutProduct.product_cap (S j false).length (S j true).length
    rw [←sizes,←pow_two] at largest
    unfold baseline
    omega
  have phase1 (j : Nat) (bound : j≤m-5) (early : order j<firstTarget m) :
      order j+phaseOneAmount≤order (j+1) := by
    have earlier : order j<sharedTarget m := by unfold firstTarget sharedTarget at *; omega
    have grow := growFirst (cover j bound) (start.trans (mono (Nat.zero_le j)))
      early density (baselineBudget j bound earlier)
    change phaseOneAmount≤order (j+1)-order j at grow
    have increasing : order j≤order (j+1) := mono (by omega : j≤j+1)
    omega
  have phase2 (j : Nat) (bound : j≤m-5) (early : order j<sharedTarget m) :
      order j+1≤order (j+1) := by
    have grow := grow_one large (cover j bound) (start.trans (mono (Nat.zero_le j)))
      early density (baselineBudget j bound early)
    change 1≤order (j+1)-order j at grow
    omega
  obtain ⟨j,bound,reached,small⟩ := stopAt order mono
    start phase1 phase2 noLarge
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
  have sizes : order j=(S j false).length+(S j true).length := by simp only [order,pool,List.length_append]
  have orderBig : 4*m+6≤order j := by unfold sharedTarget at reached; omega
  have shoreLower : ∀ i,2*m+4≤(S j i).length := by
    have left := stableShore j bound false
    have right := stableShore j bound true
    have total := cover j bound
    by_cases extLong : 2*m≤rest j
    · have graph := restBounds j bound
      have restCap := exteriorCap j bound extLong
      have adds := Nat.mul_le_mul_left (4*m-5) small
      change (4*m-5)*q j≤(4*m-5)*1 at adds
      simp only [Nat.mul_one] at adds
      have budget : (colourGraph colour symmetric c).edgeCount≤
          (S j false).length*(S j true).length+rest j+(4*m-5)+
          OddCutBudgetArithmetic188.outsideEdges m (rest j-2*m) := by omega
      obtain ⟨l,r⟩ := OddSmallSideBudget188.both_shores large (by omega) (by omega)
        left right density budget
      intro i; cases i
      · exact l
      · exact r
    intro i; cases i <;> omega
  exact ⟨⟨S j,6+2*j,by omega,cutDistinct j bound,independent,paths,reached,shoreLower,
    stableShore j bound,few,OddFixedLayerStop188.exterior_margin large reached (cover j bound)⟩⟩

theorem from_initial {m : Nat} (large : 184≤m) (colour : Erdos556.EdgeColouring (8*m+1))
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : medium m≤(colourGraph colour symmetric c).edgeCount)
    (departure : VariableInitialPaths.InitialData (m:=m) colour c) :
    Nonempty (Stop colour c) :=
  from_initial_profile (phaseOneAmount := 12) (by omega) (grow_twelve large)
    (OddFixedLayerStop188.saturation large) colour symmetric c absence density departure

#print axioms from_initial_profile
#print axioms from_initial

end Erdos556External.OddFixedActualLayerStop188
