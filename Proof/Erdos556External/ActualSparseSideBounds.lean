module
import all Erdos556External.ActualTailJFromSparse
import all Erdos556External.SparseSideNumerics

/-! Private #556, Christian Hissibini. r85 sparse-stage side bounds.
Every numeric count is recruited from the REAL stage and its complete
exterior. No edge budget, side ceiling or exterior estimate is supplied.
Candidate until conformance, fresh replay and native admission.
-/
namespace Erdos556External.ActualSparseSideBounds
open RamseyC9 Erdos556 BipartiteLayerTransport ActualBipartiteLayers
set_option autoImplicit false

private theorem pairs_bound {N : Nat} (G : Graph N) (xs : List (Fin N)) :
    G.edgeCountIn xs≤Nat.choose xs.length 2 := by
  classical
  induction xs with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have degree : G.degreeIn xs x≤xs.length := List.countP_le_length
    have step : Nat.choose (xs.length+1) 2=Nat.choose xs.length 2+xs.length := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_comm]
    simp only [Graph.edgeCountIn,List.length_cons,step]
    omega

private theorem choose_two_identity (r : Nat) :
    2*(Nat.choose r 2 : Int)=(r : Int)*((r : Int)-1) := by
  by_cases zero : r=0
  · simp [zero]
  · have positive : 1≤r := by omega
    have raw : 2*Nat.choose r 2=r*(r-1) := by
      have h := (Nat.add_one_mul_choose_eq (r-1) 1).symm
      have pred : r-1+1=r := by omega
      simpa only [Nat.choose_one_right,pred,Nat.mul_comm] using h
    have lifted := congrArg (fun n : Nat => (n : Int)) raw
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub positive,Nat.cast_one] using lifted

theorem at_actual_sparse_stage {m j : Nat} (tail : 1499≤m)
    (initial : Bool → List (Fin (8*m+1)))
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (initialPaths : ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1))
    (initialDistinct : ∀ i,(initial i).Nodup)
    (initialApart : ∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y)
    (initialIndependent : ∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4)
    (dominant : CoreBudgetTail.dominantFloor m≤(colourGraph colour symmetric blue).edgeCount)
    (budget : j≤TailLayerLengths.sourceSteps m)
    (large : 147*m<25*(pool (stage initial colour blue j)).length)
    (sparse : (pool (stage initial colour blue (j+1))).length-
      (pool (stage initial colour blue j)).length≤1) :
    ∀ side : Bool,23*m<10*(stage initial colour blue j side).length := by
  have room : 6+2*j≤2*m-4 := by unfold TailLayerLengths.sourceSteps at budget;omega
  obtain ⟨distinct,apart,independent,_⟩ := clean_actual_layers (by omega) initial colour symmetric blue
    initialPaths initialDistinct initialApart initialIndependent (by omega) cycleFree j (by omega)
  let sides := stage initial colour blue j
  let ext := exterior sides
  let t := (pool sides).length
  let z := ext.length
  let q := (pool (stage initial colour blue (j+1))).length-t
  let e := (colourGraph colour symmetric blue).edgeCount
  have sideCap : ∀ i,(sides i).length≤4*m-4 := fun i => stableCap _ (distinct i) (independent i)
  have cutDistinct : (pool sides).Nodup := List.nodup_append.mpr ⟨distinct false,distinct true,apart false⟩
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have partition : t+z=8*m+1 := by
    have counted := (exterior_partition sides cutDistinct).length_eq
    simpa only [List.length_append,List.length_finRange] using counted
  have count := ActualLayerBudget.actual_stage_budget (by omega) initial colour symmetric blue initialPaths
    initialDistinct initialApart initialIndependent (by omega) cycleFree (4*m-4) (by omega) sideCap
  have countNormal : e≤(sides false).length*(sides true).length+z+(4*m-5)*q+
      (colourGraph colour symmetric blue).edgeCountIn ext := by
    change e≤(sides false).length*(sides true).length+z+(4*m-4-1)*q+
      (colourGraph colour symmetric blue).edgeCountIn ext at count
    rwa [show 4*m-4-1=4*m-5 by omega] at count
  have qSmall : q≤1 := sparse
  have qCap : (4*m-5)*q≤4*m-5 := by
    simpa using Nat.mul_le_mul_left (4*m-5) qSmall
  have dense : 32*(m*m)+4*m≤3*e := by
    unfold CoreBudgetTail.dominantFloor at dominant
    change (32*m*m+4*m+2)/3≤e at dominant
    rw [Nat.mul_assoc 32 m m] at dominant
    omega
  have largeT : 147*m<25*t := large
  intro side
  apply Nat.lt_of_not_ge
  intro small
  let a := (sides side).length
  let b := (sides (!side)).length
  have sidesTotal : a+b=t := by
    cases side <;> simp only [a,b,t,pool,Bool.not_false,Bool.not_true,List.length_append,Nat.add_comm]
  have product : (sides false).length*(sides true).length=a*b := by
    cases side <;> simp only [a,b,Bool.not_false,Bool.not_true,Nat.mul_comm]
  rw [product] at countNormal
  have smallA : 10*a≤23*m := small
  have opposite : b≤4*m-4 := sideCap (!side)
  have liftedTotal : (a : Int)+(b : Int)=(t : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) sidesTotal
    simpa only [Nat.cast_add] using h
  have liftedPartition : (t : Int)+(z : Int)=8*(m : Int)+1 := by
    have h := congrArg (fun n : Nat => (n : Int)) partition
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have liftedLarge : 147*(m : Int)<25*(t : Int) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.ofNat_lt.mpr largeT
  have liftedSmall : 10*(a : Int)≤23*(m : Int) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.ofNat_le.mpr smallA
  have liftedDense : 32*((m : Int)*(m : Int))+4*(m : Int)≤3*(e : Int) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using Int.ofNat_le.mpr dense
  have liftedTail : (1499 : Int)≤(m : Int) := Int.ofNat_le.mpr tail
  by_cases lowExterior : 2*m≤z
  · have exteriorBound := ExteriorStrictQuarter.source_exterior_bound (by omega) ext extDistinct
      lowExterior (by change z≤4*m;omega) colour symmetric blue cycleFree
    change (colourGraph colour symmetric blue).edgeCountIn ext≤
      Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2 at exteriorBound
    have realBudget : e≤a*b+z+(4*m-5)+Nat.choose (2*m) 2+Nat.choose (z-2*m+1) 2 := by omega
    have liftedBudget : (e : Int)≤(a : Int)*(b : Int)+(z : Int)+(4*(m : Int)-5)+
        (Nat.choose (2*m) 2 : Int)+(Nat.choose (z-2*m+1) 2 : Int) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 5≤4*m by omega)]
        using Int.ofNat_le.mpr realBudget
    have liftedShort : (t : Int)≤6*(m : Int)+1 := by
      have short : t≤6*m+1 := by omega
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using Int.ofNat_le.mpr short
    have complete : 2*(Nat.choose (2*m) 2 : Int)=(2*(m : Int))*(2*(m : Int)-1) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using choose_two_identity (2*m)
    have position : ((z-2*m+1 : Nat) : Int)=(z : Int)-2*(m : Int)+1 := by
      simp only [Nat.cast_add,Nat.cast_sub lowExterior,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have residual : 2*(Nat.choose (z-2*m+1) 2 : Int)=
        ((z : Int)-2*(m : Int)+1)*((z : Int)-2*(m : Int)) := by
      have h := choose_two_identity (z-2*m+1)
      rw [position] at h
      rw [show (z : Int)-2*(m : Int)+1-1=(z : Int)-2*(m : Int) by omega] at h
      exact h
    exact SparseSideNumerics.low_exterior_impossible (m : Int) a b t z e
      (Nat.choose (2*m) 2) (Nat.choose (z-2*m+1) 2) liftedTail liftedTotal liftedPartition
      liftedLarge liftedShort liftedSmall complete residual liftedDense liftedBudget
  · have exteriorBound := pairs_bound (colourGraph colour symmetric blue) ext
    change (colourGraph colour symmetric blue).edgeCountIn ext≤Nat.choose z 2 at exteriorBound
    have realBudget : e≤a*b+z+(4*m-5)+Nat.choose z 2 := by omega
    have liftedBudget : (e : Int)≤(a : Int)*(b : Int)+(z : Int)+(4*(m : Int)-5)+
        (Nat.choose z 2 : Int) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 5≤4*m by omega)]
        using Int.ofNat_le.mpr realBudget
    have liftedLong : 6*(m : Int)+1≤(t : Int) := by
      have long : 6*m+1≤t := by omega
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using Int.ofNat_le.mpr long
    have liftedOpposite : (b : Int)≤4*(m : Int)-4 := by
      simpa only [Nat.cast_sub (show 4≤4*m by omega),Nat.cast_mul,Nat.cast_ofNat]
        using Int.ofNat_le.mpr opposite
    exact SparseSideNumerics.high_exterior_impossible (m : Int) a b t z e (Nat.choose z 2)
      liftedTail liftedTotal liftedPartition liftedLong liftedSmall liftedOpposite
      (choose_two_identity z) liftedDense liftedBudget

#check at_actual_sparse_stage
#print axioms at_actual_sparse_stage
end Erdos556External.ActualSparseSideBounds
