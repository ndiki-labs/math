module
import all Erdos556External.UniformOddTail
import all Erdos556External.CoupledLayerLengths798

/-! Private #556, Christian Hissibini. Exact numeric consumers for the
REAL sparse-stage small-side contradiction in r85. These are supports,
not an independent scientific progress unit. Graph recruitment/fidelity
must supply every count before the final graph lemma can be admitted.+-/
namespace Erdos556External.CoupledSideBounds798
set_option autoImplicit false

theorem small_product (M A B T : Int) (total : A+B=T)
    (small : 10*A≤23*M) (above : 46*M≤10*T) :
    100*(A*B)≤230*M*T-529*(M*M) := by
  have nonnegative : 0≤(23*M-10*A)*(10*T-23*M-10*A) :=
    mul_nonneg (by omega) (by omega)
  have identity : (23*M-10*A)*(10*T-23*M-10*A)=
      230*M*T-529*(M*M)-100*(A*B) := by rw [←total];ring
  rw [identity] at nonnegative
  omega

theorem low_exterior_impossible (M A B T Z E C2 CD : Int)
    (tail : 798≤M) (total : A+B=T) (partition : T+Z=8*M+1)
    (large : 147*M<25*T) (short : T≤6*M+1) (small : 10*A≤23*M)
    (complete : 2*C2=(2*M)*(2*M-1))
    (residual : 2*CD=(Z-2*M+1)*(Z-2*M))
    (dense : 32*(M*M)+4*M≤3*E)
    (budget : E≤A*B+Z+(4*M-5)+C2+CD) : False := by
  have product := small_product M A B T total small (by omega)
  have multiply := mul_le_mul_of_nonneg_left short (show 0≤230*M by omega)
  have capProduct : 100*(A*B)≤851*(M*M)+230*M := by
    have identity : 230*M*(6*M+1)-529*(M*M)=851*(M*M)+230*M := by ring
    omega
  have zLower : 2*M≤Z := by omega
  have zUpper : 25*Z≤53*M+25 := by omega
  let D := Z-2*M+1
  have dPositive : 1≤D := by dsimp only [D];omega
  have dUpper : 25*D≤3*M+50 := by dsimp only [D];omega
  have predUpper : 25*(D-1)≤3*M+25 := by omega
  have productUpper := mul_le_mul dUpper predUpper
    (show 0≤25*(D-1) by omega) (show 0≤3*M+50 by omega)
  have relation : 2*CD=D*(D-1) := by
    dsimp only [D]
    rw [show Z-2*M+1-1=Z-2*M by omega]
    exact residual
  have capChoose : 1250*CD≤(3*M+50)*(3*M+25) := by
    calc
      1250*CD = 625*(2*CD) := by ring
      _ = 625*(D*(D-1)) := by rw [relation]
      _ = (25*D)*(25*(D-1)) := by ring
      _ ≤ _ := productUpper
  have c2Scale : 2500*C2=5000*(M*M)-2500*M := by
    calc
      _ = 1250*(2*C2) := by ring
      _ = 1250*((2*M)*(2*M-1)) := by rw [complete]
      _ = _ := by ring
  have aScale := mul_le_mul_of_nonneg_left capProduct (show (0 : Int)≤25 by decide)
  have zScale := mul_le_mul_of_nonneg_left zUpper (show (0 : Int)≤100 by decide)
  have dScale := mul_le_mul_of_nonneg_left capChoose (show (0 : Int)≤2 by decide)
  have eScale := mul_le_mul_of_nonneg_left budget (show (0 : Int)≤2500 by decide)
  have cap : 2500*E≤26293*(M*M)+19000*M-7500 := by
    ring_nf at aScale zScale dScale eScale c2Scale ⊢
    omega
  have capScale := mul_le_mul_of_nonneg_left cap (show (0 : Int)≤3 by decide)
  have denseScale := mul_le_mul_of_nonneg_left dense (show (0 : Int)≤2500 by decide)
  have positive : 0≤(1121*M-47000)*M := mul_nonneg (by omega) (by omega)
  ring_nf at capScale denseScale positive
  omega

theorem high_exterior_impossible (M A B T Z E CZ : Int)
    (tail : 798≤M) (total : A+B=T) (partition : T+Z=8*M+1)
    (long : 6*M+1≤T) (small : 10*A≤23*M) (opposite : B≤4*M-4)
    (complete : 2*CZ=Z*(Z-1))
    (dense : 32*(M*M)+4*M≤3*E)
    (budget : E≤A*B+Z+(4*M-5)+CZ) : False := by
  have product := small_product M A B T total small (by omega)
  have zUpper : Z≤2*M := by omega
  have tUpper : 10*T≤63*M-40 := by omega
  let D := 63*M-40-10*T
  let K := 29*M-10*Z-60
  have nonnegative : 0≤D*K := mul_nonneg (by dsimp only [D];omega) (by dsimp only [K];omega)
  have zEq : Z=8*M+1-T := by omega
  have identity : D*K=(2129*(M*M)+830*M+2000)-
      (460*M*T-1058*(M*M)+100*(Z*(Z+1))+800*M-1000) := by
    dsimp only [D,K]
    rw [zEq]
    ring
  rw [identity] at nonnegative
  have cScale : 200*CZ=100*(Z*(Z-1)) := by
    calc
      _ = 100*(2*CZ) := by ring
      _ = _ := by rw [complete]
  have pScale := mul_le_mul_of_nonneg_left product (show (0 : Int)≤2 by decide)
  have eScale := mul_le_mul_of_nonneg_left budget (show (0 : Int)≤200 by decide)
  have cap : 200*E≤2129*(M*M)+830*M+2000 := by
    ring_nf at nonnegative cScale pScale eScale ⊢
    omega
  have capScale := mul_le_mul_of_nonneg_left cap (show (0 : Int)≤3 by decide)
  have denseScale := mul_le_mul_of_nonneg_left dense (show (0 : Int)≤200 by decide)
  have positive : 0≤(13*M-1700)*M := mul_nonneg (by omega) (by omega)
  ring_nf at capScale denseScale positive
  omega

#check low_exterior_impossible
#check high_exterior_impossible
end Erdos556External.CoupledSideBounds798

namespace Erdos556External.CoupledSideBounds798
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

theorem at_actual_sparse_stage {m j : Nat} (tail : 798≤m)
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
    (budget : j≤CoupledLayerLengths798.sourceSteps m)
    (large : 147*m<25*(pool (stage initial colour blue j)).length)
    (sparse : (pool (stage initial colour blue (j+1))).length-
      (pool (stage initial colour blue j)).length≤1) :
    ∀ side : Bool,23*m<10*(stage initial colour blue j side).length := by
  have room : 6+2*j≤2*m-4 := by unfold CoupledLayerLengths798.sourceSteps at budget;omega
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
  have liftedTail : (798 : Int)≤(m : Int) := Int.ofNat_le.mpr tail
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
    exact CoupledSideBounds798.low_exterior_impossible (m : Int) a b t z e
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
    exact CoupledSideBounds798.high_exterior_impossible (m : Int) a b t z e (Nat.choose z 2)
      liftedTail liftedTotal liftedPartition liftedLong liftedSmall liftedOpposite
      (choose_two_identity z) liftedDense liftedBudget

#check at_actual_sparse_stage
#print axioms at_actual_sparse_stage
end Erdos556External.CoupledSideBounds798
