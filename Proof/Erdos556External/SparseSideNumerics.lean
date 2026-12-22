module
import all Erdos556External.TailLayerGrowth

/-! Private #556, Christian Hissibini. Exact numeric consumers for the
REAL sparse-stage small-side contradiction in r85. These are supports,
not an independent scientific progress unit. Graph recruitment/fidelity
must supply every count before the final graph lemma can be admitted.+-/
namespace Erdos556External.SparseSideNumerics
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
    (tail : 1499≤M) (total : A+B=T) (partition : T+Z=8*M+1)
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
    (tail : 1499≤M) (total : A+B=T) (partition : T+Z=8*M+1)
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
  have positive : 0≤(13*M-1695)*M := mul_nonneg (by omega) (by omega)
  ring_nf at capScale denseScale positive
  omega

#check low_exterior_impossible
#check high_exterior_impossible
end Erdos556External.SparseSideNumerics
