module
import all Erdos556External.OddSmallSideBudget188

/-! Christian Hissibini, private. A common sufficient growth profile for
both dense colours. Twelve vertices per layer up to floor(57m/10),
then at least one vertex per layer until floor(23m/4)+1. -/
namespace Erdos556External.OddFixedLayerGrowth188

open OddCutBudgetArithmetic188
set_option autoImplicit false

def medium (m : Nat) : Nat := (21*m^2-3*m+1)/2

def firstTarget (m : Nat) : Nat := 57*m/10

def sharedTarget (m : Nat) : Nat := 23*m/4+1

def baseline (m t p : Nat) : Nat := t^2/4+p+outsideEdges m (p-2*m)

private theorem quadruple {m t p : Nat} (large : 87≤m) (cover : t+p=8*m+1)
    (pLower : 2*m≤p) :
    4*(baseline m t p : Int)≤
      3*(t : Int)^2-(24*(m : Int)+10)*(t : Int)+80*(m : Int)^2+64*(m : Int)+8 := by
  let M : Int := m
  let T : Int := t
  let P : Int := p
  let A : Int := (p-2*m : Nat)
  let a := p-2*m
  let h := (2*m)*(2*m-1)
  let q := a*(a+1)
  have relation : P=8*M+1-T := by dsimp only [P,M,T]; omega
  have exterior : A=P-2*M := by dsimp only [A,P,M]; omega
  have hCast : (h : Int)=2*M*(2*M-1) := by
    have sub : ((2*m-1 : Nat) : Int)=2*M-1 := by dsimp only [M]; omega
    simp only [h,Int.natCast_mul,Nat.cast_ofNat,sub,M]
  have qCast : (q : Int)=A*(A+1) := by simp only [q,a,A,Int.natCast_mul,Int.natCast_add,Nat.cast_one]
  have first : 4*((t^2/4 : Nat) : Int)≤T^2 := by
    have rounded : 4*(t^2/4)≤t^2 := by omega
    dsimp only [T]
    exact_mod_cast rounded
  have second : 2*(↑(h/2) : Int)≤2*M*(2*M-1) := by rw [←hCast]; omega
  have third : 2*(↑(q/2) : Int)≤A*(A+1) := by rw [←qCast]; omega
  have expanded : (baseline m t p : Int)=
      ((t^2/4 : Nat) : Int)+P+(↑(h/2) : Int)+(↑(q/2) : Int) := by
    simp only [baseline,outsideEdges,h,q,a,P,Int.natCast_add] <;> ring
  rw [expanded]
  change _≤3*T^2-(24*M+10)*T+80*M^2+64*M+8
  rw [exterior,relation] at third
  rw [relation]
  nlinarith only [first, second, third]

private theorem edge_floor {m e : Nat} (large : 87≤m) (density : medium m≤e) :
    21*(m : Int)^2-3*(m : Int)≤2*(e : Int) := by
  unfold medium at density
  have square : m≤m^2 := by
    have mul := Nat.mul_le_mul_left m (show 1≤m by omega)
    simpa only [pow_two,Nat.mul_one] using mul
  have supported : 3*m≤21*m^2 := by omega
  have floorNatural : 21*m^2-3*m≤2*e := by omega
  have lifted := Int.ofNat_le.mpr floorNatural
  simpa only [Nat.cast_sub supported,Int.natCast_pow,Int.natCast_mul,Nat.cast_ofNat] using lifted

private theorem allowed_quantum {m t p q e : Nat} (large : 87≤m) (cover : t+p=8*m+1)
    (pLower : 2*m≤p) (density : medium m≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) :
    42*(m : Int)^2-6*(m : Int)≤
      3*(t : Int)^2-(24*(m : Int)+10)*(t : Int)+80*(m : Int)^2+64*(m : Int)+8+
        4*(4*(m : Int)-5)*(q : Int) := by
  have floor := edge_floor large density
  have top := quadruple large cover pLower
  have casted := Int.ofNat_le.mpr budget
  simp only [Int.natCast_add,Int.natCast_mul,Nat.cast_sub (show 5≤4*m by omega),
    Nat.cast_ofNat] at casted
  nlinarith only [floor, top, casted]

theorem grow_twelve {m t p q e : Nat} (large : 184≤m) (cover : t+p=8*m+1)
    (initial : 4*m+1≤t) (phase : t<firstTarget m) (density : medium m≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) : 12≤q := by
  by_contra! low
  unfold firstTarget at phase
  have allowed := allowed_quantum (by omega : 87≤m) cover (by omega : 2*m≤p) density budget
  let M : Int := m
  let T : Int := t
  have f : 0≤57*M-10*T := by dsimp only [M,T]; omega
  have g : 0≤3*(57*M+10*T)-10*(24*M+10) := by dsimp only [M,T]; omega
  have convex := mul_nonneg f g
  have gap := mul_nonneg (show 0≤M by dsimp only [M]; omega)
    (show 0≤133*M-18900 by dsimp only [M]; omega)
  have small := mul_nonneg (show 0≤4*M-5 by dsimp only [M]; omega)
    (show 0≤11-(q : Int) by omega)
  change 42*M^2-6*M≤3*T^2-(24*M+10)*T+80*M^2+64*M+8+
    4*(4*M-5)*(q : Int) at allowed
  nlinarith only [allowed, convex, gap, small]

theorem grow_one {m t p q e : Nat} (large : 87≤m) (cover : t+p=8*m+1)
    (initial : 4*m+1≤t) (phase : t<sharedTarget m) (density : medium m≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) : 1≤q := by
  by_contra! low
  have zero : q=0 := by omega
  subst q
  unfold sharedTarget at phase
  have allowed := allowed_quantum (q := 0) large cover (by omega : 2*m≤p) density budget
  let M : Int := m
  let T : Int := t
  have f : 0≤23*M-4*T := by dsimp only [M,T]; omega
  have g : 0≤3*(23*M+4*T)-4*(24*M+10) := by dsimp only [M,T]; omega
  have convex := mul_nonneg f g
  have gap := mul_nonneg (show 0≤M-1 by dsimp only [M]; omega)
    (show 0≤13*M-200 by dsimp only [M]; omega)
  have linear : 328<13*M := by dsimp only [M]; omega
  change 42*M^2-6*M≤3*T^2-(24*M+10)*T+80*M^2+64*M+8+4*(4*M-5)*0 at allowed
  nlinarith only [allowed, convex, gap, linear]

#print axioms grow_twelve
#print axioms grow_one

end Erdos556External.OddFixedLayerGrowth188
