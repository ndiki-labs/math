module
public meta import Lean.PrivateName
import all Erdos556External.OddFixedLayerStop188
import Lean

/-! Christian Hissibini, private. Specialization to the initial variable-ramp range. -/
namespace Erdos556External.Odd67LayerProfile

open Erdos556 OddCutBudgetArithmetic188 OddFixedLayerGrowth188
set_option autoImplicit false

macro "lowerHeadLayerFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddFixedLayerStop188 name.getId))

private theorem quadruple {m t p : Nat} (large : 67≤m) (cover : t+p=8*m+1)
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

private theorem edge_floor {m e gain : Nat} (large : 67≤m) (density : medium m+gain≤e) :
    21*(m : Int)^2-3*(m : Int)+2*(gain : Int)≤2*(e : Int) := by
  unfold medium at density
  have square : m≤m^2 := by
    have mul := Nat.mul_le_mul_left m (show 1≤m by omega)
    simpa only [pow_two,Nat.mul_one] using mul
  have supported : 3*m≤21*m^2 := by omega
  have floorNatural : 21*m^2-3*m+2*gain≤2*e := by omega
  have lifted := Int.ofNat_le.mpr floorNatural
  simpa only [Int.natCast_add,Nat.cast_sub supported,Int.natCast_pow,Int.natCast_mul,Nat.cast_ofNat] using lifted

private theorem allowed_quantum {m t p q e gain : Nat} (large : 67≤m) (cover : t+p=8*m+1)
    (pLower : 2*m≤p) (density : medium m+gain≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) :
    42*(m : Int)^2-6*(m : Int)+4*(gain : Int)≤
      3*(t : Int)^2-(24*(m : Int)+10)*(t : Int)+80*(m : Int)^2+64*(m : Int)+8+
        4*(4*(m : Int)-5)*(q : Int) := by
  have floor := edge_floor large density
  have top := quadruple large cover pLower
  have casted := Int.ofNat_le.mpr budget
  simp only [Int.natCast_add,Int.natCast_mul,Nat.cast_sub (show 5≤4*m by omega),
    Nat.cast_ofNat] at casted
  nlinarith only [floor, top, casted]

theorem grow_one {m t p q e : Nat} (large : 67≤m) (cover : t+p=8*m+1)
    (initial : 4*m+1≤t) (phase : t<sharedTarget m) (density : medium m≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) : 1≤q := by
  by_contra! low
  have zero : q=0 := by omega
  subst q
  unfold sharedTarget at phase
  have allowed := allowed_quantum (q := 0) (gain := 0) large cover (by omega : 2*m≤p) (by omega) budget
  let M : Int := m
  let T : Int := t
  have f : 0≤23*M-4*T := by dsimp only [M,T]; omega
  have g : 0≤3*(23*M+4*T)-4*(24*M+10) := by dsimp only [M,T]; omega
  have convex := mul_nonneg f g
  have gap := mul_nonneg (show 0≤M-1 by dsimp only [M]; omega)
    (show 0≤13*M-200 by dsimp only [M]; omega)
  have linear : 328<13*M := by dsimp only [M]; omega
  simp only [Nat.cast_zero,Int.mul_zero,Int.add_zero] at allowed
  change 42*M^2-6*M≤3*T^2-(24*M+10)*T+80*M^2+64*M+8 at allowed
  nlinarith only [allowed, convex, gap, linear]

private def stageUpper (m : Nat) : Nat := firstTarget m-1

/-- Check the stronger convex endpoint using the exact last order
strictly below the first target. -/
private theorem endpoint {m : Nat} (lower : 67≤m) (upper : m≤69) :
    let M : Int := m
    let U : Int := stageUpper m
    3*U^2-(24*M+10)*U+80*M^2+64*M+8+4*(4*M-5)*6<42*M^2-6*M+400 := by
  have cases : m=67 ∨ m=68 ∨ m=69 := by omega
  rcases cases with rfl | rfl | rfl <;> decide +kernel

theorem grow_seven {m t p q e : Nat} (large : 67≤m) (upper : m≤69) (cover : t+p=8*m+1)
    (initial : 4*m+1≤t) (phase : t<firstTarget m) (density : medium m+100≤e)
    (budget : e≤baseline m t p+(4*m-5)*q) : 7≤q := by
  by_contra! low
  have allowed := allowed_quantum large cover (by unfold firstTarget at phase;omega : 2*m≤p) density budget
  have atEnd := endpoint large upper
  let M : Int := m
  let T : Int := t
  let U : Int := stageUpper m
  change 3*U^2-(24*M+10)*U+80*M^2+64*M+8+4*(4*M-5)*6<42*M^2-6*M+400 at atEnd
  have spare : 0≤U-T := by
    have n : t≤stageUpper m := by unfold stageUpper;omega
    dsimp only [U,T]
    omega
  have slope : 0≤3*(U+T)-(24*M+10) := by
    unfold U T M stageUpper firstTarget
    omega
  have convex := mul_nonneg spare slope
  have less := mul_nonneg (show 0≤4*M-5 by dsimp only [M];omega)
    (show 0≤6-(q : Int) by omega)
  change 42*M^2-6*M+400≤3*T^2-(24*M+10)*T+80*M^2+64*M+8+
    4*(4*M-5)*(q : Int) at allowed
  nlinarith only [allowed,atEnd,convex,less]

theorem saturation {m : Nat} (large : 67≤m) (order : Nat → Nat)
    (mono : Monotone order) (initial : 4*m+1≤order 0)
    (first : ∀ j, j≤m-5 → order j<firstTarget m → order j+7≤order (j+1))
    (shared : ∀ j, j≤m-5 → order j<sharedTarget m → order j+1≤order (j+1))
    (noLarge : ∀ j, j≤m-5 → order j<7*m-4) :
    ∃ j, j≤m-5 ∧ sharedTarget m≤order j ∧ order (j+1)-order j≤1 := by
  let a := (firstTarget m-(4*m+1)+6)/7
  let b := sharedTarget m-firstTarget m
  let c := (7*m-4-sharedTarget m+1)/2
  have layers : a+b+c≤m-5 := by dsimp only [a,b,c,firstTarget,sharedTarget];omega
  have firstRoom : firstTarget m≤order 0+7*a := by dsimp only [a,firstTarget];omega
  have firstHit : firstTarget m≤order a := by
    have result := (lowerHeadLayerFact% Erdos556External.OddFixedLayerStop188.crossing)
      order mono 0 7 a (firstTarget m) firstRoom (by
        intro k inside short
        simp only [Nat.zero_add] at short ⊢
        exact first k (by omega) short)
    simpa only [Nat.zero_add] using result
  have sharedRoom : sharedTarget m≤order a+1*b := by dsimp only [b];omega
  have sharedHit := (lowerHeadLayerFact% Erdos556External.OddFixedLayerStop188.crossing)
    order mono a 1 b (sharedTarget m) sharedRoom
    (by intro k inside short;exact shared (a+k) (by omega) short)
  by_contra! absent
  have lastRoom : 7*m-4≤order (a+b)+2*c := by dsimp only [c];omega
  have lastHit := (lowerHeadLayerFact% Erdos556External.OddFixedLayerStop188.crossing)
    order mono (a+b) 2 c (7*m-4) lastRoom (by
      intro k inside _
      have retained := sharedHit.trans (mono (show a+b≤a+b+k by omega))
      have advance := absent (a+b+k) (by omega) retained
      omega)
  exact (not_lt_of_ge lastHit) (noLarge (a+b+c) layers)

#print axioms grow_seven
#print axioms grow_one
#print axioms saturation

end Erdos556External.Odd67LayerProfile
