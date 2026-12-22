module
import all Erdos556External.OddAdaptiveTwoCutFrontier

/-! Christian Hissibini, private. The two extreme glued-side bounds
cannot both occur at one host order. Keeping the host order in the
comparison closes the high rooted-length regime at the smaller indices. -/
namespace Erdos556External.OddSeparatorHighBudget

open OddAdaptiveTwoCutFrontier
set_option autoImplicit false

theorem sizes {m s t b a z : Nat}
    (large : 104≤m) (offset : 14≤b) (order : 4*m+1≤s) (few : t≤29)
    (mass : a+z+t=s) (side : degreeAfter s b t+1≤a)
    (high : degreeAfter s b t<lowerPath m a) :
    (a+t≤m+40 ∧ z+t≤3*m+44) ∨ (a+t≤m+30 ∧ z+t≤3*m+53) := by
  unfold lowerPath degreeAfter at *
  by_cases near : s≤4*m+40
  · left
    constructor <;> omega
  right
  constructor <;> omega

private theorem twice_pairs (n : Nat) (positive : 1≤n) :
    2*(Nat.choose n 2 : Int)=(n : Int)*((n : Int)-1) := by
  have count := Erdos556External.InitialHereditaryCore.choose_twice n
  have lifted : ((2*Nat.choose n 2 : Nat) : Int)=((n*(n-1) : Nat) : Int) := by
    exact_mod_cast count
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub positive,Nat.cast_one] using lifted

theorem near_budget {m : Nat} (large : 104≤m) :
    Nat.choose (m+40) 2+Nat.choose (2*m) 2+Nat.choose (m+45) 2<4*m^2 := by
  let M : Int := m
  have a := twice_pairs (m+40) (by omega)
  have b := twice_pairs (2*m) (by omega)
  have c := twice_pairs (m+45) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a b c
  change 2*(Nat.choose (m+40) 2 : Int)=(M+40)*(M+40-1) at a
  change 2*(Nat.choose (2*m) 2 : Int)=2*M*(2*M-1) at b
  change 2*(Nat.choose (m+45) 2 : Int)=(M+45)*(M+45-1) at c
  have linear : 104≤M := by dsimp only [M];omega
  have quadratic := sq_nonneg (M-104)
  have lifted : (Nat.choose (m+40) 2 : Int)+(Nat.choose (2*m) 2 : Int)+
      (Nat.choose (m+45) 2 : Int)<4*M^2 := by
    nlinarith only [a,b,c,linear,quadratic]
  apply Int.ofNat_lt.mp
  push_cast
  exact lifted

theorem far_budget {m : Nat} (large : 104≤m) :
    Nat.choose (m+30) 2+Nat.choose (2*m) 2+Nat.choose (m+54) 2<4*m^2 := by
  let M : Int := m
  have a := twice_pairs (m+30) (by omega)
  have b := twice_pairs (2*m) (by omega)
  have c := twice_pairs (m+54) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a b c
  change 2*(Nat.choose (m+30) 2 : Int)=(M+30)*(M+30-1) at a
  change 2*(Nat.choose (2*m) 2 : Int)=2*M*(2*M-1) at b
  change 2*(Nat.choose (m+54) 2 : Int)=(M+54)*(M+54-1) at c
  have linear : 104≤M := by dsimp only [M];omega
  have quadratic := sq_nonneg (M-104)
  have lifted : (Nat.choose (m+30) 2 : Int)+(Nat.choose (2*m) 2 : Int)+
      (Nat.choose (m+54) 2 : Int)<4*M^2 := by
    nlinarith only [a,b,c,linear,quadratic]
  apply Int.ofNat_lt.mp
  push_cast
  exact lifted

#print axioms sizes
#print axioms near_budget
#print axioms far_budget

end Erdos556External.OddSeparatorHighBudget
