module
import all Erdos556External.InitialHereditaryCore
import Mathlib.Tactic.Linarith

/-! Christian Hissibini, private. Narrow the true two-component budget
at the adaptive offset. The long-rooted-path regime is ruled out by the
hereditary edge cap. Only the near-maximum separator sizes can fail the
other geometric inequalities. -/
namespace Erdos556External.OddAdaptiveTwoCutFrontier

set_option autoImplicit false

def degreeAfter (s offset separator : Nat) : Nat := (s+3)/4+offset-separator

def lowerPath (m a : Nat) : Nat := max 1 (2*m-2-a)

def central (z d : Nat) : Nat := max ((z+1)/3) (z+4-2*d)

theorem easy_margins {m s t offset a z : Nat} (large : 111≤m) (offsetLower : 14≤offset)
    (order : 4*m+1≤s) (few : t≤29) (mass : a+z+t=s) (sorted : a≤z)
    (side : degreeAfter s offset t+1≤a) (tax : 3*t+4≤4*offset) :
    a+2≤2*degreeAfter s offset t ∧ z<3*(degreeAfter s offset t+1) ∧
      central z (degreeAfter s offset t)≤a-2 := by
  let d := degreeAfter s offset t
  have roundUp : s≤4*((s+3)/4) := by omega
  have room : t≤(s+3)/4+offset := by omega
  have reduced : d+t=(s+3)/4+offset := Nat.sub_add_cancel room
  have paid : s-t+4≤4*d := by omega
  change a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2
  change d+1≤a at side
  rw [central,max_le_iff]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem precise_failures {d a z s t : Nat} (mass : a+z+t=s) (side : 2≤a) :
    (¬ (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2)) ↔
      2*d≤a+1 ∨ a+3*(d+1)≤s-t ∨ 4*a≤s-t+4 ∨ 2*a+2*d≤s-t+5 := by
  have aLong : (¬ a+2≤2*d) ↔ 2*d≤a+1 := by omega
  have zLong : (¬ z<3*(d+1)) ↔ a+3*(d+1)≤s-t := by omega
  have lowFront : (¬ (z+1)/3≤a-2) ↔ 4*a≤s-t+4 := by omega
  have highFront : (¬ z+4-2*d≤a-2) ↔ 2*a+2*d≤s-t+5 := by omega
  simp only [central,max_le_iff,not_and_or,aLong,zLong,lowFront,highFront]

theorem high_glued_bounds {m s t offset a z : Nat}
    (large : 128≤m) (offsetLower : 16≤offset) (order : 4*m+1≤s) (few : t≤29)
    (mass : a+z+t=s) (side : degreeAfter s offset t+1≤a)
    (high : degreeAfter s offset t<lowerPath m a) :
    a+t≤m+38 ∧ z+t≤3*m+55 := by
  unfold degreeAfter lowerPath at *
  omega

theorem extreme_caps {m : Nat} (large : 128≤m) :
    Nat.choose (m+38) 2+Nat.choose (2*m) 2+Nat.choose (m+56) 2<4*m^2 := by
  let M : Int := m
  have pair (n : Nat) (positive : 1≤n) :
      2*(Nat.choose n 2 : Int)=(n : Int)*((n : Int)-1) := by
    have whole := Erdos556External.InitialHereditaryCore.choose_twice n
    have lifted : ((2*Nat.choose n 2 : Nat) : Int)=((n*(n-1) : Nat) : Int) := by
      exact_mod_cast whole
    have sub : ((n-1 : Nat) : Int)=(n : Int)-1 := by
      rw [Int.ofNat_sub positive]
      norm_num
    calc
      _ = ((2*Nat.choose n 2 : Nat) : Int) := by rw [Int.natCast_mul]; norm_num
      _ = ((n*(n-1) : Nat) : Int) := lifted
      _ = _ := by rw [Int.natCast_mul,sub]
  have a := pair (m+38) (by omega)
  have b := pair (2*m) (by omega)
  have c := pair (m+56) (by omega)
  norm_num [Int.natCast_add,Int.natCast_mul] at a b c
  have high : 128≤M := by dsimp only [M];omega
  have positive := mul_nonneg (show 0≤M by omega) (sub_nonneg.2 high)
  have lifted : (Nat.choose (m+38) 2 : Int)+(Nat.choose (2*m) 2 : Int)+
      (Nat.choose (m+56) 2 : Int)<4*M^2 := by
    change 2*(Nat.choose (m+38) 2 : Int)=(M+38)*(M+38-1) at a
    change 2*(Nat.choose (2*m) 2 : Int)=2*M*(2*M-1) at b
    change 2*(Nat.choose (m+56) 2 : Int)=(M+56)*(M+56-1) at c
    nlinarith only [a,b,c,high,positive]
  have finalCast : ((Nat.choose (m+38) 2+Nat.choose (2*m) 2+Nat.choose (m+56) 2 : Nat) : Int) <
      ((4*m^2 : Nat) : Int) := by
    norm_num [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,M] at lifted ⊢
    exact lifted
  exact Int.ofNat_lt.1 finalCast


end Erdos556External.OddAdaptiveTwoCutFrontier
