module
import all Erdos556External.OddCutBudgetArithmetic188

/-! Christian Hissibini, private. At the actual saturated cut, the global
stable cap and the upper bound on exterior edges rule out a shore of size
at most 2m+3. The comparison is valid throughout the interval of cut orders. -/
namespace Erdos556External.OddSmallSideBudget188

open Erdos556 OddCutBudgetArithmetic188
set_option autoImplicit false

private theorem scalar {m l r p : Nat} (large : 87≤m) (cover : l+r+p=8*m+1)
    (cutOrder : 4*m+6≤l+r) (small : l≤2*m+3) (stable : r≤4*m-4) :
    l*r+p+(4*m-5)+outsideEdges m (p-2*m) < (21*m^2-3*m+1)/2 := by
  let M : Int := m
  let L : Int := l
  let R : Int := r
  let P : Int := p
  let A : Int := (p-2*m : Nat)
  have coverZ : L+R+P=8*M+1 := by dsimp only [L,R,P,M]; omega
  have relation : P=2*M+A := by dsimp only [P,M,A]; omega
  have orderLeft : 0≤2*M+3-L := by dsimp only [M,L]; omega
  have orderRight : 0≤R-(2*M+3) := by dsimp only [M,R]; omega
  have orderA : 0≤A-2 := by dsimp only [M,A]; omega
  have orderB : 0≤4*M+1-A := by dsimp only [M,A]; omega
  have product := mul_nonneg orderLeft orderRight
  have interval := mul_nonneg orderA orderB
  let a : Nat := p-2*m
  let h : Nat := (2*m)*(2*m-1)
  let q : Nat := a*(a+1)
  have hCast : (h : Int)=2*M*(2*M-1) := by
    have sub : ((2*m-1 : Nat) : Int)=2*M-1 := by dsimp only [M]; omega
    simp only [h,Int.natCast_mul,Nat.cast_ofNat,sub,M]
  have qCast : (q : Int)=A*(A+1) := by simp only [q,a,A,Int.natCast_mul,Int.natCast_add,Nat.cast_one]
  have pairs1 : 2*(↑(h/2) : Int)≤2*M*(2*M-1) := by rw [←hCast]; omega
  have pairs2 : 2*(↑(q/2) : Int)≤A*(A+1) := by rw [←qCast]; omega
  have rightFromLeft : R=6*M+1-A-L := by omega
  have upper : 2*(L*R+P+(4*M-5)+(↑(h/2) : Int)+(↑(q/2) : Int))≤
      20*M^2+18*M-24 := by
    rw [rightFromLeft] at product ⊢
    nlinarith only [product, interval, pairs1, pairs2, relation]
  let middle := (21*m^2-3*m+1)/2
  have enough : 0≤M-22 := by dsimp only [M]; omega
  have square := mul_nonneg (show 0≤M by dsimp only [M]; omega) enough
  have restore : (21*m^2-3*m : Nat)+3*m=21*m^2 := by
    have mult := Nat.mul_le_mul_left m (show 1≤m by omega)
    simp only [pow_two,Nat.mul_one] at mult ⊢
    omega
  have medium : 21*M^2-3*M≤2*(middle : Int) := by
    have lower : 21*m^2-3*m≤2*middle := by dsimp only [middle]; omega
    have castLower : ((21*m^2-3*m : Nat) : Int)≤2*(middle : Int) := by exact_mod_cast lower
    have addBack : ((21*m^2-3*m+3*m : Nat) : Int)=((21*m^2 : Nat) : Int) :=
      congrArg Int.ofNat restore
    simp only [Int.natCast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at addBack
    dsimp only [M]
    omega
  have strict : L*R+P+(4*M-5)+(↑(h/2) : Int)+(↑(q/2) : Int)<(middle : Int) := by
    nlinarith only [upper, square, medium, enough]
  have penalty : ((4*m-5 : Nat) : Int)=4*M-5 := by dsimp only [M]; omega
  rw [←penalty] at strict
  change ((l : Int)*(r : Int))+(p : Int)+(↑(4*m-5 : Nat) : Int)+
    (↑(h/2) : Int)+(↑(q/2) : Int)<(middle : Int) at strict
  unfold outsideEdges
  dsimp only [h,q,a,middle] at strict
  have reassoc : (l : Int)*(r : Int)+p+(↑(4*m-5 : Nat) : Int)+
    ((↑(((2*m)*(2*m-1))/2 : Nat) : Int)+(↑(((p-2*m)*(p-2*m+1))/2 : Nat) : Int)) <
      ((((21*m^2-3*m+1)/2 : Nat)) : Int) := by omega
  exact_mod_cast reassoc

theorem both_shores {m l r p e : Nat} (large : 87≤m)
    (cover : l+r+p=8*m+1) (cutOrder : 4*m+6≤l+r)
    (leftStable : l≤4*m-4) (rightStable : r≤4*m-4)
    (density : (21*m^2-3*m+1)/2≤e)
    (budget : e≤l*r+p+(4*m-5)+outsideEdges m (p-2*m)) :
    2*m+4≤l ∧ 2*m+4≤r := by
  constructor
  · by_contra! small
    have bound := scalar large cover cutOrder (by omega) rightStable
    omega
  · by_contra! small
    have bound := scalar large (l := r) (r := l) (p := p) (by omega) (by omega) (by omega) leftStable
    rw [Nat.mul_comm r l] at bound
    omega

#print axioms both_shores

end Erdos556External.OddSmallSideBudget188
