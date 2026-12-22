module
import all Erdos556External.CoreBudgetTail
import all Erdos556External.TailJGeometry
import all Erdos556External.TailReserveInequality

/-! Private candidate threshold audit, Christian Hissibini. Selected final
consumer is the lower uniform odd branch; these profile helpers are not
separate admission/progress units. Definitions and structures are reused. -/
namespace Erdos556External.LowerUniformProfiles
open Erdos556External.CoreBudgetTail
open Erdos556External.TailJGeometry
open Erdos556External.SourceParityAttachments798
set_option autoImplicit false

private theorem strict_budget (m p e : Nat) (tail : 798 ≤ m)
    (lower : 2*m ≤ p) (upper : p ≤ 3*m)
    (dense : 32*m*m+4*m ≤ 3*e) :
    (8*m+1-p)*(8*m+1-p)/4+2*p+(4*m-4)-2+
      RamseyC9.deletionBudget (cutoff m) (p-1) < e := by
  let d := cutoff m
  let t := 8*m+1-p
  let B := RamseyC9.deletionBudget d (p-1)
  have division : 6*d ≤ 7*m ∧ 7*m ≤ 6*d+5 := by dsimp only [d,cutoff];omega
  have twice := PeelingBudgetIdentity.budget_twice d (p-1) (by omega)
  change 2*B+d*(d+1)=2*(d*(p-1)) at twice
  apply lt_of_not_ge
  intro small
  have floor : 4*(t*t/4) ≤ t*t := by omega
  have boundNat : 4*e+24 ≤ t*t+8*p+16*m+4*B := by
    change e ≤ t*t/4+2*p+(4*m-4)-2+B at small
    omega
  let M : Int := m
  let P : Int := p
  let E : Int := e
  let D : Int := d
  have bound := Int.ofNat_le.mpr boundNat
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at bound
  change 4*E+24 ≤ (t : Int)*(t : Int)+8*P+16*M+4*(B : Int) at bound
  have density := Int.ofNat_le.mpr dense
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at density
  change 32*M*M+4*M ≤ 3*E at density
  have twiceInt := congrArg (fun x : Nat => (x : Int)) twice
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ p)] at twiceInt
  change 2*(B : Int)+D*(D+1)=2*(D*(P-1)) at twiceInt
  have twelve : 12*(B : Int)=12*D*(P-1)-6*D*(D+1) := by
    have solved : 2*(B : Int)=2*(D*(P-1))-D*(D+1) := by omega
    calc
      _ = 6*(2*(B : Int)) := by ring
      _ = _ := by rw [solved];ring
  have tEq : (t : Int)=8*M+1-P := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : p ≤ 8*m+1)]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rfl
  let Q := 7*M-6*D
  let S := P-2*M
  let delta := 128*(M*M)+16*M-
    (3*((t : Int)*(t : Int))+24*P+48*M-72+12*(B : Int))
  have mPositive : 0 < M := by dsimp only [M];omega
  have dBound : D ≤ 2*M := by dsimp only [D,M];omega
  have qNonnegative : 0 ≤ Q := by dsimp only [Q,M,D];omega
  have sNonnegative : 0 ≤ S := by dsimp only [S,M,P];omega
  have sCap : S ≤ M := by dsimp only [S,M,P];omega
  have base : 0 ≤ M*(M-570) := mul_nonneg (by omega) (by dsimp only [M];omega)
  have qTerm : 0 ≤ (10*M-18)*Q := mul_nonneg (by dsimp only [M];omega) qNonnegative
  have qSquare : 0 ≤ Q*Q := mul_self_nonneg _
  have sTerm : 0 ≤ 18*S*(12*M-4*D-6-S) :=
    mul_nonneg (mul_nonneg (by decide) sNonnegative) (by dsimp only [M] at *;omega)
  have identity : 6*delta=M*(M-570)+414+(10*M-18)*Q+Q*Q+18*S*(12*M-4*D-6-S) := by
    dsimp only [delta,Q,S]
    rw [twelve,tEq]
    ring
  have positive : 0 < delta := by omega
  have lowerBound : 128*(M*M)+16*M ≤ 12*E := by
    calc
      _ = 4*(32*M*M+4*M) := by ring
      _ ≤ 4*(3*E) := mul_le_mul_of_nonneg_left density (by decide)
      _ = _ := by ring
  have scaled := mul_le_mul_of_nonneg_left bound (by decide : (0 : Int) ≤ 3)
  have normalizeLeft : 3*(4*E+24)=12*E+72 := by ring
  have normalizeRight : 3*((t : Int)*(t : Int)+8*P+16*M+4*(B : Int))=
      3*((t : Int)*(t : Int))+24*P+48*M+12*(B : Int) := by ring
  rw [normalizeLeft,normalizeRight] at scaled
  dsimp only [delta] at positive
  omega

theorem valid_budget_profile (m p : Nat) (tail : 798 ≤ m)
    (lower : 2*m ≤ p) (upper : 25*p < 53*m+25) :
    1 ≤ p ∧ cutoff m ≤ p-1 ∧ p+2 < 2*(cutoff m+1) ∧
      cutoff m+2 ≤ p+(3*m+1) ∧
      (8*m+1-p)*(8*m+1-p)/4+2*p+(3*m+1)-2+
        RamseyC9.deletionBudget (cutoff m) (p-1) < dominantFloor m := by
  have division : 6*cutoff m ≤ 7*m ∧ 7*m ≤ 6*cutoff m+5 := by unfold cutoff;omega
  have dense : 32*m*m+4*m ≤ 3*dominantFloor m := by unfold dominantFloor;omega
  have strict := strict_budget m p (dominantFloor m) tail lower (by omega) dense
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem valid_geometry {m:Nat} (tail:798 ≤ m):TailJGeometry.Valid m := by
  unfold TailJGeometry.Valid gapOrder dOrder wOrder sideLower jLower maxMissing cliqueCeiling
  omega

/-- The old reserve profile cannot merely be relabelled with the bound798.
This refutes that proposed unchanged profile, not the Ramsey conclusion. -/
theorem unchanged_reserve_profile_fails_at_798:
    ¬∃h:Nat,461+2*h ≤ TailReserveInequality.marks 798 := by
  unfold TailReserveInequality.marks
  omega

#check valid_budget_profile
#print axioms valid_budget_profile
#check valid_geometry
#print axioms valid_geometry
#check unchanged_reserve_profile_fails_at_798
#print axioms unchanged_reserve_profile_fails_at_798
end Erdos556External.LowerUniformProfiles
