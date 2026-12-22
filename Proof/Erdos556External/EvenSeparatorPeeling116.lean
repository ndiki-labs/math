module
public meta import Lean.PrivateName
import all Erdos556External.EvenSeparatorDensity116
import all Erdos556External.RootedDenseLinkage
import Lean

/-! Christian Hissibini. In the only regime above the minimum-degree
length, the actual large component has the stronger quadratic surplus
required by the dense-core route. -/
namespace Erdos556External.EvenSeparatorPeeling116

open SimpleGraph Erdos556 RamseyC9 EvenRelaxedCore116 EvenSeparatorStructure116
open EvenSeparatorLengths116
open scoped Classical
set_option autoImplicit false

macro "peelingFact%" owner:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore owner.getId name.getId))

theorem surplus {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K)
    (above : D K-5<lower k (Nat.card cut.A)) :
    (Nat.card cut.B+2)^2+(lower k (Nat.card cut.A))^2<4*cut.B.toSimpleGraph.edgeFinset.card := by
  classical
  obtain ⟨aLimit,_,bLimit,pathLimit⟩ := high_lower_bounds large K cut above
  have few := cut.few
  let s := K.vertices.length
  let a := Nat.card cut.A
  let m := Nat.card cut.B
  let t := cut.removed.ncard
  let q := lower k a
  have width : a+t≤k+27 := by dsimp only [a,t];omega
  have boundM : m≤3*k-13 := bLimit
  have qLe : q≤k+2 := pathLimit
  have outside := Nat.mul_le_mul width (show a+t-1≤k+26 by omega)
  have cross := Nat.mul_le_mul (show t≤25 from few) boundM
  have aboveBase : base k≤s := by dsimp only [base,s];have h := K.lower;omega
  have growth :=
    (peelingFact% Erdos556External.EvenCutAtMostOne116 Erdos556External.EvenCutAtMostOne116.ramp_growth)
      large (Nat.le_refl (base k)) aboveBase
  have origin :=
    (peelingFact% Erdos556External.EvenCutAtMostOne116 Erdos556External.EvenCutAtMostOne116.origin_balance)
      large
  have cutCount :=
    (peelingFact% Erdos556External.EvenSeparatorDensity116 Erdos556External.EvenSeparatorDensity116.cut_edges) K cut
  change 2*(coreGraph K).edgeFinset.card≤2*cut.B.toSimpleGraph.edgeFinset.card+
    (a+t)*(a+t-1)+2*(t*m) at cutCount
  have coreCount : ceiling k s<(coreGraph K).edgeFinset.card := by
    rw [(peelingFact% Erdos556External.EvenTriangleRecruitment116 Erdos556External.EvenTriangleRecruitment116.actual_edges) K]
    exact K.above
  have mass :
      4*(ceiling k (base k)+1)≤4*cut.B.toSimpleGraph.edgeFinset.card+
        2*((k+27)*(k+26))+100*(3*k-13) := by
    have scaled := Nat.mul_le_mul_left 2 cutCount
    rw [Nat.mul_add,Nat.mul_add,show 2*(2*(coreGraph K).edgeFinset.card)=4*(coreGraph K).edgeFinset.card by ring,
      show 2*(2*cut.B.toSimpleGraph.edgeFinset.card)=4*cut.B.toSimpleGraph.edgeFinset.card by ring,
      show 2*(2*(t*m))=4*(t*m) by ring] at scaled
    have boundedCross : 4*(t*m)≤100*(3*k-13) := by
      exact (Nat.mul_le_mul_left 4 cross).trans_eq (by ring)
    omega
  have upperM : m+2≤3*k-11 := by omega
  have sizeSq : (m+2)^2≤(3*k-11)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul upperM upperM
  have pathSq : q^2≤(k+2)^2 := by simpa only [pow_two] using Nat.mul_le_mul qLe qLe
  have kZ : 116≤(k : ℤ) := by exact_mod_cast large
  have square : (k : ℤ)*((k : ℤ)-116)≥0 := mul_nonneg (by omega) (by omega)
  have capBase : (base k : ℤ)=4*(k : ℤ)-3 := by unfold base;omega
  have capValue : (ceiling k (base k) : ℤ)+3*(k : ℤ)=(k : ℤ)*(base k : ℤ)+2 := by exact_mod_cast origin
  rw [capBase] at capValue
  have enough :
      (3*k-11)^2+(k+2)^2+2*((k+27)*(k+26))+100*(3*k-13)<4*(ceiling k (base k)+1) := by
    apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 11≤3*k by omega),Nat.cast_sub (show 13≤3*k by omega)]
    nlinarith only [capValue,kZ,square]
  change (m+2)^2+q^2<4*cut.B.toSimpleGraph.edgeFinset.card
  omega

#check surplus
#print axioms surplus

end Erdos556External.EvenSeparatorPeeling116
