module
public meta import Lean.PrivateName
import all C8RectangleCap

/-! Christian Hissibini, private. Use the certified double count with an
arbitrary prescribed edge threshold. -/
namespace Erdos556External.C8TriplePressure
open RamseyC9 C8BipartiteNumbers C8BipartiteTriples
open scoped Classical BigOperators
set_option autoImplicit false

macro "C8TriplesFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8BipartiteTriples name.getId))

def pressure (l b threshold : Nat) : Prop :=
  3*Nat.choose l 3+b*(threshold/b)*Nat.choose (threshold/b) 2 <
    b*Nat.choose (threshold/b) 3+threshold*Nat.choose (threshold/b) 2

instance (l b threshold : Nat) : Decidable (pressure l b threshold) := by
  unfold pressure
  infer_instance

theorem exists_common {n threshold : Nat} (G : Graph n) (L R : Finset (Fin n))
    (small : n≤29) (payment : G.edgeCount=∑ y∈R,(neighbors G L y).card)
    (dense : threshold≤G.edgeCount) (possible : threshold≤L.card*R.card)
    (need : pressure L.card R.card threshold) :
    ∃ T : Finset (Fin n), T⊆L ∧ T.card=3 ∧ 4≤(common G R T).card := by
  classical
  by_contra! absent
  let q := threshold/R.card
  let s := Nat.choose q 2
  have qCap : q≤29 := by
    have room : q≤L.card := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm L.card R.card] using possible)
    exact room.trans ((Finset.card_le_univ L).trans (by simpa using small))
  have byDegrees : R.card*Nat.choose q 3+G.edgeCount*s≤
      (∑ y∈R,Nat.choose (neighbors G L y).card 3)+R.card*(q*s) := by
    have summed := Finset.sum_le_sum (s:=R) (fun y _=>
      tangent qCap ((Finset.card_le_univ (neighbors G L y)).trans (by simpa using small)))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,←Finset.sum_mul] at summed
    change R.card*Nat.choose q 3+(∑ y∈R,(neighbors G L y).card)*s ≤ _ at summed
    rw [←payment] at summed
    exact summed
  have cap : (∑ T∈L.powersetCard 3,(common G R T).card)≤((L.powersetCard 3).card)*3 := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s:=L.powersetCard 3) (g:=fun _=>3) (fun T hit=>
        Nat.le_of_lt_succ (absent T (Finset.mem_powersetCard.mp hit).1 (Finset.mem_powersetCard.mp hit).2))
  rw [Finset.card_powersetCard] at cap
  rw [(C8TriplesFact% Erdos556External.C8BipartiteTriples.double_count)] at byDegrees
  have strict : 3*Nat.choose L.card 3+R.card*q*s <
      R.card*Nat.choose q 3+threshold*s := need
  have multiplier := Nat.mul_le_mul_right s dense
  rw [Nat.mul_comm (Nat.choose L.card 3) 3] at cap
  rw [Nat.mul_assoc] at strict
  omega


#print axioms exists_common
end Erdos556External.C8TriplePressure
