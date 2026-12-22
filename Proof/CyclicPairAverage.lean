module
import all Erdos556External.ExactLongDetours

namespace Erdos556External.CyclicPairAverage

open scoped BigOperators
set_option autoImplicit false

theorem bound {a M : Nat} (large : 2≤a) (values : Fin a → Nat)
    (pairs : ∀ i j : Fin a,i≠j → values i+values j≤M) :
    (∑ i : Fin a,values i)≤a*M/2 := by
  letI : NeZero a := ⟨by omega⟩
  let next : Fin a ≃ Fin a := Equiv.addRight 1
  have distinct (i : Fin a) : i≠next i := by
    intro equal
    change i=i+1 at equal
    have zeroOne : (0 : Fin a)=1 := add_left_cancel (show i+0=i+1 from (add_zero i).trans equal)
    have values := congrArg Fin.val zeroOne
    have one : (1 : Fin a).val=1 := by change 1%a=1; exact Nat.mod_eq_of_lt (by omega)
    change 0=(1 : Fin a).val at values
    omega
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin a)))
    (fun i _ => pairs i (next i) (distinct i))
  rw [Finset.sum_add_distrib,Equiv.sum_comp next values] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  omega

#print axioms bound
end Erdos556External.CyclicPairAverage
