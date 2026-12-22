module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13CliqueEightRemainder
import all C13CliqueNineLongBudget

/-! Christian Hissibini, private. Extend the already qualified
remainder bound to the thirty vertices possible at a seven-clique return. -/
namespace Erdos556External.C13CliqueSevenRemainder

open RamseyC12 C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed diagonal)
open scoped BigOperators
set_option autoImplicit false

macro "split30C13%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

abbrev cap := C13CliqueNineRemainder.cap

theorem paid {n : Nat} (G : Graph n) (S : Finset (Fin n)) (room : S.card≤30)
    (avoid : ¬G.ContainsCycle 13) : G.edgeCountIn S.toList≤cap S.card := by
  classical
  by_cases small : S.card≤29
  · exact C13CliqueEightRemainder.paid G S small avoid
  have size : S.card=30 := by omega
  have money (z : Fin n) (hz : z∈S) :
      G.edgeCountIn S.toList≤210+(row G S z).card := by
    let T := S.erase z
    have disjoint : Disjoint ({z} : Finset (Fin n)) T := Finset.disjoint_left.mpr (by
      intro x hx h
      have same := Finset.mem_singleton.mp hx
      subst x
      exact (Finset.notMem_erase _ _) h)
    have cover : ({z} : Finset (Fin n))∪T=S := by
      rw [Finset.singleton_union]
      exact Finset.insert_erase hz
    have tally := (split30C13%) G {z} T disjoint
    rw [cover,directed_rows] at tally
    have empty : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    rw [empty,Finset.sum_singleton] at tally
    have tSize : T.card=29 := by
      have h := Finset.card_erase_add_one hz
      change T.card+1=S.card at h
      omega
    have calcCap := C13CliqueEightRemainder.paid G T (by omega) avoid
    rw [show C13CliqueEightRemainder.cap T.card =210 by rw [tSize];decide +kernel] at calcCap
    have rowCap : (row G T z).card≤(row G S z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    omega
  have sum := Finset.sum_le_sum (s:=S) money
  rw [Finset.sum_add_distrib,←directed_rows,diagonal,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,size] at sum
  rw [show cap S.card=225 by rw [size];decide +kernel]
  omega

#print axioms paid
end Erdos556External.C13CliqueSevenRemainder
