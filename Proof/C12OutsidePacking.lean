module
import all Erdos556.Statement
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Christian Hissibini, private. Packing on the cyclic set of
attachment labels. Common labels reserve two successive positions. -/
namespace Erdos556External.C12OutsidePacking

set_option autoImplicit false

private theorem next_injective (k : Nat) : Function.Injective (@Erdos556.next k) := by
  intro a b same
  have eq := congrArg Fin.val same
  change (a.val+1)%k=(b.val+1)%k at eq
  apply Fin.ext
  have fitA:=a.isLt
  have fitB:=b.isLt
  by_cases nextA : a.val+1<k
  · rw [Nat.mod_eq_of_lt nextA] at eq
    by_cases nextB : b.val+1<k
    · rw [Nat.mod_eq_of_lt nextB] at eq
      omega
    rw [show b.val+1=k by omega,Nat.mod_self] at eq
    omega
  rw [show a.val+1=k by omega,Nat.mod_self] at eq
  by_cases nextB : b.val+1<k
  · rw [Nat.mod_eq_of_lt nextB] at eq
    omega
  omega

private def advance (k : Nat) : Fin k ↪ Fin k :=
  ⟨Erdos556.next,next_injective k⟩

theorem single {k : Nat} (A : Finset (Fin k)) (apart : ∀ i∈A,Erdos556.next i∉A) :
    2*A.card ≤ k := by
  classical
  have disjoint : Disjoint A (A.map (advance k)) := Finset.disjoint_left.mpr (by
    intro i first mat
    obtain ⟨j,old,eq⟩ := Finset.mem_map.mp mat
    change Erdos556.next j=i at eq
    exact apart j old (eq.symm ▸ first))
  have capacity := Finset.card_le_univ (A∪A.map (advance k))
  rw [Fintype.card_fin,Finset.card_union_of_disjoint disjoint,Finset.card_map] at capacity
  omega

theorem combined {k : Nat} (A B : Finset (Fin k))
    (apart : ∀ i∈A∪B,Erdos556.next i∉A∪B)
    (longer : ∀ i∈A∩B,Erdos556.next (Erdos556.next i)∉A∪B) :
    3*(A.card+B.card) ≤ 2*k := by
  classical
  let U := A∪B
  let D := A∩B
  let after := U.map (advance k)
  let twice := D.map ((advance k).trans (advance k))
  have first : Disjoint U after := Finset.disjoint_left.mpr (by
    intro i inside shifted
    obtain ⟨j,jIn,atI⟩ := Finset.mem_map.mp shifted
    change Erdos556.next j=i at atI
    exact apart j jIn (atI.symm ▸ inside))
  have second : Disjoint (U∪after) twice := Finset.disjoint_left.mpr (by
    intro i member shifted
    obtain ⟨j,jIn,atI⟩ := Finset.mem_map.mp shifted
    rcases Finset.mem_union.mp member with direct | late
    · change Erdos556.next (Erdos556.next j)=i at atI
      exact longer j jIn (atI.symm ▸ direct)
    obtain ⟨u,uIn,atI'⟩ := Finset.mem_map.mp late
    have both : Erdos556.next u=Erdos556.next (Erdos556.next j) := atI'.trans atI.symm
    have clash : u=Erdos556.next j := (next_injective k) both
    have common : j∈U := Finset.mem_union_left _ (Finset.mem_inter.mp jIn).1
    exact apart j common (clash ▸ uIn))
  have capacity := Finset.card_le_univ ((U∪after)∪twice)
  rw [Fintype.card_fin,Finset.card_union_of_disjoint second,Finset.card_union_of_disjoint first] at capacity
  change U.card + (U.map _).card + (D.map _).card ≤ k at capacity
  rw [Finset.card_map,Finset.card_map] at capacity
  have overlap : D.card ≤ U.card := Finset.card_le_card (fun i h=>
    Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
  have inclusion := Finset.card_union_add_card_inter A B
  change U.card+D.card=A.card+B.card at inclusion
  omega

#print axioms single
#print axioms combined

end Erdos556External.C12OutsidePacking
