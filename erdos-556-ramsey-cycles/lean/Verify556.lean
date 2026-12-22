import OddExact556

/- Declarations to read first. The examples below fix the arity, domain, colours,
   distinct vertices and closing edge and expose minimality for odd lengths. -/
open Erdos556
open Erdos556External.MasterScopeR180
open Erdos556External.OddEquality

example : ∀ (n : Nat) (hn : 4 ≤ n),
    ∀ colour : Fin (4*n-3) → Fin (4*n-3) → Fin 3,
      (∀ a b, colour a b = colour b a) →
      ∃ v : Fin n → Fin (4*n-3), Function.Injective v ∧
        ∃ c : Fin 3, ∀ i, colour (v i)
          (v ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)⟩) = c :=
  master

example : ∀ n : Nat, 4 ≤ n → ∀ chi : Edge (4*n-3) → Fin 3,
    MonochromaticCycle n (edgeColour chi) := annexA
example : ∀ n : Nat, 4 ≤ n →
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 := least_order
example : ∀ n : Nat, 5 ≤ n → n % 2 = 1 →
    RamseyProperty n (4*n-3) ∧ ∀ r < 4*n-3, ¬ RamseyProperty n r := odd_exact

#check Erdos556External.MasterScopeR180.master
#check Erdos556External.MasterScopeR180.annexA
#check Erdos556External.MasterScopeR180.least_order
#check Erdos556External.OddEquality.odd_exact
#print axioms Erdos556External.MasterScopeR180.master
#print axioms Erdos556External.MasterScopeR180.annexA
#print axioms Erdos556External.MasterScopeR180.least_order
#print axioms Erdos556External.OddEquality.odd_exact
