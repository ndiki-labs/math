import MasterScopeR180

example : Erdos556.MasterStatement := Erdos556External.MasterScopeR180.master
example : ∀ n : Nat, 4 ≤ n → Erdos556.AnnexA n (4*n-3) := Erdos556External.MasterScopeR180.annexA
example : ∀ n : Nat, 4 ≤ n → ∃ r : Nat, Erdos556.IsCycleRamseyNumber n r ∧ r ≤ 4*n-3 := Erdos556External.MasterScopeR180.least_order

example : ∀ (n : Nat) (hn : 4 ≤ n), ∀ colour : Fin (4*n-3) → Fin (4*n-3) → Fin 3,
    (∀ a b, colour a b = colour b a) →
    ∃ v : Fin n → Fin (4*n-3), Function.Injective v ∧
      ∃ c : Fin 3, ∀ i, colour (v i) (v ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)⟩) = c :=
  Erdos556External.MasterScopeR180.master

example : ∀ n : Nat, 4 ≤ n → ∀ chi : Erdos556.Edge (4*n-3) → Fin 3,
    Erdos556.MonochromaticCycle n (Erdos556.edgeColour chi) :=
  Erdos556External.MasterScopeR180.annexA
#print axioms Erdos556External.MasterScopeR180.master
#print axioms Erdos556External.MasterScopeR180.annexA
#print axioms Erdos556External.MasterScopeR180.least_order
