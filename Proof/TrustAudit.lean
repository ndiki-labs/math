module
import all D5.S3.Combinatorics.Graph.Walks.HamiltonConnected

/-! Private receiver audit. Explicit expected statements for the public
proofs, independently written in the receiver's Lean4.34.1 vocabulary.
This is not the #556 master theorem or a proof of its graph premises.
-/
namespace Erdos556External

universe u
open Classical
set_option pp.fullNames true

theorem mengerSet {V : Type u} [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    (∃ X : Finset V, D5.S3.Combinatorics.Graph.Walks.MengerCertificates.Separates G A B X ∧
      ∃ (a b : Fin X.card → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, a i ∈ A ∧ b i ∈ B ∧ (p i).IsPath) ∧
        ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) ∧
    (∀ Y : Finset V, D5.S3.Combinatorics.Graph.Walks.MengerCertificates.Separates G A B Y →
      ∀ (m : Nat) (a b : Fin m → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, a i ∈ A) → (∀ i, b i ∈ B) →
        (∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∉ (p j).support) → m ≤ Y.card) :=
  D5.S3.Combinatorics.Graph.Walks.MengerCertificates.exists_separator_paths_and_weak_duality G A B

theorem terminalCleanFan {V : Type u} [Finite V] {G : SimpleGraph V} {k : Nat}
    (connectedAfterDeletion : ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected)
    (B : Finset V) {x : V} (outside : x ∉ B) :
    ∃ (endpoint : Fin (min k B.card) → V) (paths : ∀ i, G.Walk x (endpoint i)),
      (∀ i, endpoint i ∈ B ∧ (paths i).IsPath ∧
        ∀ y ∈ (paths i).support, y ∈ B → y=endpoint i) ∧
      (∀ i j, i ≠ j → ∀ y ∈ (paths i).support, y ∈ (paths j).support → y=x) ∧
      Function.Injective endpoint :=
  D5.S3.Combinatorics.Graph.Walks.ConnectivityFan.exists_fan connectedAfterDeletion B outside

theorem chvatalErdosHamiltonConnected {V : Type u} [Finite V] (G : SimpleGraph V) (k : Nat)
    (connectedAfterDeletion : ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected)
    (strictIndependence : ∀ S : Set V, G.IsIndepSet S → S.ncard < k) :
    ∀ a b : V, a ≠ b → ∃ p : G.Walk a b, p.IsHamiltonian :=
  D5.S3.Combinatorics.Graph.Walks.HamiltonConnected.exists_isHamiltonian_of_connectivity_independence
    G k connectedAfterDeletion strictIndependence

theorem threeConnectedAlphaTwo {V : Type u} [Finite V] (G : SimpleGraph V)
    (connectedAfterTwo : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2) :
    ∀ a b : V, a ≠ b → ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply chvatalErdosHamiltonConnected G 3 connectedAfterTwo
  intro S hS
  have bound := independenceTwo S hS
  omega

#check mengerSet
#print axioms mengerSet
#check terminalCleanFan
#print axioms terminalCleanFan
#check chvatalErdosHamiltonConnected
#print axioms chvatalErdosHamiltonConnected
#check threeConnectedAlphaTwo
#print axioms threeConnectedAlphaTwo

end Erdos556External
