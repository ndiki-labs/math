module
/-
Adapted avoidance construction: Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0; upstream jtraverso/menger-hamiltonian,
commit35c5f684f9bfbd244bd0999ce725623ab571adb6.
Full source notices and licenses remain in the preserved sources/ and port/.
-/
import all D5.S3.Combinatorics.Graph.Walks.MengerCertificates
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite


/-!
Private graph-recruitment candidate, Christian Hissibini.
Selected consumer: the two-set family in BFG Proposition3.6, not a fan
from a single source. Uses the existing port of finite set-form Menger.
The avoidance construction follows ConnectivityFan.exists_path_avoiding,
ported from Juan Pablo Traverso Gianini, Apache2.0, with source pins and
license retained in sources/ConnectivityFan.lean and port/D5/.
No new claim of originality or publication.
-/

namespace Erdos556External.TwoTerminalRoutes
open SimpleGraph
open D5.S3.Combinatorics.Graph.Walks
open scoped Classical
universe u
set_option autoImplicit false

private theorem missing_vertex {V:Type u} (A X:Finset V) (k:Nat)
    (large:k ≤ A.card) (small:X.card < k):∃a,a∈A ∧ a∉X := by
  classical
  by_contra absent
  have subset:A⊆X := by
    intro a member
    by_contra outside
    exact absent ⟨a,member,outside⟩
  have bound:=Finset.card_le_card subset
  omega

/-- Vertex-deletion connectivity recruits a whole terminal-clean family
between TWO actual finite terminal sets. Their initial cardinalities,
separator avoidance and pairwise full-support disjointness are proved.
A single-source fan is not taken as a substitute premise. -/
theorem recruit {V:Type u} [Finite V] (G:SimpleGraph V) (k:Nat)
    (connected:∀S:Set V,S.ncard < k → (G.induce Sᶜ).Connected)
    (A B:Finset V) (largeA:k ≤ A.card) (largeB:k ≤ B.card):
    ∃(a b:Fin k → V) (paths:∀i,G.Walk (a i) (b i)),
      Function.Injective a ∧ Function.Injective b ∧
      (∀i,a i∈A ∧ b i∈B ∧ (paths i).IsPath ∧
        (∀w,w∈(paths i).support → w∈A → w=a i) ∧
        (∀w,w∈(paths i).support → w∈B → w=b i)) ∧
      ∀i j,i≠j → ∀w,w∈(paths i).support → w∉(paths j).support := by
  classical
  have lower:∀X:Finset V,MengerCertificates.Separates G A B X → k ≤ X.card := by
    intro X separator
    by_contra notLarge
    have small:X.card < k:=by omega
    obtain ⟨a,ha,hax⟩:=missing_vertex A X k largeA small
    obtain ⟨b,hb,hbx⟩:=missing_vertex B X k largeB small
    let S:Set V:=↑X
    have size:S.ncard < k:=by simpa only [S,Set.ncard_coe_finset] using small
    obtain ⟨walk⟩:=(connected S size).preconnected ⟨a,hax⟩ ⟨b,hbx⟩
    let route: G.Walk a b:=(walk.map (Embedding.induce Sᶜ).toHom).bypass
    have avoid:∀w,w∈route.support → w∉X := by
      intro w member
      have support:=Walk.support_bypass_subset_support _ member
      erw [Walk.support_map,List.mem_map] at support
      obtain ⟨z,_,rfl⟩:=support
      exact z.property
    obtain ⟨w,hx,member⟩:=separator a ha b hb route
    exact avoid w member hx
  obtain ⟨family,valid,disjoint⟩:=MengerCertificates.fam_of_le G.edgeSet.ncard G rfl A B k lower
  refine ⟨(fun i=>(family i).1),(fun i=>(family i).2.1),(fun i=>(family i).2.2),?_,?_,valid,disjoint⟩
  · intro i j same
    change (family i).1=(family j).1 at same
    by_contra distinct
    have first: (family i).1∈(family i).2.2.support:=(family i).2.2.start_mem_support
    have second: (family i).1∈(family j).2.2.support:=by rw [same];exact (family j).2.2.start_mem_support
    exact disjoint i j distinct _ first second
  · intro i j same
    change (family i).2.1=(family j).2.1 at same
    by_contra distinct
    have first: (family i).2.1∈(family i).2.2.support:=(family i).2.2.end_mem_support
    have second: (family i).2.1∈(family j).2.2.support:=by rw [same];exact (family j).2.2.end_mem_support
    exact disjoint i j distinct _ first second

#check MengerCertificates.fam_of_le
#print axioms MengerCertificates.fam_of_le
#check recruit
#print axioms recruit
end Erdos556External.TwoTerminalRoutes
