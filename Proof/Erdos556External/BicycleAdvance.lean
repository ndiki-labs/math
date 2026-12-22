module
import all Erdos556External.InitialShortBicycle
import all Erdos556External.BicycleLengthBound
import all Erdos556External.BicycleCyclePair

/-! Private necessary length consumer, Christian Hissibini. A missing pair
of consecutive bicycle lengths would be maximality, contradicting the
sufficient bound. Actual witnesses are recruited and a finite induction
reaches the target or its successor. No global maximum is assumed. -/
namespace Erdos556External.BicycleAdvance
open SimpleGraph Erdos556.OddWindows
open Erdos556External.GraphBicycles Erdos556External.ActualOddBase
open scoped Classical
universe u
set_option autoImplicit false

theorem next {V:Type u} [Fintype V] {δ target t p:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (enough:target ≤ min (Fintype.card V-4) (2*δ-12))
    (T:OddBase G t) (B:Bicycle T p) (before:p+t+1 < target):
    ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal:GraphBicycles.Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  have bound:=BicycleLengthBound.maximal_lower G minimum dense connected T B maximal
  omega

theorem reach_window {V:Type u} {G:SimpleGraph V} {target start:Nat}
    (advance:∀k:Nat,HasLength G k → k < target →
      ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (k+d))
    (initial:HasLength G start) (upper:start ≤ target+1):
    ∃k:Nat,target ≤ k ∧ k ≤ target+1 ∧ HasLength G k := by
  have go:∀gap k:Nat,target-k=gap → k ≤ target+1 → HasLength G k →
      ∃r:Nat,target ≤ r ∧ r ≤ target+1 ∧ HasLength G r := by
    intro gap
    induction gap using Nat.strongRecOn with
    | ind gap ih =>
      intro k distance bound has
      by_cases done:target ≤ k
      · exact ⟨k,done,bound,has⟩
      · obtain ⟨d,one,two,larger⟩:=advance k has (by omega)
        have decrease:target-(k+d) < gap:=by omega
        exact ih (target-(k+d)) decrease (k+d) rfl (by omega) larger
  exact go (target-start) start rfl upper initial

/-- The exact range needed by the actual large-m core. The output is an
actual cycle in its bijectively labelled graph, or an actual bipartition.
It does not assume a supplied odd base, bicycle or next-length oracle. -/
theorem cycle_or_bipartite {V:Type u} [Fintype V] {δ target:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (large:14 ≤ target) (enough:target ≤ min (Fintype.card V-4) (2*δ-12)):
    (∃part:V → Bool,∀x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength target := by
  classical
  rcases ActualOddBase.base_or_bipartite G minimum dense with proper|⟨t,⟨T⟩⟩
  · exact Or.inl proper
  · obtain ⟨p,short,⟨B⟩⟩:=InitialShortBicycle.construct G minimum dense connected T
    let start:=p+t+1
    have initial:HasLength G start:=⟨t,p,T,⟨B⟩,rfl⟩
    have upper:start ≤ target+1:=by have cap:=T.small;dsimp only [start];omega
    have advance:∀k:Nat,HasLength G k → k < target →
        ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (k+d) := by
      intro k witness before
      obtain ⟨t1,p1,T1,⟨B1⟩,equal⟩:=witness
      obtain ⟨d,one,two,larger⟩:=next G minimum dense connected enough T1 B1 (by omega)
      refine ⟨d,one,two,?_⟩
      simpa only [equal] using larger
    obtain ⟨k,lower,upper,has⟩:=reach_window advance initial upper
    obtain ⟨t1,p1,T1,⟨B1⟩,equal⟩:=has
    have pair:=BicycleCyclePair.cycles T1 B1
    have possibilities:k=target ∨ k=target+1:=by omega
    right
    rcases possibilities with same|same
    · simpa only [equal,same] using pair.2
    · have length:p1+t1=target:=by omega
      simpa only [length] using pair.1

#check cycle_or_bipartite
#print axioms cycle_or_bipartite
end Erdos556External.BicycleAdvance
