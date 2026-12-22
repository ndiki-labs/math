module
import all Erdos556External.OddAdaptivePathAdvance

/-! Christian Hissibini, private. The highly connected adaptive-ramp core
either is bipartite or contains the exact forbidden odd cycle. The
standard bicycle path is advanced in the genuine deleted graph. -/
namespace Erdos556External.OddAdaptiveBicycle

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
universe u
set_option autoImplicit false

private theorem advance {V : Type u} [Fintype V] {m b δ t p : Nat}
    (G : SimpleGraph V) (large : 87≤m) (offset : 11≤b) (upper : m≤8*b+7)
    (minimum : ∀ v,δ≤degree G.Adj v) (order : 4*m+1≤Fintype.card V)
    (ramp : (Fintype.card V+3)/4+b≤δ)
    (connected : ∀ S : Set V,S.ncard<30 → (G.induce Sᶜ).Connected)
    (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<2*m+1) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D := T.deleted
  have few : D.ncard≤5 := T.deleted_few
  have minimum' : ∀ v : ↥(Dᶜ),δ-D.ncard≤degree (G.induce Dᶜ).Adj v := by
    intro v
    have old := minimum v.val
    have dropped := degree_after_deletion G D v
    omega
  have complement := complement_order D
  have connected' := CoupledPathComponents.connected_after_deletion G
    (k := 25) (allowance := 5) connected D few
  have positive := T.positive
  exact B.nonextendible maximal
    (OddAdaptivePathAdvance.«extends» (G.induce Dᶜ) minimum' large offset upper
      (by omega) (by omega) (by omega) (by omega) connected' B.standardDeleted B.long)

theorem cycle_or_bipartite {V : Type u} [Fintype V] {m b δ : Nat}
    (G : SimpleGraph V) (large : 87≤m) (offset : 11≤b) (upper : m≤8*b+7)
    (minimum : ∀ v,δ≤degree G.Adj v) (order : 4*m+1≤Fintype.card V)
    (ramp : (Fintype.card V+3)/4+b≤δ)
    (connected : ∀ S : Set V,S.ncard<30 → (G.induce Sᶜ).Connected) :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,short,⟨B⟩⟩ := ModerateOddSeed.short_bicycle G minimum (by omega)
    (fun S small => connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G large offset upper minimum order ramp connected
      T' B' (by omega)
    exact ⟨d,one,two,by simpa only [same] using after⟩
  obtain ⟨n,low,high,witness⟩ := BicycleAdvance.reach_window successor initial initialUpper
  obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
  have pair := BicycleCyclePair.cycles T' B'
  have final : n=2*m+1 ∨ n=2*m+2 := by omega
  right
  rcases final with exactSize | nextSize
  · simpa only [same,exactSize] using pair.2
  · have corrected : p'+t'=2*m+1 := by omega
    simpa only [corrected] using pair.1

#print axioms cycle_or_bipartite

end Erdos556External.OddAdaptiveBicycle
