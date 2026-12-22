module
public meta import Lean.PrivateName
import all Erdos556External.OddAdaptivePathAdvance
import all OddSevenCycleLossTwo
import all OddGeneralDeletionMargin
import all OddShortBicycle15

/-! The C71 core uses three connectivity and degree regimes. -/
namespace Erdos556External.Odd34CycleMixed

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open PathExtension
open scoped Classical
set_option autoImplicit false

macro "odd35DeletedOrder%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "odd35NoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

macro "odd35VeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

inductive Mode where
  | wide | paid | peak

def links : Mode → Nat
  | .wide => 26
  | .paid => 25
  | .peak => 24

def stockFloor : Mode → Nat
  | .wide => 43
  | .paid => 52
  | .peak => 54

def margin : Mode → Nat
  | .wide => 15
  | .paid => 23
  | .peak => 37

structure Advances : Prop where
  ordinaryShort : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    42≤δ → Fintype.card V+12≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<24 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤16 → Extends P
  ordinaryWide : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    42≤δ → Fintype.card V+12≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),17≤p → p≤66 → Extends P
  ordinaryPaid : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    51≤δ → Fintype.card V+20≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<24 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),17≤p → p≤66 → Extends P
  triangleWide : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    41≤δ → Fintype.card V+10≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<21 → (G.induce Dᶜ).Connected) →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤65 → Extends P
  trianglePaid : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    50≤δ → Fintype.card V+18≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<20 → (G.induce Dᶜ).Connected) →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤65 → Extends P
  ordinaryPeak : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    53≤δ → Fintype.card V+34≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<23 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤66 → Extends P
  trianglePeak : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    52≤δ → Fintype.card V+32≤4*δ → 132≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<19 → (G.induce Dᶜ).Connected) →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤65 → Extends P

private theorem advance {V : Type} [Fintype V] {m δ t p : Nat} (G : SimpleGraph V) (mode : Mode)
    (steps : Advances) (lower : 34≤m) (upper : m≤34) (order : 4*m+1≤Fintype.card V)
    (stock : stockFloor mode≤δ) (surplus : Fintype.card V+margin mode≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links mode → (G.induce Sᶜ).Connected)
    (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<2*m+1) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D := T.deleted
  have few : D.ncard≤5 := T.deleted_few
  have complement := complement_order D
  have count : D.ncard=2*t-1 := odd35DeletedOrder% T
  have positive := T.positive
  have small := T.small
  have enoughStock : 43≤δ := by cases mode <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+15≤4*δ := by cases mode <;> simp [margin] at surplus <;> omega
  by_cases first : t=1
  · have remaining (x : ↥(Dᶜ)) : δ-1≤degree (G.induce Dᶜ).Adj x := by
      have old := minimum x.val
      have lost := degree_after_deletion G D x
      omega
    apply B.nonextendible maximal
    cases mode
    · have full := CoupledPathComponents.connected_after_deletion G
        (k:=25) (allowance:=1) connected D (by omega)
      by_cases short : p≤16
      · exact steps.ordinaryShort (G.induce Dᶜ) (by omega) (by omega) (by omega)
          remaining (fun S few=>full S (by omega)) B.standardDeleted B.long short
      exact steps.ordinaryWide (G.induce Dᶜ) (by omega) (by omega) (by omega)
        remaining full B.standardDeleted (by omega) (by omega)
    · have retained := CoupledPathComponents.connected_after_deletion G
        (k:=24) (allowance:=1) connected D (by omega)
      have paidStock : 52≤δ := stock
      have paidMargin : Fintype.card V+23≤4*δ := surplus
      by_cases short : p≤16
      · exact steps.ordinaryShort (G.induce Dᶜ) (by omega) (by omega) (by omega)
          remaining retained B.standardDeleted B.long short
      exact steps.ordinaryPaid (G.induce Dᶜ) (by omega) (by omega) (by omega)
        remaining retained B.standardDeleted (by omega) (by omega)
    · have retained := CoupledPathComponents.connected_after_deletion G
        (k:=23) (allowance:=1) connected D (by omega)
      have peakStock : 54≤δ := stock
      have peakMargin : Fintype.card V+37≤4*δ := surplus
      exact steps.ordinaryPeak (G.induce Dᶜ) (by omega) (by omega) (by omega)
        remaining retained B.standardDeleted B.long (by omega)
  have remaining (x : ↥(Dᶜ)) : δ-2≤degree (G.induce Dᶜ).Adj x := by
    have old := minimum x.val
    have lost : degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+2 := by
      have cases : t=2 ∨ t=3 := by omega
      rcases cases with rfl|rfl
      · exact OddGeneralDeletionMargin.degree_loss T x
      exact OddSevenCycleLossTwo.degree_loss T x
    omega
  have free (x y z : ↥(Dᶜ)) (xy : (G.induce Dᶜ).Adj x y) (xz : (G.induce Dᶜ).Adj x z) :
      ¬(G.induce Dᶜ).Adj y z := odd35NoTriangle% G T (by omega) x.val y.val z.val xy xz
  apply B.nonextendible maximal
  cases mode
  · have retained := CoupledPathComponents.connected_after_deletion G
      (k:=21) (allowance:=5) connected D few
    exact steps.triangleWide (G.induce Dᶜ) (by omega) (by omega) (by omega)
      remaining retained free B.standardDeleted B.long (by omega)
  · have retained := CoupledPathComponents.connected_after_deletion G
      (k:=20) (allowance:=5) connected D few
    have paidStock : 52≤δ := stock
    have paidMargin : Fintype.card V+23≤4*δ := surplus
    exact steps.trianglePaid (G.induce Dᶜ) (by omega) (by omega) (by omega)
      remaining retained free B.standardDeleted B.long (by omega)
  · have retained := CoupledPathComponents.connected_after_deletion G
      (k:=19) (allowance:=5) connected D few
    have peakStock : 54≤δ := stock
    have peakMargin : Fintype.card V+37≤4*δ := surplus
    exact steps.trianglePeak (G.induce Dᶜ) (by omega) (by omega) (by omega)
      remaining retained free B.standardDeleted B.long (by omega)

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (steps : Advances) (lower : 34≤m) (upper : m≤34) (order : 4*m+1≤Fintype.card V)
    (stock : stockFloor mode≤δ)
    (surplus : Fintype.card V+margin mode≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links mode → (G.induce Sᶜ).Connected)
    :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  have enoughStock : 43≤δ := by cases mode <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+15≤4*δ := by cases mode <;> simp [margin] at surplus <;> omega
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    cases mode <;> simp [links] <;> omega
  obtain ⟨p,lengthBound,⟨B⟩⟩ := OddShortBicycle15.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G mode steps lower upper order stock surplus minimum connected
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

#check cycle_or_bipartite
#print axioms cycle_or_bipartite
end Erdos556External.Odd34CycleMixed
