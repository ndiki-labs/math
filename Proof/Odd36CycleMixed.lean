module
public meta import Lean.PrivateName
import all Erdos556External.OddAdaptivePathAdvance
import all OddSevenCycleLossTwo
import all OddGeneralDeletionMargin
import all OddShortBicycle16

/-! Adapted for C125/C127 from Odd64Cycle (Christian Hissibini), private. The late ramp excludes odd cycles
from the bipartite alternative. The standard path runs in the actual
deleted graph and retains the original odd seed in both closures. -/
namespace Erdos556External.Odd36CycleMixed

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open PathExtension
open scoped Classical
set_option autoImplicit false

macro "odd36DeletedOrder%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "odd36NoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

macro "odd36VeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

def links (paid : Bool) : Nat := if paid then 25 else 26

def stockFloor (paid : Bool) : Nat := if paid then 53 else 45

def margin (paid : Bool) : Nat := if paid then 23 else 17

structure Advances : Prop where
  ordinaryShort : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    44≤δ → Fintype.card V+14≤4*δ → 140≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<24 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤16 → Extends P
  ordinaryWide : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    44≤δ → Fintype.card V+14≤4*δ → 140≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),17≤p → p≤70 → Extends P
  ordinaryPaid : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    52≤δ → Fintype.card V+20≤4*δ → 140≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<24 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),17≤p → p≤70 → Extends P
  triangleWide : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    43≤δ → Fintype.card V+12≤4*δ → 140≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<21 → (G.induce Dᶜ).Connected) →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤70 → Extends P
  trianglePaid : ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    51≤δ → Fintype.card V+18≤4*δ → 140≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<20 → (G.induce Dᶜ).Connected) →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤70 → Extends P

private theorem advance {V : Type} [Fintype V] {m δ t p : Nat} (G : SimpleGraph V) (paid : Bool)
    (steps : Advances) (lower : 36≤m) (upper : m≤36) (order : 4*m+1≤Fintype.card V)
    (stock : stockFloor paid≤δ) (surplus : Fintype.card V+margin paid≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links paid → (G.induce Sᶜ).Connected)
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
  have count : D.ncard=2*t-1 := odd36DeletedOrder% T
  have positive := T.positive
  have small := T.small
  have enoughStock : 45≤δ := by cases paid <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+17≤4*δ := by cases paid <;> simp [margin] at surplus <;> omega
  by_cases first : t=1
  · have conn : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected :=
      fun S size=>connected S (size.trans_le (by cases paid <;> decide))
    have retained := CoupledPathComponents.connected_after_deletion G
      (k := 24) (allowance := 1) conn D (by omega)
    have remaining (x : ↥(Dᶜ)) : δ-1≤degree (G.induce Dᶜ).Adj x := by
      have old := minimum x.val
      have lost := degree_after_deletion G D x
      omega
    apply B.nonextendible maximal
    by_cases smallPath : p≤16
    · exact steps.ordinaryShort (G.induce Dᶜ)
        (by omega) (by omega) (by omega) remaining retained B.standardDeleted B.long smallPath
    cases paid
    · have full := CoupledPathComponents.connected_after_deletion G
        (k := 25) (allowance := 1) connected D (by omega)
      exact steps.ordinaryWide (G.induce Dᶜ) (by omega) (by omega) (by omega) remaining full
        B.standardDeleted (by omega) (by omega)
    have paidStock : 53≤δ := stock
    have paidMargin : Fintype.card V+23≤4*δ := surplus
    exact steps.ordinaryPaid (G.induce Dᶜ) (by omega) (by omega) (by omega) remaining retained
      B.standardDeleted (by omega) (by omega)
  have remaining (x : ↥(Dᶜ)) : δ-2≤degree (G.induce Dᶜ).Adj x := by
    have old := minimum x.val
    have lost : degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+2 := by
      have cases : t=2 ∨ t=3 := by omega
      rcases cases with rfl|rfl
      · exact OddGeneralDeletionMargin.degree_loss T x
      exact OddSevenCycleLossTwo.degree_loss T x
    omega
  have free (x y z : ↥(Dᶜ)) (xy : (G.induce Dᶜ).Adj x y) (xz : (G.induce Dᶜ).Adj x z) :
      ¬(G.induce Dᶜ).Adj y z := odd36NoTriangle% G T (by omega) x.val y.val z.val xy xz
  apply B.nonextendible maximal
  cases paid
  · have retained := CoupledPathComponents.connected_after_deletion G
      (k:=21) (allowance:=5) connected D few
    exact steps.triangleWide (G.induce Dᶜ) (by omega) (by omega) (by omega) remaining retained free
      B.standardDeleted B.long (by omega)
  have retained := CoupledPathComponents.connected_after_deletion G
    (k:=20) (allowance:=5) connected D few
  have paidStock : 53≤δ := stock
  have paidMargin : Fintype.card V+23≤4*δ := surplus
  exact steps.trianglePaid (G.induce Dᶜ) (by omega) (by omega) (by omega) remaining retained free
    B.standardDeleted B.long (by omega)

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ : Nat} (G : SimpleGraph V) (paid : Bool)
    (steps : Advances) (lower : 36≤m) (upper : m≤36) (order : 4*m+1≤Fintype.card V)
    (stock : stockFloor paid≤δ)
    (surplus : Fintype.card V+margin paid≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links paid → (G.induce Sᶜ).Connected)
    :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  have enoughStock : 45≤δ := by cases paid <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+17≤4*δ := by cases paid <;> simp [margin] at surplus <;> omega
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    cases paid <;> simp [links] <;> omega
  obtain ⟨p,lengthBound,⟨B⟩⟩ := OddShortBicycle16.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G paid steps lower upper order stock surplus minimum connected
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
end Erdos556External.Odd36CycleMixed
