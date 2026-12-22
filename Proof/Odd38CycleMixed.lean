module
public meta import Lean.PrivateName
import all Odd38UniformOrdinaryAdvance16
import all Odd38LongOrdinaryAdvance20
import all Odd38PathThirteen16
import all OddPathTwelve16
import all Erdos556External.OddAdaptivePathAdvance
import all OddSevenCycleLossTwo
import all Odd38TriangleAdvanceWide
import all Odd38TriangleAdvancePaid
import all OddGeneralDeletionMargin
import all OddShortBicycle19

/-! Adapted for C125/C127 from Odd64Cycle (Christian Hissibini), private. The late ramp excludes odd cycles
from the bipartite alternative. The standard path runs in the actual
deleted graph and retains the original odd seed in both closures. -/
namespace Erdos556External.Odd38CycleMixed

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open PathExtension
open scoped Classical
set_option autoImplicit false

macro "odd38DeletedOrder%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "odd38NoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

macro "odd38VeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

def links (paid : Bool) : Nat := if paid then 25 else 26

def stockFloor (paid : Bool) : Nat := if paid then 55 else 47

def margin (paid : Bool) : Nat := if paid then 23 else 19

private theorem short_ordinary {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (short : Odd39CloseDetour16.ShortDetours) (lower : 38≤m)
    (stock : m+7≤δ) (density : Fintype.card V+16≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<24 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤16) : Extends P := by
  by_cases low : p≤11
  · exact odd38VeryShort% G minimum (by omega) (by omega) P start
  by_cases twelve : p=12
  · subst p
    exact OddPathTwelve16.extend G minimum (by omega) density P
  exact Odd38PathThirteen16.extend G short lower (Or.inl (rfl : 3=3))
    (by omega) density ambient minimum connected P (by omega) (by omega)

private theorem advance {V : Type} [Fintype V] {m δ t p : Nat} (G : SimpleGraph V) (paid : Bool)
    (short : Odd39CloseDetour16.ShortDetours) (lower : 38≤m) (upper : m≤38) (order : 4*m+1≤Fintype.card V)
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
  have count : D.ncard=2*t-1 := odd38DeletedOrder% T
  have positive := T.positive
  have small := T.small
  have enoughStock : 47≤δ := by cases paid <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+19≤4*δ := by cases paid <;> simp [margin] at surplus <;> omega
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
    · exact short_ordinary (G.induce Dᶜ) short lower
        (by omega) (by omega) (by omega) remaining retained B.standardDeleted B.long smallPath
    cases paid
    · have full := CoupledPathComponents.connected_after_deletion G
        (k := 25) (allowance := 1) connected D (by omega)
      exact Odd38UniformOrdinaryAdvance16.extend (G.induce Dᶜ) short
        lower upper (by omega) (by omega) (by omega) (by omega) remaining full B.standardDeleted (by omega)
    have paidStock : 55≤δ := stock
    have paidMargin : Fintype.card V+23≤4*δ := surplus
    exact Odd38LongOrdinaryAdvance20.extend (G.induce Dᶜ) short lower upper
      (by omega) (by omega) (by omega) (by omega) remaining retained B.standardDeleted (by omega)
  have remaining (x : ↥(Dᶜ)) : δ-2≤degree (G.induce Dᶜ).Adj x := by
    have old := minimum x.val
    have lost : degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+2 := by
      have cases : t=2 ∨ t=3 := by omega
      rcases cases with rfl|rfl
      · exact OddGeneralDeletionMargin.degree_loss T x
      exact OddSevenCycleLossTwo.degree_loss T x
    omega
  have free (x y z : ↥(Dᶜ)) (xy : (G.induce Dᶜ).Adj x y) (xz : (G.induce Dᶜ).Adj x z) :
      ¬(G.induce Dᶜ).Adj y z := odd38NoTriangle% G T (by omega) x.val y.val z.val xy xz
  apply B.nonextendible maximal
  cases paid
  · have retained := CoupledPathComponents.connected_after_deletion G
      (k:=21) (allowance:=5) connected D few
    exact Odd38TriangleAdvanceWide.extend (G.induce Dᶜ)
      lower (by omega) (by omega) (by omega) (by omega) (by omega) remaining retained free
      B.standardDeleted B.long
  have retained := CoupledPathComponents.connected_after_deletion G
    (k:=20) (allowance:=5) connected D few
  have paidStock : 55≤δ := stock
  have paidMargin : Fintype.card V+23≤4*δ := surplus
  exact Odd38TriangleAdvancePaid.extend (G.induce Dᶜ)
    lower (by omega) (by omega) (by omega) (by omega) (by omega) remaining retained free
    B.standardDeleted B.long

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ : Nat} (G : SimpleGraph V) (paid : Bool)
    (short : Odd39CloseDetour16.ShortDetours) (lower : 38≤m) (upper : m≤38) (order : 4*m+1≤Fintype.card V)
    (stock : stockFloor paid≤δ)
    (surplus : Fintype.card V+margin paid≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links paid → (G.induce Sᶜ).Connected)
    :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  have enoughStock : 47≤δ := by cases paid <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+19≤4*δ := by cases paid <;> simp [margin] at surplus <;> omega
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    cases paid <;> simp [links] <;> omega
  obtain ⟨p,lengthBound,⟨B⟩⟩ := OddShortBicycle19.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G paid short lower upper order stock surplus minimum connected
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
end Erdos556External.Odd38CycleMixed
