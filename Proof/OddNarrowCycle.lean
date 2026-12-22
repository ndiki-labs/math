module
public meta import Lean.PrivateName
import all OddFlexibleAdvance
import all OddNarrowTriangleAdvance
import all OddGeneralDeletionMargin
import all Erdos556External.OddRamp76Seed

/-! Adapted for C125/C127 from Odd64Cycle (Christian Hissibini), private. The late ramp excludes odd cycles
from the bipartite alternative. The standard path runs in the actual
deleted graph and retains the original odd seed in both closures. -/
namespace Erdos556External.OddNarrowCycle

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open OddNarrowRoutes
open scoped Classical
set_option autoImplicit false

macro "narrowDeletedOrder%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.deleted_count))
macro "narrowNoTriangle%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddGeneralDeletionMargin
    `Erdos556External.OddGeneralDeletionMargin.no_triangle))

private theorem advance {V : Type} [Fintype V] {m δ t p : Nat} (G : SimpleGraph V)
    (lower : 48≤m) (upper : m≤49) (order : 4*m+1≤Fintype.card V)
    (stock : m+10≤δ) (surplus : Fintype.card V+24≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links m → (G.induce Sᶜ).Connected)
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
  obtain ⟨degreeFloor,remaining,dense,short⟩ :=
    OddGeneralDeletionMargin.after_deletion (required:=m+7) T (by omega) surplus minimum
  have positive := T.positive
  by_cases first : t=1
  · have count : D.ncard=2*t-1 := narrowDeletedOrder% T
    have conn : ∀ S : Set V,S.ncard<26 → (G.induce Sᶜ).Connected :=
      fun S size => connected S (size.trans_le (link_floor m))
    have retained := CoupledPathComponents.connected_after_deletion G
      (k := 25) (allowance := 1) conn D (by omega)
    exact B.nonextendible maximal (OddFlexibleAdvance.extend (G.induce Dᶜ)
      (by omega) (by omega) (by omega) degreeFloor dense (by omega) remaining retained short
      B.standardDeleted B.long)
  have retained := CoupledPathComponents.connected_after_deletion G
    (k := routes m) (allowance := 5) connected D few
  have free (x y z : ↥(Dᶜ)) (xy : (G.induce Dᶜ).Adj x y) (xz : (G.induce Dᶜ).Adj x z) :
      ¬(G.induce Dᶜ).Adj y z := narrowNoTriangle% G T (by omega) x.val y.val z.val xy xz
  exact B.nonextendible maximal (OddNarrowTriangleAdvance.extend (G.induce Dᶜ)
    lower upper (by omega) degreeFloor dense (by omega) remaining retained free
    B.standardDeleted B.long)

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ : Nat} (G : SimpleGraph V)
    (lower : 48≤m) (upper : m≤49) (order : 4*m+1≤Fintype.card V)
    (stock : m+10≤δ)
    (surplus : Fintype.card V+24≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<links m → (G.induce Sᶜ).Connected)
    :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    have floor := link_floor m
    omega
  obtain ⟨p,short,⟨B⟩⟩ := OddRamp76Seed.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G lower upper order stock surplus minimum connected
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
end Erdos556External.OddNarrowCycle
