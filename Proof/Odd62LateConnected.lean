module
public meta import Lean.PrivateName
import all Odd62Ramp
import all Odd64Cycle
import all Odd64BipartitePaths

/-! For a ramplow core with at least 265 vertices and the thirty-way
connectivity, the checked C129 extension advances a bicycle only as
far as the shorter target. The same extension supplies the endpoint
paths if the graph is bipartite. -/
namespace Erdos556External.Odd62LateConnected

open SimpleGraph Erdos556 RamseyC9 Odd62Ramp ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

macro "odd64CycleAdvance%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd64Cycle `Erdos556External.Odd64Cycle.advance))

private theorem cycle_or_bipartite {V : Type} [Fintype V] {δ target : Nat}
    (G : SimpleGraph V) (lower : 14≤target) (upper : target≤129)
    (order : 257≤Fintype.card V) (stock : 75≤δ) (surplus : Fintype.card V+32≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<30 → (G.induce Sᶜ).Connected) :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength target := by
  classical
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,short,⟨B⟩⟩ := OddRamp76Seed.short_bicycle G minimum (by omega) (by omega)
    (fun S few=>connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤target+1 := by have small := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<target →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := odd64CycleAdvance% G (show 64≤(64 : Nat) by decide) (by decide)
      (by omega) (by omega) surplus minimum connected T' B' (by omega)
    exact ⟨d,one,two,by simpa only [same] using after⟩
  obtain ⟨n,low,high,witness⟩ := BicycleAdvance.reach_window successor initial initialUpper
  obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
  have pair := BicycleCyclePair.cycles T' B'
  have final : n=target ∨ n=target+1 := by omega
  right
  rcases final with exactSize | nextSize
  · simpa only [same,exactSize] using pair.2
  · have corrected : p'+t'=target := by omega
    simpa only [corrected] using pair.1

theorem from_connected_core {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 265≤K.vertices.length)
    (connected : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}
  let δ := (K.vertices.length+3)/4+8
  have card : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have stock : 75≤δ := by dsimp only [δ];omega
  have order : 257≤Fintype.card V := by omega
  have density : Fintype.card V+32≤4*δ := by dsimp only [δ];omega
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ (family_degree _ K.vertices K.distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    have found := K.minimum (by omega) v.val v.property
    have excess : Odd62Ramp.surplus m K.vertices.length=8 := by
      unfold Odd62Ramp.surplus
      split_ifs <;> omega
    rw [excess] at found
    exact found
  rcases cycle_or_bipartite G (target:=2*m+1) (by omega) (by omega)
    order stock density minDeg connected with ⟨part,proper⟩ | cycle
  · let initial := sides K.vertices part
    refine ⟨initial,?_,sides_distinct K.vertices K.distinct part,sides_apart K.vertices part,?_,?_⟩
    · intro i j x hx y hy different target targetLower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides K.vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides K.vertices part j y).mp hy
      let xH : V := ⟨x,vx⟩
      let yH : V := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      obtain ⟨P,first,last⟩ := Odd64BipartitePaths.exact_path G (m:=64) (by decide) (by decide)
        (by omega) (by omega) density minDeg (fun D few=>connected D (by omega)) part proper
        targetLower (by omega) xH yH (fun same=>different (congrArg Subtype.val same)) realParity
      exact ⟨{
        path := {
          vertex := fun k => (P.vertex k).val
          injective := fun _ _ same => P.injective (Subtype.ext same)
          step := fun k => (P.step k).2 }
        starts := congrArg Subtype.val first
        ends := congrArg Subtype.val last
        inside := fun k => sides_cover K.vertices part (P.vertex k) }⟩
    · intro i x hx y hy different edge
      obtain ⟨vx,lx⟩ := (mem_sides K.vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides K.vertices part i y).mp hy
      have actual : G.Adj ⟨x,vx⟩ ⟨y,vy⟩ := ⟨different,edge⟩
      exact proper _ _ actual (lx.trans ly.symm)
    change 4*m-1≤(pool (sides K.vertices part)).length
    rw [sides_length]
    have lower := K.lower
    omega
  exfalso
  apply absence
  obtain ⟨vertices,distinct,edges⟩ := cycle
  let e := Fintype.equivFin V
  let label : Fin (Fintype.card V) → Fin (8*m+1) := Subtype.val ∘ e.symm
  refine ⟨label ∘ vertices,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

#print axioms from_connected_core
end Erdos556External.Odd62LateConnected
