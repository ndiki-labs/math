module
import all Odd60RaisedRamp
import all Odd60CycleMargin31
import all Odd60BipartiteMargin20
import all Odd62ActualLayerStop

/-! A thirty-connected departure above the first exceptional order. -/
namespace Erdos556External.Odd60PostHeadMargin31

open SimpleGraph Erdos556 RamseyC9 Odd60RaisedRamp ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

theorem from_connected_core {m : Nat} (lo : 60≤m) (hi : m≤61)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (later : 4*m+1≤K.vertices.length)
    (stock : m+10≤Odd60RaisedRamp.minimumDegree m K.vertices.length)
    (density : K.vertices.length+31≤4*Odd60RaisedRamp.minimumDegree m K.vertices.length)
    (connected : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}
  let δ := Odd60RaisedRamp.minimumDegree m K.vertices.length
  have card : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have order : 4*m+1≤Fintype.card V := by omega
  have realDensity : Fintype.card V+31≤4*δ := by rw [card]; exact density
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ (family_degree _ K.vertices K.distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact K.minimum later v.val v.property
  rcases Odd60CycleMargin31.cycle_or_bipartite G lo hi order stock realDensity minDeg connected with ⟨part,proper⟩ | cycle
  · let initial := sides K.vertices part
    refine ⟨initial,?_,sides_distinct K.vertices K.distinct part,sides_apart K.vertices part,?_,?_⟩
    · intro i j x hx y hy different target targetLower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides K.vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides K.vertices part j y).mp hy
      let xH : V := ⟨x,vx⟩
      let yH : V := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      obtain ⟨P,first,last⟩ := Odd60BipartiteMargin20.exact_path G lo hi order (by omega) (by omega) minDeg (fun D few=>connected D (by omega)) part proper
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
end Erdos556External.Odd60PostHeadMargin31
