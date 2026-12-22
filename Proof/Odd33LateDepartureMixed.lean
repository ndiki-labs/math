module
import all Odd33CycleMixed
import all Odd33BipartiteLatePaths14
import all Odd62ActualLayerStop

/-! Departure from any actual induced colour family with the stated connectivity and degree. -/
namespace Erdos556External.Odd33LateDepartureMixed

open SimpleGraph Erdos556 RamseyC9 ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open Odd33CycleMixed
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

theorem from_family {m δ : Nat} (mode : Mode) (steps : Advances) (lo : 33≤m) (hi : m≤33)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (vertices : List (Fin (8*m+1))) (distinct : vertices.Nodup) (later : 4*m+1≤vertices.length)
    (ambient : ambientFloor mode≤vertices.length)
    (stock : stockFloor mode≤δ) (density : vertices.length+margin mode≤4*δ)
    (minimum : ∀ v∈vertices,δ≤(colourGraph colour sym c).degreeIn vertices v)
    (connected : ∀ D : Set {v : Fin (8*m+1) // v∈vertices},D.ncard<links mode →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈vertices}).induce Dᶜ).Connected) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  classical
  let V := {v : Fin (8*m+1) // v∈vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈vertices}
  have card : Fintype.card V=vertices.length := family_order vertices distinct
  have order : 4*m+1≤Fintype.card V := by omega
  have modeOrder : ambientFloor mode≤Fintype.card V := by rw [card]; exact ambient
  have realDensity : Fintype.card V+margin mode≤4*δ := by rw [card]; exact density
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn vertices v.val := by
      refine Eq.trans ?_ (family_degree _ vertices distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact minimum v.val v.property
  have enoughStock : 42≤δ := by cases mode <;> simp [stockFloor] at stock <;> omega
  have enoughMargin : Fintype.card V+14≤4*δ := by cases mode <;> simp [margin] at realDensity <;> omega
  rcases Odd33CycleMixed.cycle_or_bipartite G mode steps lo hi modeOrder stock realDensity minDeg connected with ⟨part,proper⟩ | cycle
  · let initial := sides vertices part
    refine ⟨initial,?_,sides_distinct vertices distinct part,sides_apart vertices part,?_,?_⟩
    · intro i j x hx y hy different target targetLower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides vertices part j y).mp hy
      let xH : V := ⟨x,vx⟩
      let yH : V := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      obtain ⟨P,first,last⟩ := Odd33BipartiteLatePaths14.exact_path (m:=m) G (by omega) (by omega) order (by omega) (by omega) minDeg (fun D few=>connected D (few.trans_le (by cases mode <;> decide))) part proper
        targetLower (by omega) xH yH (fun same=>different (congrArg Subtype.val same)) realParity
      exact ⟨{
        path := {
          vertex := fun k => (P.vertex k).val
          injective := fun _ _ same => P.injective (Subtype.ext same)
          step := fun k => (P.step k).2 }
        starts := congrArg Subtype.val first
        ends := congrArg Subtype.val last
        inside := fun k => sides_cover vertices part (P.vertex k) }⟩
    · intro i x hx y hy different edge
      obtain ⟨vx,lx⟩ := (mem_sides vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides vertices part i y).mp hy
      have actual : G.Adj ⟨x,vx⟩ ⟨y,vy⟩ := ⟨different,edge⟩
      exact proper _ _ actual (lx.trans ly.symm)
    change 4*m-1≤(pool (sides vertices part)).length
    rw [sides_length]
    omega
  exfalso
  apply absence
  obtain ⟨vertices,distinct,edges⟩ := cycle
  let e := Fintype.equivFin V
  let label : Fin (Fintype.card V) → Fin (8*m+1) := Subtype.val ∘ e.symm
  refine ⟨label ∘ vertices,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

#print axioms from_family
end Erdos556External.Odd33LateDepartureMixed
