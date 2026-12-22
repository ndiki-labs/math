module
import all Odd24CycleOracle
import all Odd24BipartiteLatePaths9
import all TeamC49Assembly
import all Odd62ActualLayerStop
import all Odd24DegreeBook

namespace Erdos556External.Odd24LateDeparture

open SimpleGraph Erdos556 RamseyC9 ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

def BipartiteAdvance : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    97≤Fintype.card V → Fintype.card V≤193 →
    (∀ v,Odd24Ramp.minimumDegree 24 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd24LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    ∀ part : V→Bool,(∀ x y,G.Adj x y→part x≠part y) →
    ∀ {p : Nat} (P : Erdos556.OddWindows.Path G.Adj (p+1)),3≤p → p≤45 → PathExtension.Extends P

theorem from_family (advance : BipartiteAdvance) (oracle : CycleOracle) : TeamC49Assembly.LateDeparture := by
  intro colour sym c absence vertices distinct later minimum connected
  classical
  let V := {v : Fin 193 // v∈vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈vertices}
  let δ := Odd24Ramp.minimumDegree 24 vertices.length
  have card : Fintype.card V=vertices.length := family_order vertices distinct
  have order : 97≤Fintype.card V := by omega
  have upper : vertices.length≤193 := by
    have into : vertices⊆List.finRange 193 := fun _ _=>List.mem_finRange _
    simpa only [List.length_finRange] using distinct.length_le_of_subset into
  have maxOrder : Fintype.card V≤193 := by omega
  have books := Odd24DegreeBook.stock ⟨vertices.length,by omega⟩ later
  have enoughMargin : Fintype.card V+9≤4*δ := by rw [card];exact books.2
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn vertices v.val := by
      refine Eq.trans ?_ (family_degree _ vertices distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact minimum v.val v.property
  have conn (D : Set V) (few : D.ncard<Odd24LateRows.links vertices.length) : (G.induce Dᶜ).Connected :=
    connected D few
  have oracleDeg (v : V) : Odd24Ramp.minimumDegree 24 (Fintype.card V)≤degree G.Adj v := by
    rw [card]
    exact minDeg v
  have oracleConn (D : Set V) (few : D.ncard<Odd24LateRows.links (Fintype.card V)) :
      (G.induce Dᶜ).Connected := by
    rw [card] at few
    exact conn D few
  rcases oracle G order maxOrder oracleDeg oracleConn with ⟨part,proper⟩|cycle
  · let initial := sides vertices part
    refine ⟨initial,?_,sides_distinct vertices distinct part,sides_apart vertices part,?_,?_⟩
    · intro i j x hx y hy different target targetLower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides vertices part j y).mp hy
      let xH : V := ⟨x,vx⟩
      let yH : V := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      have atLeast := (Odd24LateRows.links_range vertices.length).1
      obtain ⟨P,first,last⟩ := Odd24BipartiteLatePaths9.exact_path G enoughMargin (by have h := books.1; omega) minDeg
        (fun D few=>conn D (few.trans_le (by omega))) part proper
        targetLower (by omega) xH yH (fun same=>different (congrArg Subtype.val same)) realParity
        (advance G order maxOrder oracleDeg oracleConn part proper)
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
    change 4*24-1≤(pool (sides vertices part)).length
    rw [sides_length]
    omega
  exfalso
  apply absence
  obtain ⟨rim,distinct,edges⟩ := cycle
  let e := Fintype.equivFin V
  let label : Fin (Fintype.card V) → Fin 193 := Subtype.val ∘ e.symm
  refine ⟨label ∘ rim,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

theorem ramsey (lateConnectivity : TeamC49Assembly.LateConnectivity) (advance : BipartiteAdvance) (oracle : CycleOracle) : RamseyProperty 49 193 :=
  TeamC49Assembly.ramsey lateConnectivity (from_family advance oracle)

#check ramsey
#print axioms ramsey
end Erdos556External.Odd24LateDeparture
