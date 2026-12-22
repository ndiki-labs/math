module
import all Odd31CycleOracle
import all Odd31BipartiteLatePaths13
import all TeamC63Assembly
import all Odd62ActualLayerStop

namespace Erdos556External.Odd31LateDeparture

open SimpleGraph Erdos556 RamseyC9 ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

theorem from_family (oracle : CycleOracle) : TeamC63Assembly.LateDeparture := by
  intro colour sym c absence vertices distinct later minimum connected
  classical
  let V := {v : Fin 249 // v∈vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈vertices}
  let δ := Odd31Ramp.minimumDegree 31 vertices.length
  have card : Fintype.card V=vertices.length := family_order vertices distinct
  have order : 125≤Fintype.card V := by omega
  have upper : vertices.length≤249 := by
    have into : vertices⊆List.finRange 249 := fun _ _=>List.mem_finRange _
    simpa only [List.length_finRange] using distinct.length_le_of_subset into
  have maxOrder : Fintype.card V≤249 := by omega
  have books := Odd31Numbers.stock ⟨vertices.length,by omega⟩ later
  have enoughStock : 40≤δ := books.1
  have enoughMargin : Fintype.card V+13≤4*δ := by rw [card];exact books.2
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn vertices v.val := by
      refine Eq.trans ?_ (family_degree _ vertices distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact minimum v.val v.property
  have conn (D : Set V) (few : D.ncard<Odd31LateRows.links vertices.length) : (G.induce Dᶜ).Connected :=
    connected D few
  have oracleDeg (v : V) : Odd31Ramp.minimumDegree 31 (Fintype.card V)≤degree G.Adj v := by
    rw [card]
    exact minDeg v
  have oracleConn (D : Set V) (few : D.ncard<Odd31LateRows.links (Fintype.card V)) :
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
      have atLeast : 22≤Odd31LateRows.links vertices.length := by
        unfold Odd31LateRows.links
        split_ifs <;> omega
      obtain ⟨P,first,last⟩ := Odd31BipartiteLatePaths13.exact_path (m:=31)
        G (by decide) (by decide) order enoughStock enoughMargin minDeg
        (fun D few=>conn D (few.trans_le atLeast)) part proper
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
    change 4*31-1≤(pool (sides vertices part)).length
    rw [sides_length]
    omega
  exfalso
  apply absence
  obtain ⟨rim,distinct,edges⟩ := cycle
  let e := Fintype.equivFin V
  let label : Fin (Fintype.card V) → Fin 249 := Subtype.val ∘ e.symm
  refine ⟨label ∘ rim,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

theorem ramsey (oracle : CycleOracle) : RamseyProperty 63 249 :=
  TeamC63Assembly.ramsey (from_family oracle)

#check ramsey
#print axioms ramsey
end Erdos556External.Odd31LateDeparture
