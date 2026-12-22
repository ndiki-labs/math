module
import all Odd32BipartiteLatePaths14
import all TeamC65Assembly
import all Odd62ActualLayerStop

namespace Erdos556External.Odd32LateDeparture

open SimpleGraph Erdos556 RamseyC9 ActualCoreComponents
open Erdos556.OddWindows GraphBicycles ActualOddBase BipartiteLayerTransport
open TwoPathExtension (degree)
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

def CycleOracle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    129≤Fintype.card V → Fintype.card V≤257 →
    (∀ v,Odd32Ramp.minimumDegree 32 (Fintype.card V)≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd32LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) →
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 65

theorem from_family (oracle : CycleOracle) : TeamC65Assembly.LateDeparture := by
  intro colour sym c absence vertices distinct later minimum connected
  classical
  let V := {v : Fin 257 // v∈vertices}
  let G : SimpleGraph V :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈vertices}
  let δ := Odd32Ramp.minimumDegree 32 vertices.length
  have card : Fintype.card V=vertices.length := family_order vertices distinct
  have order : 129≤Fintype.card V := by omega
  have upper : vertices.length≤257 := by
    have into : vertices⊆List.finRange 257 := fun _ _=>List.mem_finRange _
    simpa only [List.length_finRange] using distinct.length_le_of_subset into
  have maxOrder : Fintype.card V≤257 := by omega
  have books := Odd32Numbers.stock ⟨vertices.length,by omega⟩ later
  have enoughStock : 41≤δ := by
    have bound := books.1
    change (if Odd32LateRows.peakBand vertices.length then 47
      else if Odd32LateRows.higherBand vertices.length then 46
      else if Odd32LateRows.paidBand vertices.length then 46 else 41)≤δ at bound
    split_ifs at bound <;> omega
  have enoughMargin : Fintype.card V+14≤4*δ := by
    have bound := books.2
    change vertices.length+(if Odd32LateRows.peakBand vertices.length then 19
      else if Odd32LateRows.higherBand vertices.length then 19
      else if Odd32LateRows.paidBand vertices.length then 17 else 14)≤4*δ at bound
    split_ifs at bound <;> omega
  have minDeg (v : V) : δ≤degree G.Adj v := by
    have same : degree G.Adj v=(colourGraph colour sym c).degreeIn vertices v.val := by
      refine Eq.trans ?_ (family_degree _ vertices distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact minimum v.val v.property
  have conn (D : Set V) (few : D.ncard<Odd32LateRows.links vertices.length) : (G.induce Dᶜ).Connected :=
    connected D few
  have oracleDeg (v : V) : Odd32Ramp.minimumDegree 32 (Fintype.card V)≤degree G.Adj v := by
    rw [card]
    exact minDeg v
  have oracleConn (D : Set V) (few : D.ncard<Odd32LateRows.links (Fintype.card V)) :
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
      have atLeast : 23≤Odd32LateRows.links vertices.length := by
        unfold Odd32LateRows.links
        split_ifs <;> omega
      obtain ⟨P,first,last⟩ := Odd32BipartiteLatePaths14.exact_path (m:=32)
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
    change 4*32-1≤(pool (sides vertices part)).length
    rw [sides_length]
    omega
  exfalso
  apply absence
  obtain ⟨rim,distinct,edges⟩ := cycle
  let e := Fintype.equivFin V
  let label : Fin (Fintype.card V) → Fin 257 := Subtype.val ∘ e.symm
  refine ⟨label ∘ rim,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

theorem ramsey (oracle : CycleOracle) : RamseyProperty 65 257 :=
  TeamC65Assembly.ramsey (from_family oracle)

#check ramsey
#print axioms ramsey
end Erdos556External.Odd32LateDeparture
