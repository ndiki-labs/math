module
import all Erdos556External.VariableHereditaryCore
import all Erdos556External.ModerateBipartitePaths
import all Erdos556External.ActualInitialPaths

/-! Private candidate, Christian Hissibini. The actual variable-ramp core
is recruited from the colouring. If it is bipartite, all exact initial
paths and the actual independent side lists are constructed. The remaining
nonbipartite case is returned explicitly, not assumed discharged. No new
support admission or universal coupled-order closure is claimed here. -/
namespace Erdos556External.VariableInitialPaths
open Erdos556 Erdos556.OddWindows
open ActualCoreComponents BipartiteLayerTransport
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
open scoped Classical
set_option autoImplicit false

def coreGraph {m C N:Nat} {colour:EdgeColouring N}
    {symmetric:∀x y,colour x y=colour y x} {blue:Fin 3}
    (H:VariableHereditaryCore.Core m C colour symmetric blue):
    SimpleGraph {v:Fin N // v∈H.vertices}:=
  (InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
    {v|v∈H.vertices}

def InitialData {N m:Nat} (colour:EdgeColouring N) (blue:Fin 3):Prop:=
  ∃initial:Bool → List (Fin N),
    ExactPaths (fun x y=>colour x y=blue) initial 6 (2*m-1) ∧
    (∀i,(initial i).Nodup) ∧
    (∀i,∀x∈initial i,∀y∈initial (!i),x≠y) ∧
    (∀i,∀x∈initial i,∀y∈initial i,x≠y → colour x y≠blue) ∧
    4*m+1 ≤ (pool initial).length

theorem forCore {m N:Nat} (large:291 ≤ m)
    (colour:EdgeColouring N) (symmetric:∀x y,colour x y=colour y x) (blue:Fin 3)
    (H:VariableHereditaryCore.Core m (VariableHereditaryCore.offset m) colour symmetric blue)
    (part:{v:Fin N // v∈H.vertices} → Bool)
    (proper:∀x y,(coreGraph H).Adj x y → part x≠part y):
    InitialData (m:=m) colour blue := by
  classical
  let initial:=sides H.vertices part
  refine ⟨initial,?_,sides_distinct H.vertices H.distinct part,
    sides_apart H.vertices part,?_,?_⟩
  · let δ:=(H.vertices.length+3)/4+(VariableHereditaryCore.offset m+1)
    have minimum:∀x,δ ≤ TwoPathExtension.degree (coreGraph H).Adj x := by
      intro x
      have same:TwoPathExtension.degree (coreGraph H).Adj x=
          TwoPathExtension.degree
            ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
              {v|v∈H.vertices}).Adj x:=Fintype.card_congr (Equiv.refl _)
      rw [same,family_degree _ H.vertices H.distinct x]
      exact H.minimum x.val x.property
    have order:=family_order H.vertices H.distinct
    have orderLower:4*m+1 ≤ Fintype.card {v:Fin N // v∈H.vertices}:=by rw [order];exact H.lower
    have ramp:(Fintype.card {v:Fin N // v∈H.vertices}+3)/4+((m-5)/6+1) ≤ δ := by
      rw [order]
      exact Nat.le_refl _
    intro i j x memberX y memberY different target lower upper parity
    obtain ⟨hx,labelX⟩:=(mem_sides H.vertices part i x).mp memberX
    obtain ⟨hy,labelY⟩:=(mem_sides H.vertices part j y).mp memberY
    let xH:{v:Fin N // v∈H.vertices}:=⟨x,hx⟩
    let yH:{v:Fin N // v∈H.vertices}:=⟨y,hy⟩
    have actualParity:BipartiteLayerTransport.parity (part xH) (part yH) target := by
      simpa only [xH,yH,labelX,labelY] using parity
    obtain ⟨P,first,last⟩:=ModerateBipartitePaths.of_variable_coupled_ramp
      (coreGraph H) large minimum orderLower ramp part proper lower upper xH yH
      (by intro same;exact different (congrArg Subtype.val same)) actualParity
    refine ⟨{
      path:={
        vertex:=fun k=>(P.vertex k).val
        injective:=by intro s t same;exact P.injective (Subtype.ext same)
        step:=by intro k;exact (P.step k).2 }
      starts:=congrArg Subtype.val first
      ends:=congrArg Subtype.val last
      inside:=fun k=>sides_cover H.vertices part (P.vertex k) }⟩
  · intro i x memberX y memberY different blueEdge
    obtain ⟨hx,labelX⟩:=(mem_sides H.vertices part i x).mp memberX
    obtain ⟨hy,labelY⟩:=(mem_sides H.vertices part i y).mp memberY
    have edge:(coreGraph H).Adj ⟨x,hx⟩ ⟨y,hy⟩:=⟨different,blueEdge⟩
    exact proper _ _ edge (labelX.trans labelY.symm)
  · change 4*m+1 ≤ (pool (sides H.vertices part)).length
    rw [sides_length]
    exact H.lower

/-- Recruitment from every counterexample; the nonbipartite alternative is
an explicit remaining branch, rather than an unproved premise hidden in data. -/
theorem recruit_or_nonbipartite {m:Nat} (large:291 ≤ m)
    (colour:EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤ (RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
    ∃H:VariableHereditaryCore.Core m (VariableHereditaryCore.offset m) colour symmetric blue,
      InitialData (m:=m) colour blue ∨
        ¬∃part:{v:Fin (8*m+1) // v∈H.vertices} → Bool,
          ∀x y,(coreGraph H).Adj x y → part x≠part y := by
  classical
  obtain ⟨blue,density,⟨H⟩⟩:=VariableHereditaryCore.recruit large colour symmetric cycleFree
  refine ⟨blue,density,H,?_⟩
  by_cases bipartite:∃part:{v:Fin (8*m+1) // v∈H.vertices} → Bool,
      ∀x y,(coreGraph H).Adj x y → part x≠part y
  · obtain ⟨part,proper⟩:=bipartite
    exact Or.inl (forCore large colour symmetric blue H part proper)
  · exact Or.inr bipartite

#check recruit_or_nonbipartite
#print axioms recruit_or_nonbipartite
end Erdos556External.VariableInitialPaths
