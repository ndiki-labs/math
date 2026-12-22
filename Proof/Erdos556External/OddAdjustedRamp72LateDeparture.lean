module
import all Erdos556External.OddAdjustedRamp72LateCycle
import all Erdos556External.OddShortRamp72BipartitePaths

/-! Christian Hissibini, private. Extract initial sides and prescribed
paths from the genuine late core, in the original colouring. -/
namespace Erdos556External.OddAdjustedRamp72LateDeparture

open SimpleGraph RamseyC9 Erdos556 Erdos556.OddWindows BipartiteLayerTransport
open VariableInitialPaths ActualCoreComponents OddAdjustedRamp72Cuts
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

private theorem of_path_data {m : Nat} (large : 72≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (D : OddAdjustedRamp72LateCycle.PathData K) :
    InitialData (m := m) colour c := by
  classical
  let G : SimpleGraph {v : Fin (8*m+1) // v∈K.vertices} :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}
  rcases OddAdjustedRamp72LateCycle.cycle_or_bipartite G large D.choice D.order D.stock D.surplus
      D.minimum D.connected D.checked with ⟨part,proper⟩ | cycle
  · let initial := sides K.vertices part
    refine ⟨initial,?_,sides_distinct K.vertices K.distinct part,sides_apart K.vertices part,?_,?_⟩
    · intro i j x hx y hy different target lower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides K.vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides K.vertices part j y).mp hy
      let xH : {v : Fin (8*m+1) // v∈K.vertices} := ⟨x,vx⟩
      let yH : {v : Fin (8*m+1) // v∈K.vertices} := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      have connected S (few : S.ncard<8*D.sectors+1) : (G.induce Sᶜ).Connected :=
        D.connected S (by omega)
      obtain ⟨P,first,last⟩ := OddShortRamp72BipartitePaths.exact_path G large D.choice D.order
        (by have h:=D.stock;omega) (by have h:=D.surplus;omega)
        D.minimum connected D.checked part proper lower roof xH yH
        (fun same => different (congrArg Subtype.val same)) realParity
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
    change 4*m+1≤(pool (sides K.vertices part)).length
    rw [sides_length]
    exact K.lower
  exfalso
  apply absence
  obtain ⟨vertices,distinct,edges⟩ := cycle
  let e := Fintype.equivFin {v : Fin (8*m+1) // v∈K.vertices}
  let label : Fin (Fintype.card {v : Fin (8*m+1) // v∈K.vertices}) → Fin (8*m+1) :=
    Subtype.val ∘ e.symm
  refine ⟨label ∘ vertices,(Subtype.val_injective.comp e.symm.injective).comp distinct,c,?_⟩
  intro i
  exact (edges i).2

theorem from_core {m : Nat} (large : 72≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (late : OddAdjustedRamp72Cuts.middle m≤K.vertices.length)
    (cuts : CutCertificate m)
    (detoursThree : OddShortRamp72LateAdvance.verify m 3=true)
    (detoursFour : OddShortRamp72LateAdvance.verify m 4=true) : InitialData (m := m) colour c := by
  exact of_path_data large colour sym c absence K
    (OddAdjustedRamp72LateCycle.prepare large K late cuts detoursThree detoursFour)

/-- At the head the stronger surplus supports three
sectors. The cut exclusion is the only remaining physical graph
premise of this early departure. -/
theorem from_connected_head {m : Nat} (large : 72≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (head : K.vertices.length<OddAdjustedRamp72Cuts.middle m)
    (connected : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected)
    (detoursThree : OddShortRamp72LateAdvance.verify m 3=true) : InitialData (m := m) colour c := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let C := colourGraph colour sym c
  let H : SimpleGraph V := (InitialCoreConnectivity.actualGraph C).induce {v | v∈K.vertices}
  let s := K.vertices.length
  let δ := (s+3)/4+14
  have count : Fintype.card V=s := family_order K.vertices K.distinct
  have order : 4*m+1≤Fintype.card V := by rw [count];exact K.lower
  have stock : OddShortRamp72LateAdvance.degreeFloor m 3+5≤δ := by
    have h : 4*m<s := K.lower
    unfold OddShortRamp72LateAdvance.degreeFloor δ
    omega
  have surplus : Fintype.card V+OddShortRamp72LateAdvance.surplus 3+15≤4*δ := by
    rw [count]
    unfold OddShortRamp72LateAdvance.surplus δ
    simp only [ite_true]
    omega
  have minimum (v : V) : δ≤TwoPathExtension.degree H.Adj v := by
    have same : TwoPathExtension.degree H.Adj v=C.degreeIn K.vertices v.val := by
      refine Eq.trans ?_ (family_degree C K.vertices K.distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    have h := K.minimum v.val v.property
    have bounds := OddAdjustedRamp72Cuts.headSurplus_bounds m
    simp only [OddAdjustedRamp72Cuts.degree,OddAdjustedRamp72Cuts.excess,ite_eq_left head] at h
    change (s+3)/4+OddAdjustedRamp72Cuts.headSurplus m≤C.degreeIn K.vertices v.val at h
    dsimp only [δ]
    omega
  exact of_path_data large colour sym c absence K
    ⟨3,δ,Or.inl rfl,order,stock,surplus,minimum,connected,detoursThree⟩

#print axioms from_core
#print axioms from_connected_head

end Erdos556External.OddAdjustedRamp72LateDeparture
