module
import all Odd70Cycle
import all Odd70Cuts
import all Odd70BipartitePaths

/-! Christian Hissibini, private. Extract initial sides and prescribed
paths from the genuine late core, in the original colouring. -/
namespace Erdos556External.Odd70Departure

open SimpleGraph RamseyC9 Erdos556 Erdos556.OddWindows BipartiteLayerTransport
open VariableInitialPaths ActualCoreComponents Odd70Cuts
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

structure PathData {m : Nat} {G : RamseyC9.Graph (8*m+1)} (K : Odd70Cuts.Core G) where
  sectors : Nat
  degree : Nat
  choice : sectors=3 ∨ sectors=4 ∨ sectors=5
  order : 4*m+1≤Fintype.card {v : Fin (8*m+1) // v∈K.vertices}
  stock : Odd70RampLateAdvance.degreeFloor m sectors+5≤degree
  surplus : Fintype.card {v : Fin (8*m+1) // v∈K.vertices}+Odd70RampLateAdvance.surplus sectors+15≤4*degree
  minimum : ∀ v : {v : Fin (8*m+1) // v∈K.vertices},degree≤@TwoPathExtension.degree
    {v : Fin (8*m+1) // v∈K.vertices} (List.Subtype.fintype K.vertices)
    ((InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}).Adj v
  connected : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<8*sectors+6 →
    (((InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}).induce Dᶜ).Connected

private theorem of_path_data {m : Nat} (lower : 70≤m) (upper : m≤71)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (D : PathData K) :
    InitialData (m := m) colour c := by
  classical
  let G : SimpleGraph {v : Fin (8*m+1) // v∈K.vertices} :=
    (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}
  rcases Odd70Cycle.cycle_or_bipartite G lower upper D.choice D.order D.stock D.surplus
      D.minimum D.connected with ⟨part,proper⟩ | cycle
  · let initial := sides K.vertices part
    refine ⟨initial,?_,sides_distinct K.vertices K.distinct part,sides_apart K.vertices part,?_,?_⟩
    · intro i j x hx y hy different target targetLower roof wanted
      obtain ⟨vx,lx⟩ := (mem_sides K.vertices part i x).mp hx
      obtain ⟨vy,ly⟩ := (mem_sides K.vertices part j y).mp hy
      let xH : {v : Fin (8*m+1) // v∈K.vertices} := ⟨x,vx⟩
      let yH : {v : Fin (8*m+1) // v∈K.vertices} := ⟨y,vy⟩
      have realParity : parity (part xH) (part yH) target := by
        simpa only [xH,yH,lx,ly] using wanted
      have connected S (few : S.ncard<8*D.sectors+1) : (G.induce Sᶜ).Connected :=
        D.connected S (by omega)
      obtain ⟨P,first,last⟩ := Odd70BipartitePaths.exact_path G lower upper D.choice D.order
        (by have h:=D.stock;omega) D.surplus
        D.minimum connected part proper targetLower roof xH yH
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

def sectors (m s : Nat) : Nat :=
  if s<middle m then 3 else if s<terminal m then 4 else 5

theorem from_core {m : Nat} (lower : 70≤m) (upper : m≤71)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c))
    (cuts : CutCertificate m)
    (headConnected : K.vertices.length<middle m →
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected) :
    InitialData (m := m) colour c := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G : SimpleGraph V := (InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce {v | v∈K.vertices}
  let s := K.vertices.length
  let δ := Odd70Cuts.degree m s
  let k := sectors m s
  have card : Fintype.card V=s := family_order K.vertices K.distinct
  have size : 4*m<s := K.lower
  have choice : k=3 ∨ k=4 ∨ k=5 := by
    unfold k sectors
    split_ifs <;> decide
  have bounds := middle_bounds m
  have data : Odd70RampLateAdvance.degreeFloor m k+5≤δ ∧
      s+Odd70RampLateAdvance.surplus k+15≤4*δ := by
    unfold δ k sectors Odd70RampLateAdvance.degreeFloor Odd70RampLateAdvance.surplus Odd70Cuts.degree excess headSurplus
    unfold terminal at *
    split_ifs <;> omega
  have minimum (v : V) : δ≤TwoPathExtension.degree G.Adj v := by
    have same : TwoPathExtension.degree G.Adj v=(colourGraph colour sym c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ (family_degree _ K.vertices K.distinct v)
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact K.minimum v.val v.property
  have linkCount : 8*k+6=links m s := by
    unfold k sectors links
    split_ifs <;> decide
  have connected (D : Set V) (few : D.ncard<8*k+6) : (G.induce Dᶜ).Connected := by
    rw [linkCount] at few
    by_cases head : s<middle m
    · simp only [links,ite_eq_left head] at few
      exact headConnected head D few
    exact connected_late lower K (Nat.le_of_not_gt head) cuts D few
  exact of_path_data lower upper colour sym c absence K
    ⟨k,δ,choice,by rw [card];omega,data.1,by rw [card];exact data.2,minimum,connected⟩

#check from_core
#print axioms from_core
end Erdos556External.Odd70Departure
