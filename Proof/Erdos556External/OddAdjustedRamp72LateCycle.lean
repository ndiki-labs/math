module
import all Erdos556External.OddShortRamp72LateAdvance
import all Erdos556External.OddAdjustedRamp72Cuts
import all Erdos556External.OddSharedRamp72Seed

/-! Christian Hissibini, private. The late ramp excludes odd cycles
from the bipartite alternative. The standard path runs in the actual
deleted graph and retains the original odd seed in both closures. -/
namespace Erdos556External.OddAdjustedRamp72LateCycle

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
set_option autoImplicit false

private theorem advance {V : Type} [Fintype V] {m δ sectors t p : Nat} (G : SimpleGraph V)
    (large : 72≤m) (choice : sectors=3 ∨ sectors=4) (order : 4*m+1≤Fintype.card V)
    (stock : OddShortRamp72LateAdvance.degreeFloor m sectors+5≤δ)
    (surplus : Fintype.card V+OddShortRamp72LateAdvance.surplus sectors+15≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<8*sectors+6 → (G.induce Sᶜ).Connected)
    (checked : OddShortRamp72LateAdvance.verify m sectors=true)
    (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<2*m+1) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D := T.deleted
  have few : D.ncard≤5 := T.deleted_few
  have minimum' (v : ↥(Dᶜ)) : δ-D.ncard≤degree (G.induce Dᶜ).Adj v := by
    have old := minimum v.val
    have loss := degree_after_deletion G D v
    omega
  have complement := complement_order D
  have connected' := CoupledPathComponents.connected_after_deletion G
    (k := 8*sectors+1) (allowance := 5) connected D few
  have positive := T.positive
  exact B.nonextendible maximal (OddShortRamp72LateAdvance.«extends» (G.induce Dᶜ) large
    choice (by omega) (by omega) (by omega) (by omega) minimum' connected' checked B.standardDeleted B.long)

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ sectors : Nat} (G : SimpleGraph V)
    (large : 72≤m) (choice : sectors=3 ∨ sectors=4) (order : 4*m+1≤Fintype.card V)
    (stock : OddShortRamp72LateAdvance.degreeFloor m sectors+5≤δ)
    (surplus : Fintype.card V+OddShortRamp72LateAdvance.surplus sectors+15≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<8*sectors+6 → (G.induce Sᶜ).Connected)
    (checked : OddShortRamp72LateAdvance.verify m sectors=true) :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  have minDegree : m+10≤δ := stock
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    rcases choice with rfl | rfl <;> omega
  have margin : 21≤OddShortRamp72LateAdvance.surplus sectors := by
    rcases choice with rfl | rfl <;> decide
  obtain ⟨p,short,⟨B⟩⟩ := OddSharedRamp72Seed.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G large choice order stock surplus minimum connected checked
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

/-- The exact late-core data used both by the odd cycle and by the
prescribed paths on a possible bipartition of the same graph. -/
structure PathData {m : Nat} {G : RamseyC9.Graph (8*m+1)} (K : OddAdjustedRamp72Cuts.Core G) where
  sectors : Nat
  degree : Nat
  choice : sectors=3 ∨ sectors=4
  order : 4*m+1≤Fintype.card {v : Fin (8*m+1) // v∈K.vertices}
  stock : OddShortRamp72LateAdvance.degreeFloor m sectors+5≤degree
  surplus : Fintype.card {v : Fin (8*m+1) // v∈K.vertices}+OddShortRamp72LateAdvance.surplus sectors+15≤4*degree
  minimum : ∀ v : {v : Fin (8*m+1) // v∈K.vertices},degree≤@TwoPathExtension.degree
    {v : Fin (8*m+1) // v∈K.vertices} (List.Subtype.fintype K.vertices)
    ((InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}).Adj v
  connected : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<8*sectors+6 →
    (((InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}).induce Dᶜ).Connected
  checked : OddShortRamp72LateAdvance.verify m sectors=true

noncomputable def prepare {m : Nat} (large : 72≤m) {G : RamseyC9.Graph (8*m+1)}
    (K : OddAdjustedRamp72Cuts.Core G) (late : OddAdjustedRamp72Cuts.middle m≤K.vertices.length)
    (cuts : OddAdjustedRamp72Cuts.CutCertificate m)
    (detoursThree : OddShortRamp72LateAdvance.verify m 3=true)
    (detoursFour : OddShortRamp72LateAdvance.verify m 4=true) : PathData K := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let H : SimpleGraph V := (InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}
  let s := K.vertices.length
  let sectors := if s<4*m+11 then 3 else 4
  let δ := OddAdjustedRamp72Cuts.degree m s
  have order : Fintype.card V=s := by
    refine Eq.trans ?_ (family_order K.vertices K.distinct)
    exact Fintype.card_congr (Equiv.refl _)
  have far : 4*m+1≤Fintype.card V := by rw [order];exact K.lower
  have choice : sectors=3 ∨ sectors=4 := by unfold sectors;split_ifs <;> simp
  have stock : OddShortRamp72LateAdvance.degreeFloor m sectors+5≤δ := by
    unfold sectors δ OddShortRamp72LateAdvance.degreeFloor OddAdjustedRamp72Cuts.degree
    simp only [OddAdjustedRamp72Cuts.excess,ite_eq_right (Nat.not_lt.mpr late)]
    split_ifs <;> omega
  have surplus : Fintype.card V+OddShortRamp72LateAdvance.surplus sectors+15≤4*δ := by
    rw [order]
    unfold sectors δ OddShortRamp72LateAdvance.surplus OddAdjustedRamp72Cuts.degree
    simp only [OddAdjustedRamp72Cuts.excess,ite_eq_right (Nat.not_lt.mpr late)]
    split_ifs <;> omega
  have minimum (v : V) : δ≤degree H.Adj v := by
    have reference := family_degree G K.vertices K.distinct v
    have same : degree H.Adj v=G.degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [same]
    exact K.minimum v.val v.property
  have linkCount : 8*sectors+6=OddAdjustedRamp72Cuts.links m s := by
    unfold sectors OddAdjustedRamp72Cuts.links
    split_ifs <;> decide
  have connected (D : Set V) (few : D.ncard<8*sectors+6) : (H.induce Dᶜ).Connected :=
    OddAdjustedRamp72Cuts.connected_late large K late cuts D (by rwa [linkCount] at few)
  have ready : OddShortRamp72LateAdvance.verify m sectors=true := by
    rcases choice with h | h <;> rw [h]
    · exact detoursThree
    exact detoursFour
  exact ⟨sectors,δ,choice,far,stock,surplus,minimum,connected,ready⟩

theorem actual_late_core {m : Nat} (large : 72≤m) {G : RamseyC9.Graph (8*m+1)}
    (K : OddAdjustedRamp72Cuts.Core G) (late : OddAdjustedRamp72Cuts.middle m≤K.vertices.length)
    (cuts : OddAdjustedRamp72Cuts.CutCertificate m)
    (detoursThree : OddShortRamp72LateAdvance.verify m 3=true)
    (detoursFour : OddShortRamp72LateAdvance.verify m 4=true) :
    let H : SimpleGraph {v : Fin (8*m+1) // v∈K.vertices} :=
      (InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}
    (∃ part : {v // v∈K.vertices}→Bool,∀ x y,H.Adj x y → part x≠part y) ∨
      (labelled H).HasCycleLength (2*m+1) := by
  let D := prepare large K late cuts detoursThree detoursFour
  let H : SimpleGraph {v : Fin (8*m+1) // v∈K.vertices} :=
    (InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}
  exact cycle_or_bipartite H large D.choice D.order D.stock D.surplus D.minimum D.connected D.checked

#print axioms cycle_or_bipartite
#print axioms actual_late_core

end Erdos556External.OddAdjustedRamp72LateCycle
