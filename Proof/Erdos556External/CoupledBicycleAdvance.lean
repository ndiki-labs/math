module
import all Erdos556External.CoupledPathComponents
import all Erdos556External.ModerateOddSeed
import all Erdos556External.BicycleAdvance

/-! Private candidate, Christian Hissibini. Selected consumer: nonbipartite
actual variable core for m>=291. All reference cycles, initial bicycles,
short exterior routes, physical linkages and successor lengths are built.
The exact graph parameters and deletion connectivity39 remain inputs here;
the actual-colouring consumer must recruit them. No stable set is supplied. -/
namespace Erdos556External.CoupledBicycleAdvance
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
universe u
set_option autoImplicit false

theorem next {V:Type u} [Fintype V] {δ b m t p:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (large:291 ≤ m)
    (orderLower:4*m+1 ≤ Fintype.card V)
    (ramp:(Fintype.card V+3)/4+b ≤ δ) (bLong:48 ≤ b) (mCap:m ≤ 6*b+4)
    (connected:∀S:Set V,S.ncard < 39 → (G.induce Sᶜ).Connected)
    (T:OddBase G t) (B:Bicycle T p) (before:p+t+1 < 2*m+1):
    ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal:GraphBicycles.Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D:=T.deleted
  have few:D.ncard ≤ 5:=T.deleted_few
  have minimum':∀v:↥(Dᶜ),δ-D.ncard ≤ degree (G.induce Dᶜ).Adj v := by
    intro v
    have old:=minimum v.val
    have lost:=degree_after_deletion G D v
    omega
  have order:=complement_order D
  have absentPath:=B.nonextendible maximal
  have density:Fintype.card ↥(Dᶜ)+4*b ≤ 4*(δ-D.ncard)+15 := by omega
  have degreeFloor:m+44 ≤ δ-D.ncard := by omega
  have connected':∀S:Set ↥(Dᶜ),S.ncard < 34 → ((G.induce Dᶜ).induce Sᶜ).Connected:=
    CoupledPathComponents.connected_after_deletion G (k:=34) (allowance:=5) connected D few
  have components:=CoupledPathComponents.components_le_two (G.induce Dᶜ) minimum' large
    degreeFloor density (by omega) (by omega) (by have h:=T.positive;omega) mCap connected'
    B.standardDeleted B.long absentPath
  have alternatives:=BicycleLengthBound.path_length_cases (G.induce Dᶜ) minimum'
    B.standardDeleted absentPath components
  have positive:=T.positive
  rcases alternatives with all|many
  · omega
  · omega

/-- Genuine exact cycle or a genuine proper bipartition, without an
initial odd base, initial bicycle, maximality or successor oracle. -/
theorem cycle_or_bipartite {V:Type u} [Fintype V] {δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (large:291 ≤ m)
    (orderLower:4*m+1 ≤ Fintype.card V)
    (ramp:(Fintype.card V+3)/4+b ≤ δ) (bLong:48 ≤ b) (mCap:m ≤ 6*b+4)
    (connected:∀S:Set V,S.ncard < 39 → (G.induce Sᶜ).Connected):
    (∃part:V → Bool,∀x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper|⟨t,⟨T⟩⟩
  · exact Or.inl proper
  · obtain ⟨p,short,⟨B⟩⟩:=ModerateOddSeed.short_bicycle G minimum (by omega)
      (fun S small=>connected S (by omega)) T
    let start:=p+t+1
    have initial:HasLength G start:=⟨t,p,T,⟨B⟩,rfl⟩
    have upper:start ≤ (2*m+1)+1:=by have cap:=T.small;dsimp only [start];omega
    have advance:∀k:Nat,HasLength G k → k < 2*m+1 →
        ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ HasLength G (k+d) := by
      intro k witness before
      obtain ⟨t1,p1,T1,⟨B1⟩,equal⟩:=witness
      obtain ⟨d,one,two,larger⟩:=next G minimum large orderLower ramp bLong mCap connected T1 B1 (by omega)
      refine ⟨d,one,two,?_⟩
      simpa only [equal] using larger
    obtain ⟨k,lower,upper,has⟩:=BicycleAdvance.reach_window advance initial upper
    obtain ⟨t1,p1,T1,⟨B1⟩,equal⟩:=has
    have pair:=BicycleCyclePair.cycles T1 B1
    have possibilities:k=2*m+1 ∨ k=2*m+2:=by omega
    right
    rcases possibilities with same|same
    · simpa only [equal,same] using pair.2
    · have length:p1+t1=2*m+1:=by omega
      simpa only [length] using pair.1

#check cycle_or_bipartite
#print axioms cycle_or_bipartite
end Erdos556External.CoupledBicycleAdvance
