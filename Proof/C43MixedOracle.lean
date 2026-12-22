module
public meta import Lean.PrivateName
import all Odd21DegreeBook
import all Odd21LateDeparture
import all Odd22ShortBicycle8
import all Odd21CycleMixed
import all Odd33CycleMixed
import all C34ShortConnectivity
import all C36BicycleGrowth
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.Odd21CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

macro "c47ShortExtension%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116
    `Erdos556External.TriangleEvenCycle116.short_extension))

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (ordinary : Ordinary) (triangle : Triangle) (s : Fin 170)
    (order : Fintype.card V=s.val) (lo : 85≤s.val)
    (minimum : ∀ v,Odd21Ramp.minimumDegree 21 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd21LateRows.links s.val → (G.induce Dᶜ).Connected)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<43) :
    ∃ d : Nat,1≤d ∧ p+t+1+d≤44 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,by omega,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (triangle G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd21Ramp.minimumDegree 21 s.val
  let k := Odd21LateRows.links s.val
  have linksLow : 15≤k := (Odd21LateRows.links_range s.val).1
  let D := T.deleted
  let H := G.induce Dᶜ
  have size := complement_order D
  have count : D.ncard=1 := odd35DeletedOrder% T
  have remaining (v : ↥(Dᶜ)) : δ-1≤degree H.Adj v := by
    have old : δ≤degree G.Adj v.val := minimum v.val
    have lost := degree_after_deletion G D v
    change degree G.Adj v.val≤degree H.Adj v+D.ncard at lost
    omega
  have linked := CoupledPathComponents.connected_after_deletion G (k:=k-1)
    (allowance:=1) (fun E few=>connected E (by
      change E.ncard<k-1+1 at few
      change E.ncard<k
      omega)) D (by omega)
  have books := Odd21DegreeBook.stock s lo
  change 29≤δ ∧ s.val+8≤4*δ at books
  by_cases short : p≤15
  · have step : C36PathGrowth.ExtendsShort B.standardDeleted := by
      rcases Odd21DegreeBook.short_budget s lo with known | rich
      · have payment : Fintype.card ↥(Dᶜ)+5≤4*(δ-1) := by omega
        exact C34ShortConnectivity.extend H remaining (by omega) (by decide : 5≤5)
          payment (by dsimp [k];omega) linked B.standardDeleted B.long (by omega)
      have longer := c47ShortExtension% H remaining B.standardDeleted B.long (by omega)
        (by dsimp [δ];omega)
      exact C36PathGrowth.of_extends longer
    obtain ⟨b,positive,small,⟨grown⟩⟩ := C36BicycleGrowth.fixed_base T B step
    apply absent
    refine ⟨b,positive,by omega,1,p+b,T,⟨grown⟩,?_⟩
    omega
  exact B.nonextendible maximal (ordinary H s (by omega) lo remaining linked
    B.standardDeleted (by omega) (by omega))

theorem oracle (ordinary : Ordinary) (triangle : Triangle) {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 85≤Fintype.card V) (upper : Fintype.card V≤169)
    (minimum : ∀ v,Odd21Ramp.minimumDegree 21 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd21LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 43 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 43
  · exact Or.inr cycle
  let s : Fin 170 := ⟨Fintype.card V,by omega⟩
  have lo : 85≤s.val := lower
  obtain ⟨stock,enough⟩ := Odd21DegreeBook.stock s lo
  change 29≤Odd21Ramp.minimumDegree 21 (Fintype.card V) at stock
  change Fintype.card V+8≤4*Odd21Ramp.minimumDegree 21 (Fintype.card V) at enough
  have linksLow := (Odd21LateRows.links_range (Fintype.card V)).1
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := Odd22ShortBicycle8.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤43+1 := by have cap := T.small;dsimp [start];omega
  let n := Nat.findGreatest (HasLength G) 44
  have atMost : n≤44 := Nat.findGreatest_le _
  have found : HasLength G n := Nat.findGreatest_spec startBound initial
  have atLeast : 43≤n := by
    by_contra! small
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
    obtain ⟨d,positive,below,after⟩ := advance G ordinary triangle s rfl lo minimum connected T' B' (by omega)
    have largest : p'+t'+1+d≤n := Nat.le_findGreatest below after
    omega
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=43 ∨ n=44 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=43 := by omega
    simpa only [exactLength] using cycles.1

end Erdos556External.Odd21CycleMixed
