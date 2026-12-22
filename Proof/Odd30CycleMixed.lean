module
import all Odd30OrdinaryShort
import all Odd30TriangleDeparture
import all Odd30LateDeparture
import all OddShortBicycle13
import all Odd33CycleMixed

namespace Erdos556External.Odd30CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension Odd30OrdinaryLongNumbers Odd30Modes
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 242)
    (order : Fintype.card V=s.val) (lo : 121≤s.val)
    (minimum : ∀ v,Odd30Ramp.minimumDegree 30 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd30LateRows.links s.val → (G.induce Dᶜ).Connected)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<61) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,two,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (Odd30TriangleDeparture.extend G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd30Ramp.minimumDegree 30 s.val
  let m := ordinary s.val
  obtain ⟨stockEnough,dense,linkEq,_,_,_,_,_,_,_⟩ := checked s lo
  change stock m≤δ at stockEnough
  change s.val+margin m≤4*δ at dense
  change links m=Odd30LateRows.links s.val at linkEq
  let D := T.deleted
  let H := G.induce Dᶜ
  have size := complement_order D
  have count : D.ncard=1 := odd35DeletedOrder% T
  have remaining (v : ↥(Dᶜ)) : δ-1≤degree H.Adj v := by
    have old : δ≤degree G.Adj v.val := minimum v.val
    have lost := degree_after_deletion G D v
    change degree G.Adj v.val≤degree H.Adj v+D.ncard at lost
    omega
  have linked := CoupledPathComponents.connected_after_deletion G (k:=links m-1)
    (allowance:=1) (fun E few=>connected E (by omega)) D (by omega)
  apply B.nonextendible maximal
  by_cases brief : p≤16
  · exact Odd30OrdinaryShort.extend H m (by omega) (by omega) (by omega) remaining
      (fun E few=>linked E (by omega)) B.standardDeleted B.long brief
  exact Odd30OrdinaryLong.extend H m B.standardDeleted Odd30OrdinaryShort.close
    (by omega) (by omega) (by omega) remaining linked (by omega) (by omega)

theorem oracle {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 121≤Fintype.card V) (upper : Fintype.card V≤241)
    (minimum : ∀ v,Odd30Ramp.minimumDegree 30 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd30LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 61 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 61
  · exact Or.inr cycle
  let s : Fin 242 := ⟨Fintype.card V,by omega⟩
  have lo : 121≤s.val := lower
  obtain ⟨_,_,_,_,_,_,_,stock,linksLow,enough⟩ := checked s lo
  change 37≤Odd30Ramp.minimumDegree 30 (Fintype.card V) at stock
  change Fintype.card V+13≤4*Odd30Ramp.minimumDegree 30 (Fintype.card V) at enough
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := OddShortBicycle13.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by change 21≤Odd30LateRows.links (Fintype.card V) at linksLow;omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤61+1 := by have cap := T.small;dsimp [start];omega
  have next : ∀ n : Nat,HasLength G n → n<61 → ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness below
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G s rfl lo minimum connected T' B' (by omega)
    exact ⟨d,one,two,by simpa only [equal] using after⟩
  obtain ⟨n,atLeast,atMost,found⟩ := BicycleAdvance.reach_window next initial startBound
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=61 ∨ n=62 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=61 := by omega
    simpa only [exactLength] using cycles.1

theorem bipartite : Odd30LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 242 := ⟨Fintype.card V,by omega⟩
  let d := Odd30Ramp.minimumDegree 30 s.val
  let mode := triangle s.val
  obtain ⟨_,_,_,stock,dense,links,_,_,_,_⟩ := checked s lower
  change Odd30TriangleAdvance.stock mode≤d-2 at stock
  change Fintype.card V+Odd30TriangleAdvance.margin mode+5≤4*d+extra mode at dense
  change Odd30TriangleAdvance.routes mode+5=Odd30LateRows.links (Fintype.card V) at links
  have extraBound : extra mode≤1 := by cases mode <;> decide
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;>
      simp_all
  exact Odd30TriangleAdvance.extend (δ:=d) G mode (by omega) (by omega) (by omega) minimum
    (fun D few=>connected D (by omega)) noTriangle P first last

#print axioms oracle
end Erdos556External.Odd30CycleMixed
