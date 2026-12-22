module
import all Odd31OrdinaryLong
import all Odd31Numbers
import all Odd31TriangleDeparture
import all OddShortBicycle13
import all Odd33CycleMixed

namespace Erdos556External.Odd31CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension Odd31OrdinaryLongNumbers
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def mode (s : Nat) : Mode :=
  if Odd31LateRows.narrowBand s then .paid22
  else if Odd31LateRows.peakBand s then .paid23
  else if Odd31LateRows.higherBand s then .paid24
  else if Odd31LateRows.paidBand s then .paid25
  else if s+15≤4*Odd31Ramp.minimumDegree 31 s then .wide40
  else if s+14≤4*Odd31Ramp.minimumDegree 31 s then .wide42
  else .wide48

def Short : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (m : Mode),
    stock m-1≤δ → Fintype.card V+(margin m-3)≤4*δ → 124≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤16 → Extends P

private theorem transfer_budget (s : Fin 250) (lo : 125≤s.val) :
    stock (mode s.val)≤Odd31Ramp.minimumDegree 31 s.val ∧
    s.val+margin (mode s.val)≤4*Odd31Ramp.minimumDegree 31 s.val ∧
    links (mode s.val)=Odd31LateRows.links s.val ∧
    40≤Odd31Ramp.minimumDegree 31 s.val ∧ 22≤Odd31LateRows.links s.val ∧
    s.val+13≤4*Odd31Ramp.minimumDegree 31 s.val := by
  have check : ∀ i : Fin 250,125≤ i.val →
      stock (mode i.val)≤Odd31Ramp.minimumDegree 31 i.val ∧
      i.val+margin (mode i.val)≤4*Odd31Ramp.minimumDegree 31 i.val ∧
      links (mode i.val)=Odd31LateRows.links i.val ∧
      40≤Odd31Ramp.minimumDegree 31 i.val ∧ 22≤Odd31LateRows.links i.val ∧
      i.val+13≤4*Odd31Ramp.minimumDegree 31 i.val := by decide +kernel
  exact check s lo

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (ordinary : Short)
    (close : Odd31OrdinaryLong.Closer) (s : Fin 250)
    (order : Fintype.card V=s.val) (lo : 125≤s.val)
    (minimum : ∀ v,Odd31Ramp.minimumDegree 31 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd31LateRows.links s.val → (G.induce Dᶜ).Connected)
    (noCycle : ¬(labelled G).HasCycleLength 63)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<63) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,two,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (Odd31TriangleDeparture.extend G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd31Ramp.minimumDegree 31 s.val
  let m := mode s.val
  obtain ⟨stockEnough,dense,linkEq,stockLow,linkLow,_⟩ := transfer_budget s lo
  change stock m≤δ at stockEnough
  change s.val+margin m≤4*δ at dense
  change 40≤δ at stockLow
  change links m=Odd31LateRows.links s.val at linkEq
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
  · exact ordinary H m (by omega) (by omega) (by omega) remaining
      (fun E few=>linked E (by omega)) B.standardDeleted B.long brief
  have formalSize := complement_order T.deleted
  have formalCount : T.deleted.ncard=1 := count
  exact Odd31OrdinaryLong.extend G m T B close (by omega) (by omega) (by omega)
    remaining (fun v=>stockLow.trans (minimum v)) noCycle maximal linked (by omega) (by omega)

theorem oracle (ordinary : Short) (close : Odd31OrdinaryLong.Closer)
    {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 125≤Fintype.card V) (upper : Fintype.card V≤249)
    (minimum : ∀ v,Odd31Ramp.minimumDegree 31 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd31LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 63 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 63
  · exact Or.inr cycle
  let s : Fin 250 := ⟨Fintype.card V,by omega⟩
  have lo : 125≤s.val := lower
  obtain ⟨_,_,_,stock,linksLow,enough⟩ := transfer_budget s lo
  change 40≤Odd31Ramp.minimumDegree 31 (Fintype.card V) at stock
  change Fintype.card V+13≤4*Odd31Ramp.minimumDegree 31 (Fintype.card V) at enough
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := OddShortBicycle13.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by change 22≤Odd31LateRows.links (Fintype.card V) at linksLow;omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤63+1 := by have cap := T.small;dsimp [start];omega
  have next : ∀ n : Nat,HasLength G n → n<63 → ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness below
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G ordinary close s rfl lo minimum connected cycle T' B' (by omega)
    exact ⟨d,one,two,by simpa only [equal] using after⟩
  obtain ⟨n,atLeast,atMost,found⟩ := BicycleAdvance.reach_window next initial startBound
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=63 ∨ n=64 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=63 := by omega
    simpa only [exactLength] using cycles.1

#print axioms oracle
end Erdos556External.Odd31CycleMixed
