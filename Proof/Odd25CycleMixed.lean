module
import all Odd25DegreeBook
import all Odd25LateDeparture
import all Odd27ShortBicycle9
import all Odd33CycleMixed

namespace Erdos556External.Odd25CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Ordinary : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 202),
    Fintype.card V+1=s.val → 101≤s.val →
    (∀ v,Odd25Ramp.minimumDegree 25 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd25LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),3≤p → p≤48 → Extends P

def Triangle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 202),
    Fintype.card V=s.val → 101≤s.val →
    (∀ v,Odd25Ramp.minimumDegree 25 s.val≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd25LateRows.links s.val → (G.induce Dᶜ).Connected) →
    ∀ {t p : Nat} (T : OddBase G t) (B : Bicycle T p),2≤t →
    p+t+1<51 → Extends B.standardDeleted

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (ordinary : Ordinary) (triangle : Triangle) (s : Fin 202)
    (order : Fintype.card V=s.val) (lo : 101≤s.val)
    (minimum : ∀ v,Odd25Ramp.minimumDegree 25 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd25LateRows.links s.val → (G.induce Dᶜ).Connected)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<51) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,two,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (triangle G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd25Ramp.minimumDegree 25 s.val
  let k := Odd25LateRows.links s.val
  have linksLow : 20≤k := (Odd25LateRows.links_range s.val).1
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
  exact B.nonextendible maximal (ordinary H s (by omega) lo remaining linked
    B.standardDeleted B.long (by omega))

theorem oracle (ordinary : Ordinary) (triangle : Triangle) {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 101≤Fintype.card V) (upper : Fintype.card V≤201)
    (minimum : ∀ v,Odd25Ramp.minimumDegree 25 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd25LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 51 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 51
  · exact Or.inr cycle
  let s : Fin 202 := ⟨Fintype.card V,by omega⟩
  have lo : 101≤s.val := lower
  obtain ⟨stock,enough⟩ := Odd25DegreeBook.stock s lo
  change 33≤Odd25Ramp.minimumDegree 25 (Fintype.card V) at stock
  change Fintype.card V+9≤4*Odd25Ramp.minimumDegree 25 (Fintype.card V) at enough
  have linksLow := (Odd25LateRows.links_range (Fintype.card V)).1
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := Odd27ShortBicycle9.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤51+1 := by have cap := T.small;dsimp [start];omega
  have next : ∀ n : Nat,HasLength G n → n<51 → ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness below
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G ordinary triangle s rfl lo minimum connected T' B' (by omega)
    exact ⟨d,one,two,by simpa only [equal] using after⟩
  obtain ⟨n,atLeast,atMost,found⟩ := BicycleAdvance.reach_window next initial startBound
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=51 ∨ n=52 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=51 := by omega
    simpa only [exactLength] using cycles.1

end Erdos556External.Odd25CycleMixed
