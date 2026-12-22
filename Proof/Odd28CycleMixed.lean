module
public meta import Lean.PrivateName
import all Odd28TriangleReady
import all Odd28LateDeparture
import all OddShortBicycle10
import all Odd33CycleMixed

namespace Erdos556External.Odd28CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Ordinary : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 226),
    Fintype.card V+1=s.val → 113≤s.val →
    (∀ v,Odd28Ramp.minimumDegree 28 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd28LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),3≤p → p≤54 → Extends P

macro "c57TriangleFacts%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore (if name.getId == `Erdos556External.Odd28LateRows.links_range
    then `Odd28LateRows else `Odd28TriangleDeparture) name.getId))

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (ordinary : Ordinary) (s : Fin 226)
    (order : Fintype.card V=s.val) (lo : 113≤s.val)
    (minimum : ∀ v,Odd28Ramp.minimumDegree 28 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd28LateRows.links s.val → (G.induce Dᶜ).Connected)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<57) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,two,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (Odd28TriangleReady.extend G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd28Ramp.minimumDegree 28 s.val
  let k := Odd28LateRows.links s.val
  have linksLow : 21≤k := (c57TriangleFacts% Erdos556External.Odd28LateRows.links_range) s.val |>.1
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

theorem oracle (ordinary : Ordinary) {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 113≤Fintype.card V) (upper : Fintype.card V≤225)
    (minimum : ∀ v,Odd28Ramp.minimumDegree 28 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd28LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 57 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 57
  · exact Or.inr cycle
  let s : Fin 226 := ⟨Fintype.card V,by omega⟩
  have lo : 113≤s.val := lower
  obtain ⟨stock,enough⟩ := Odd28Numbers.stock s lo
  change 36≤Odd28Ramp.minimumDegree 28 (Fintype.card V) at stock
  change Fintype.card V+10≤4*Odd28Ramp.minimumDegree 28 (Fintype.card V) at enough
  have linksLow := ((c57TriangleFacts% Erdos556External.Odd28LateRows.links_range) (Fintype.card V)).1
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := OddShortBicycle10.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤57+1 := by have cap := T.small;dsimp [start];omega
  have next : ∀ n : Nat,HasLength G n → n<57 → ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness below
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G ordinary s rfl lo minimum connected T' B' (by omega)
    exact ⟨d,one,two,by simpa only [equal] using after⟩
  obtain ⟨n,atLeast,atMost,found⟩ := BicycleAdvance.reach_window next initial startBound
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=57 ∨ n=58 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=57 := by omega
    simpa only [exactLength] using cycles.1

theorem bipartite : Odd28LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 226 := ⟨Fintype.card V,by omega⟩
  let d := Odd28Ramp.minimumDegree 28 s.val
  let mode := Odd28TriangleDeparture.triangle s.val
  obtain ⟨stock,dense,links,_⟩ := (c57TriangleFacts% Erdos556External.Odd28TriangleDeparture.checked) s lower
  change Odd28TriangleAdvance.stock mode≤d-2 at stock
  change Fintype.card V+Odd28TriangleAdvance.margin mode+5≤4*d+Odd28TriangleDeparture.extra mode at dense
  change Odd28TriangleAdvance.routes mode+5=Odd28LateRows.links (Fintype.card V) at links
  have extraBound : Odd28TriangleDeparture.extra mode≤1 := by cases mode <;> decide
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;>
      simp_all
  exact Odd28TriangleAdvance.extend (δ:=d) G mode Odd28TriangleCloseFar10.close_detour
    (by omega) (by omega) (by omega) minimum
    (fun D few=>connected D (by omega)) noTriangle P first last

#print axioms oracle
#print axioms bipartite
end Erdos556External.Odd28CycleMixed
