module
public meta import Lean.PrivateName
import all Odd29OrdinaryLong
import all Odd29Modes
import all Odd29TriangleReady
import all MasterOdd29LateDeparture
import all OddShortBicycle12
import all Odd33CycleMixed

namespace Erdos556External.MasterOdd29CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension Odd29OrdinaryLongNumbers Odd29Modes
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

def Short : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (m : Mode),
    stock m-1≤δ → Fintype.card V+(margin m-3)≤4*δ → 116≤Fintype.card V →
    (∀ v,δ≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤16 → Extends P

macro "c59TriangleFacts%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd29TriangleDeparture name.getId))

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (short : Short)
    (close : Odd29OrdinaryLong.Closer) (s : Fin 234)
    (order : Fintype.card V=s.val) (lo : 117≤s.val)
    (minimum : ∀ v,Odd29Ramp.minimumDegree 29 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd29LateRows.links s.val → (G.induce Dᶜ).Connected)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<59) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,two,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (Odd29TriangleReady.extend G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd29Ramp.minimumDegree 29 s.val
  let m := ordinary s.val
  obtain ⟨stockEnough,dense,linkEq,_,linksLow,_⟩ := checked s lo
  change stock m≤δ at stockEnough
  change s.val+margin m≤4*δ at dense
  change links m=Odd29LateRows.links s.val at linkEq
  change 21≤links m at linksLow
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
    (allowance:=1) (fun E few=>connected E (by
      change E.ncard<links m-1+1 at few
      change E.ncard<Odd29LateRows.links s.val
      omega)) D (by omega)
  apply B.nonextendible maximal
  by_cases brief : p≤16
  · exact short H m (by omega) (by omega) (by omega) remaining
      (fun E few=>linked E (by change E.ncard<links m-1;omega)) B.standardDeleted B.long brief
  exact Odd29OrdinaryLong.extend H m B.standardDeleted close
    (by omega) (by omega) (by omega) remaining linked (by omega) (by omega)

theorem oracle (short : Short) (close : Odd29OrdinaryLong.Closer) {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 117≤Fintype.card V) (upper : Fintype.card V≤233)
    (minimum : ∀ v,Odd29Ramp.minimumDegree 29 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd29LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 59 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 59
  · exact Or.inr cycle
  let s : Fin 234 := ⟨Fintype.card V,by omega⟩
  have lo : 117≤s.val := lower
  obtain ⟨_,_,linkEq,stock,linksLow,enough⟩ := checked s lo
  change 36≤Odd29Ramp.minimumDegree 29 (Fintype.card V) at stock
  change Fintype.card V+12≤4*Odd29Ramp.minimumDegree 29 (Fintype.card V) at enough
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := OddShortBicycle12.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by
      change 21≤links (ordinary (Fintype.card V)) at linksLow
      change links (ordinary (Fintype.card V))=Odd29LateRows.links (Fintype.card V) at linkEq
      omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤59+1 := by have cap := T.small;dsimp [start];omega
  have next : ∀ n : Nat,HasLength G n → n<59 → ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness below
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G short close s rfl lo minimum connected T' B' (by omega)
    exact ⟨d,one,two,by simpa only [equal] using after⟩
  obtain ⟨n,atLeast,atMost,found⟩ := BicycleAdvance.reach_window next initial startBound
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=59 ∨ n=60 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=59 := by omega
    simpa only [exactLength] using cycles.1

theorem bipartite : MasterOdd29LateDeparture.BipartiteAdvance := by
  intro V _ G lower upper minimum connected part proper p P first last
  let s : Fin 234 := ⟨Fintype.card V,by omega⟩
  let d := Odd29Ramp.minimumDegree 29 s.val
  let mode := Odd29TriangleDeparture.triangle s.val
  obtain ⟨stock,dense,links,_⟩ := (c59TriangleFacts% Erdos556External.Odd29TriangleDeparture.checked) s lower
  change Odd29TriangleAdvance.stock mode≤d-2 at stock
  change Fintype.card V+Odd29TriangleAdvance.margin mode+5≤4*d+Odd29TriangleDeparture.extra mode at dense
  change Odd29TriangleAdvance.routes mode+5=Odd29LateRows.links (Fintype.card V) at links
  have extraBound : Odd29TriangleDeparture.extra mode≤1 := by cases mode <;> decide
  have noTriangle (x y z : V) (a : G.Adj x y) (b : G.Adj x z) : ¬G.Adj y z := by
    intro c
    have first := proper _ _ a
    have second := proper _ _ b
    have third := proper _ _ c
    cases ex : part x <;> cases ey : part y <;> cases ez : part z <;>
      simp_all
  exact Odd29TriangleAdvance.extend (δ:=d) G mode Odd29TriangleVeryShort8.extend Odd29TriangleClose8.close_detour
    (by omega) (by omega) (by omega) minimum
    (fun D few=>connected D (by omega)) noTriangle P first last

#print axioms oracle
#print axioms bipartite
end Erdos556External.MasterOdd29CycleMixed
