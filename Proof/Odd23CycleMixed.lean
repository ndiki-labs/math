module
public meta import Lean.PrivateName
import all Odd23DegreeBook
import all Odd23LateDeparture
import all Odd27ShortBicycle9
import all Odd33CycleMixed
import all C36ShortConnectivity18
import all C36BicycleGrowth
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.Odd23CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

macro "c47ShortExtension%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116
    `Erdos556External.TriangleEvenCycle116.short_extension))

def Ordinary : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 186),
    Fintype.card V+1=s.val → 93≤s.val →
    (∀ v,Odd23Ramp.minimumDegree 23 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd23LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ {p : Nat} (P : Path G.Adj (p+1)),16≤p → p≤44 → Extends P

def Triangle : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 186),
    Fintype.card V=s.val → 93≤s.val →
    (∀ v,Odd23Ramp.minimumDegree 23 s.val≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd23LateRows.links s.val → (G.induce Dᶜ).Connected) →
    ∀ {t p : Nat} (T : OddBase G t) (B : Bicycle T p),2≤t →
    p+t+1<47 → Extends B.standardDeleted

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (ordinary : Ordinary) (triangle : Triangle) (s : Fin 186)
    (order : Fintype.card V=s.val) (lo : 93≤s.val)
    (minimum : ∀ v,Odd23Ramp.minimumDegree 23 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd23LateRows.links s.val → (G.induce Dᶜ).Connected)
      {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<47) :
    ∃ d : Nat,1≤d ∧ p+t+1+d≤48 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,by omega,witness⟩
  have positive := T.positive
  by_cases tri : t=1
  swap
  · exact B.nonextendible maximal (triangle G s order lo minimum connected T B (by omega) before)
  subst t
  let δ := Odd23Ramp.minimumDegree 23 s.val
  let k := Odd23LateRows.links s.val
  have linksLow : 15≤k := (Odd23LateRows.links_range s.val).1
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
  have books := Odd23DegreeBook.stock s lo
  change 31≤δ ∧ s.val+9≤4*δ at books
  by_cases short : p≤15
  · have step : C36PathGrowth.ExtendsShort B.standardDeleted := by
      rcases Odd23DegreeBook.short_budget s lo with known | rich
      · have payment : Fintype.card ↥(Dᶜ)+6≤4*(δ-1) := by omega
        exact C36ShortConnectivity18.extend_of_cut H remaining (by omega) (by decide : 5≤6)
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

theorem oracle (ordinary : Ordinary) (triangle : Triangle) {V : Type} [Fintype V] (G : SimpleGraph V) (lower : 93≤Fintype.card V) (upper : Fintype.card V≤185)
    (minimum : ∀ v,Odd23Ramp.minimumDegree 23 (Fintype.card V)≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd23LateRows.links (Fintype.card V) → (G.induce Dᶜ).Connected) :
    (∃ part : V→Bool,∀ a b,G.Adj a b→part a≠part b) ∨ (labelled G).HasCycleLength 47 := by
  classical
  by_cases cycle : (labelled G).HasCycleLength 47
  · exact Or.inr cycle
  let s : Fin 186 := ⟨Fintype.card V,by omega⟩
  have lo : 93≤s.val := lower
  obtain ⟨stock,enough⟩ := Odd23DegreeBook.stock s lo
  change 31≤Odd23Ramp.minimumDegree 23 (Fintype.card V) at stock
  change Fintype.card V+9≤4*Odd23Ramp.minimumDegree 23 (Fintype.card V) at enough
  have linksLow := (Odd23LateRows.links_range (Fintype.card V)).1
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := Odd27ShortBicycle9.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤47+1 := by have cap := T.small;dsimp [start];omega
  let n := Nat.findGreatest (HasLength G) 48
  have atMost : n≤48 := Nat.findGreatest_le _
  have found : HasLength G n := Nat.findGreatest_spec startBound initial
  have atLeast : 47≤n := by
    by_contra! small
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
    obtain ⟨d,positive,below,after⟩ := advance G ordinary triangle s rfl lo minimum connected T' B' (by omega)
    have largest : p'+t'+1+d≤n := Nat.le_findGreatest below after
    omega
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=47 ∨ n=48 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=47 := by omega
    simpa only [exactLength] using cycles.1

end Erdos556External.Odd23CycleMixed
