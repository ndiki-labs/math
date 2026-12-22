module
import all Odd32WideRoutes
import all Odd32ShortOrdinaryAdvance11
import all Odd32LateDeparture
import all Odd32TriangleAdvance
import all Odd33CycleMixed

namespace Erdos556External.Odd32CycleMixed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open PathExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000

def mode (s : Nat) : Odd32TriangleAdvance.Mode :=
  if Odd32LateRows.peakBand s then .peak
  else if Odd32LateRows.higherBand s then .higher
  else if Odd32LateRows.paidBand s then .paid else .wide

def Paid : Prop :=
  ∀ {V : Type} [Fintype V] {p : Nat} (G : SimpleGraph V) (s : Fin 258),
    129≤s.val → Fintype.card V+1=s.val → Odd32LateRows.links s.val<26 →
    (∀ v,Odd32Ramp.minimumDegree 32 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd32LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),17≤p → p≤62 → Extends P

private theorem transfer_budget (s : Fin 258) (lo : 129≤s.val) :
    41≤Odd32Ramp.minimumDegree 32 s.val ∧
    s.val+14≤4*Odd32Ramp.minimumDegree 32 s.val ∧
    Odd32TriangleAdvance.stock (mode s.val)≤Odd32Ramp.minimumDegree 32 s.val-2 ∧
    s.val+Odd32TriangleAdvance.margin (mode s.val)+5≤4*Odd32Ramp.minimumDegree 32 s.val ∧
    Odd32TriangleAdvance.routes (mode s.val)+5=Odd32LateRows.links s.val ∧
    23≤Odd32LateRows.links s.val ∧ Odd32LateRows.links s.val≤26 := by
  obtain ⟨stock,margin⟩ := Odd32Numbers.stock s lo
  unfold mode Odd32LateRows.links
  split_ifs at stock margin ⊢ <;>
    simp only [Odd32TriangleAdvance.stock,Odd32TriangleAdvance.margin,Odd32TriangleAdvance.routes] <;>
    (repeat' apply And.intro) <;> first | omega | trivial

private theorem advance {V : Type} [Fintype V] (G : SimpleGraph V) (paid : Paid) (s : Fin 258)
    (order : Fintype.card V=s.val) (lo : 129≤s.val)
    (minimum : ∀ v,Odd32Ramp.minimumDegree 32 s.val≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd32LateRows.links s.val → (G.induce Dᶜ).Connected)
    (noCycle : ¬(labelled G).HasCycleLength 65)
    {t p : Nat} (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<65) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := fun d one two witness=>absent ⟨d,one,two,witness⟩
  let δ := Odd32Ramp.minimumDegree 32 s.val
  let k := Odd32LateRows.links s.val
  let m := mode s.val
  obtain ⟨stock,dense,stockFree,denseFree,countLinks,loLinks,hiLinks⟩ := transfer_budget s lo
  change 41≤δ at stock
  change s.val+14≤4*δ at dense
  change Odd32TriangleAdvance.stock m≤δ-2 at stockFree
  change s.val+Odd32TriangleAdvance.margin m+5≤4*δ at denseFree
  change Odd32TriangleAdvance.routes m+5=k at countLinks
  change 23≤k at loLinks
  change k≤26 at hiLinks
  let D := T.deleted
  let H := G.induce Dᶜ
  have fewer : D.ncard≤5 := T.deleted_few
  have size := complement_order D
  have count : D.ncard=2*t-1 := odd35DeletedOrder% T
  have positive := T.positive
  have small := T.small
  apply B.nonextendible maximal
  by_cases tri : t=1
  · have remaining (v : ↥(Dᶜ)) : δ-1≤degree H.Adj v := by
      have old : δ≤degree G.Adj v.val := minimum v.val
      have lost := degree_after_deletion G D v
      change degree G.Adj v.val≤degree H.Adj v+D.ncard at lost
      omega
    have linked := CoupledPathComponents.connected_after_deletion G (k:=k-1)
      (allowance:=1) (fun E few=>connected E (by omega)) D (by omega)
    by_cases short : p≤16
    · exact Odd32ShortOrdinaryAdvance11.extend H (by omega) (by omega) (by omega) remaining
        (fun E few=>linked E (by omega)) B.standardDeleted B.long short
    by_cases wide : k=26
    · subst t
      have count' : T.deleted.ncard=1 := count
      have size' := complement_order T.deleted
      exact Odd32WideRoutes.extend G T B Odd32ShortOrdinaryAdvance11.short_detours
        (by omega) (by omega) (by omega) remaining (fun v=>stock.trans (minimum v))
        noCycle maximal (fun E few=>linked E (by omega)) (by omega) (by omega)
    exact paid H s lo (by omega) (by omega) remaining linked B.standardDeleted (by omega) (by omega)
  have remaining (v : ↥(Dᶜ)) : δ-2≤degree H.Adj v := by
    have old : δ≤degree G.Adj v.val := minimum v.val
    have lost : degree G.Adj v.val≤degree H.Adj v+2 := by
      rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
      · exact OddGeneralDeletionMargin.degree_loss T v
      exact OddSevenCycleLossTwo.degree_loss T v
    omega
  have linked := CoupledPathComponents.connected_after_deletion G
    (k:=Odd32TriangleAdvance.routes m) (allowance:=5) (fun S few=>connected S (by omega)) D fewer
  have free (x y z : ↥(Dᶜ)) (xy : H.Adj x y) (xz : H.Adj x z) : ¬H.Adj y z :=
    odd35NoTriangle% G T (by omega) x.val y.val z.val xy xz
  exact Odd32TriangleAdvance.extend H m stockFree (by omega) (by omega)
    remaining linked free B.standardDeleted B.long (by omega)

theorem oracle (paid : Paid) : Odd32LateDeparture.CycleOracle := by
  intro V _ G lower upper minimum connected
  classical
  by_cases cycle : (labelled G).HasCycleLength 65
  · exact Or.inr cycle
  let s : Fin 258 := ⟨Fintype.card V,by omega⟩
  have lo : 129≤s.val := lower
  obtain ⟨stock,dense,_,_,_,loLinks,_⟩ := transfer_budget s lo
  change 41≤Odd32Ramp.minimumDegree 32 (Fintype.card V) at stock
  have enough : Fintype.card V+14≤4*Odd32Ramp.minimumDegree 32 (Fintype.card V) := dense
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  obtain ⟨p,pBound,⟨B⟩⟩ := OddShortBicycle14.short_bicycle G minimum (by omega) enough
    (fun S few=>connected S (by change 23≤Odd32LateRows.links (Fintype.card V) at loLinks;omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have startBound : start≤65+1 := by have cap := T.small; dsimp [start]; omega
  have next : ∀ n : Nat, HasLength G n → n<65 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness below
    obtain ⟨t',p',T',⟨B'⟩,equal⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G paid s rfl lo minimum connected cycle T' B' (by omega)
    exact ⟨d,one,two,by simpa only [equal] using after⟩
  obtain ⟨n,atLeast,atMost,found⟩ := BicycleAdvance.reach_window next initial startBound
  obtain ⟨t',p',T',⟨B'⟩,equal⟩ := found
  have cycles := BicycleCyclePair.cycles T' B'
  right
  rcases (show n=65 ∨ n=66 by omega) with hit | extra
  · simpa only [equal,hit] using cycles.2
  · have exactLength : p'+t'=65 := by omega
    simpa only [exactLength] using cycles.1

theorem ramsey (paid : Paid) : Erdos556.RamseyProperty 65 257 :=
  Odd32LateDeparture.ramsey (oracle paid)

#print axioms ramsey
end Erdos556External.Odd32CycleMixed
