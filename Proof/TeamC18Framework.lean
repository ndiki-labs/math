module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all Even18SeedBicycle
import all C18Plans
import all C18ShortAdvance
import all ShortBicycleGrowth
import all C32ShortenEight
import all Odd37CloseDetour15
import all TeamC18Foundation
import all TeamSmallEvenSeeds
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC18Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "c18Triangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (order : Fin 70),
    36≤order.val →
    (∀ v,C18ProfileTables.degree order.val-1≤degree G.Adj v) →
    Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C18ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : C18DeparturePlan.Plan order.val (C18ProfileTables.degree order.val) (C18ProfileTables.links order.val) p,
    12≤p → p≤15 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),(∀ a b,P.vertex a≠Q.vertex b) →
    (¬ShortExteriorSplice.ExtendsBy P (17-p)) →
    (∀ r : Nat,7≤r → r+2≤plan.width → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

def LongDetours : Prop :=
  ∀ {V : Type} [Fintype V] {s d p q : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → Fintype.card V=s-1 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ i j,P.vertex i≠Q.vertex j) → 7≤q →
    ((∃ a,4≤a ∧ a≤6 ∧ TeamC32LongDetours.LongMargin s d p q a) ∨ C18DeparturePlan.additional s d p q) →
    Extends P ∨ OutsideExtension P Q

theorem cycle_of_triangle {V : Type} [Fintype V] (G : SimpleGraph V)
    (ordinaryClose : Closer) (advanceLong : LongDetours) (order : Fin 70) (lower : 36≤order.val)
    (size : Fintype.card V=order.val)
    (minimum : ∀ v, C18ProfileTables.degree order.val≤degree G.Adj v)
    (connected : ∀ S : Set V, S.ncard<C18ProfileTables.links order.val → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 18 := by
  classical
  let δ := C18ProfileTables.degree order.val
  let links := C18ProfileTables.links order.val
  have checked : ∀ s : Fin 70,36≤s.val →
      s.val+4≤4*C18ProfileTables.degree s.val ∧ 13≤C18ProfileTables.degree s.val ∧
      10≤C18ProfileTables.links s.val := by decide +kernel
  obtain ⟨density,degreeFloor,linkFloor⟩ := checked order lower
  change order.val+4≤4*δ at density
  change 13≤δ at degreeFloor
  change 10≤links at linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := Even18SeedBicycle.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits 15
  have pCap : p≤15 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=15) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤15) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (c18Triangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤15
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=16 ∨ p+d=17 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=18 by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=18 by omega] using pair.1)
  let D := T.deleted
  have deleted : D={T.path.vertex ⟨2,by decide⟩} := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      have index : j=(⟨2,by decide⟩ : Fin 3) := Fin.ext (by
        change j.val=2
        change j.val≠0 ∧ j.val≠1 at hj
        have h := j.isLt
        omega)
      simp only [index,Set.mem_singleton_iff]
    · intro member
      have same : v=T.path.vertex ⟨2,by decide⟩ := Set.mem_singleton_iff.mp member
      exact ⟨⟨2,by decide⟩,by decide,same.symm⟩
  have removed : D.ncard=1 := by rw [deleted];simp
  let G0 := G.induce Dᶜ
  let P : Path G0.Adj (p+1) := B.standardDeleted
  have minimum0 (v : ↥(Dᶜ)) : δ-1≤degree G0.Adj v := by
    have old := minimum v.val
    have loss : degree G.Adj v.val≤degree G0.Adj v+1 := by
      simpa only [removed] using degree_after_deletion G D v
    omega
  have order0 : Fintype.card ↥(Dᶜ)+1=Fintype.card V := by
    simpa only [removed] using complement_order D
  have margin : Fintype.card ↥(Dᶜ)+1≤4*(δ-1) := by omega
  have network : ∀ S : Set ↥(Dᶜ),S.ncard<links-1 → (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=links-1) (allowance:=1)
      (fun U few=>connected U (by omega)) D (by omega)
  have absent0 : ¬Extends P := absent
  have localSize : Fintype.card ↥(Dᶜ)=order.val-1 := by omega
  have pFrom : EvenAdaptiveDetourNumbers.pathStart (Fintype.card V) δ≤p := by
    by_contra! early
    unfold EvenAdaptiveDetourNumbers.pathStart at early
    have first := Nat.min_le_left (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    have last := Nat.min_le_right (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    exact absent0 ((c18Triangle% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  have noGrowth : ¬ShortExteriorSplice.ExtendsBy P (17-p) := by
    intro growth
    obtain ⟨d,positive,small,witness⟩ := ShortBicycleGrowth.fixed_base T B growth
    by_cases room : p+d≤15
    · have bound := optimal (p+d) room witness
      omega
    obtain ⟨grown⟩ := witness
    have pair := BicycleCyclePair.cycles T grown
    rcases (show p+d=16 ∨ p+d=17 by omega) with first|last
    · exact cycleFree (by simpa only [show p+d+1+1=18 by omega] using pair.2)
    exact cycleFree (by simpa only [show p+d+1=18 by omega] using pair.1)
  have pLong : 12≤p := by
    by_contra! short
    exact noGrowth (C18ShortAdvance.advance G0 minimum0 (by omega) network (by omega) margin P B.long (by omega))
  have scheduled := C18PathBook.paths order lower
  obtain ⟨chosen⟩ := scheduled p pLong pCap (by simpa only [size] using pFrom)
  rcases C18DeparturePlan.route G0 P chosen localSize minimum0 absent0 network pLong pCap
    with ⟨i,j,apart,near,q,long,Q,fresh,enter,leave⟩ | small
  · have longer (r : Nat) (rLong : 7≤r) (rBudget : r+2≤chosen.width)
        (R : Path G0.Adj (r+1)) (clean : ∀ a b,P.vertex a≠R.vertex b) :
        Extends P ∨ OutsideExtension P R :=
      advanceLong G0 minimum0 localSize P R clean rLong (chosen.detours r rLong rBudget)
    exact absent0 (ordinaryClose G0 order lower minimum0 localSize network chosen pLong pCap
      long P Q fresh noGrowth longer i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.TeamC18Bicycle


namespace Erdos556External.TeamC18CloseKernel

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
open C18ProfileTables
open C18DeparturePlan
set_option autoImplicit false

def Shortener : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (order : Fin 70),
    36≤order.val →
    (∀ v,C18ProfileTables.degree order.val-1≤TwoPathExtension.degree G.Adj v) → Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C18ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : Plan order.val (C18ProfileTables.degree order.val) (C18ProfileTables.links order.val) p, 12≤p → p≤15 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b,P.vertex a≠Q.vertex b) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) →
      ¬Extends P → j.val-i.val<q →
      ∃ r : Nat,3≤r ∧ r≤j.val-i.val ∧ ∃ R : Path G.Adj (r+1),
        R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
        ∀ a b,P.vertex a≠R.vertex b

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {p r : Nat} (G : SimpleGraph V) (order : Fin 70),
    36≤order.val →
    (∀ v,C18ProfileTables.degree order.val-1≤TwoPathExtension.degree G.Adj v) → Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C18ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : Plan order.val (C18ProfileTables.degree order.val) (C18ProfileTables.links order.val) p, 12≤p → p≤15 → 3≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
    (¬ShortExteriorSplice.ExtendsBy P (17-p)) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (R.vertex 0) → G.Adj (R.vertex (Fin.last r)) (P.vertex j) →
      Extends P ∨ OutsideExtension P R

theorem close (shorten : Shortener) (small : ShortDetours) : TeamC18Bicycle.Closer := by
  intro V _ p q G order row minimum size network plan pLong roof qLong
    P Q apart noGrowth longer i j separated near enter leave
  let span := plan.width
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤span := by dsimp only [target,span];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    (show ∃ r : Nat, 3≤r ∧ r≤target ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
      ∀ a b,P.vertex a≠R.vertex b from by
      by_cases within : q≤target
      · exact ⟨q,qLong,within,Q,rfl,rfl,apart⟩
      exact shorten G order row minimum size network plan pLong roof qLong P Q apart i j separated near enter leave noStandard
        (by omega))
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases short : length≤6
      · have inEdge : G.Adj (P.vertex i) (R.vertex 0) := by
          rw [show R.vertex 0=Q.vertex 0 from start]
          exact enter
        have outEdge : G.Adj (R.vertex (Fin.last length)) (P.vertex j) := by
          rw [show R.vertex (Fin.last length)=Q.vertex (Fin.last q) from finish]
          exact leave
        exact small G order row minimum size network plan pLong roof long short P R newApart noGrowth i j separated near inEdge outEdge
      exact longer length (by omega) (by omega) R newApart
    rcases extension with ready | outside
    · exact noStandard ready
    obtain ⟨d,one,two,U,uStart,uEnd,uApart⟩ := outside
    have eligibleLonger : eligible (length+d) :=
      ⟨by omega,U,uStart.trans start,uEnd.trans finish,uApart⟩
    have contradict : length+d≤length := Nat.le_findGreatest (by omega) eligibleLonger
    omega
  apply noStandard
  apply bridge_detour P R newApart i j (by omega) (by dsimp only [target] at within;omega)
    (by dsimp only [target] at nearEnough;omega)
  · rw [start]
    exact enter
  · rw [finish]
    exact leave

#print axioms close

end Erdos556External.TeamC18CloseKernel

namespace Erdos556External.TeamC18Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
open TeamC18Profile (Payment)
set_option autoImplicit false
set_option maxHeartbeats 0

theorem from_profile {paid : Payment} (cut : TeamC18Core.CutEngine paid)
    (profile : TeamC18Profile.Profile 9 paid)
    (stockMatches : ∀ s, profile.degree s=C18ProfileTables.degree s)
    (linksMatch : ∀ s, profile.links s=C18ProfileTables.links s)
    (ordinaryClose : TeamC18Bicycle.Closer) (advanceLong : TeamC18Bicycle.LongDetours) : RamseyProperty 18 69 := by
  classical
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := TeamC18Core.recruit (k:=9) rfl TeamC18Seeds.order34 TeamC18Seeds.order35 profile colour symmetric absence
  let V := {v : Fin 69 // v∈K.vertices}
  let : Fintype V := List.Subtype.fintype K.vertices
  let δ := profile.degree K.vertices.length
  let links := profile.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have lo : 36≤Fintype.card V := by
    rw [size]
    have lower := K.lower
    have regular := K.regular
    change 34<K.vertices.length at lower
    omega
  have hi : Fintype.card V<70 := by
    rw [size]
    have upper := K.upper
    change K.vertices.length≤69 at upper
    omega
  let order : Fin 70 := ⟨Fintype.card V,hi⟩
  have lower : 36≤order.val := lo
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      have sameCard {α : Type} (left right : Fintype α) :
          @Fintype.card α left = @Fintype.card α right :=
        (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
      exact Eq.trans (sameCard _ _) reference
    rw [degreeEq]
    exact K.degree v.val v.property
  have actualMinimum (v : V) : C18ProfileTables.degree order.val≤degree K.graph.Adj v := by
    simpa only [order,←size,←stockMatches,δ] using minimum v
  have actualConnectivity (D : Set V) (few : D.ncard<C18ProfileTables.links order.val) :
      (K.graph.induce Dᶜ).Connected := by
    have indexed : order.val=K.vertices.length := size
    have available : D.ncard<profile.links K.vertices.length := by
      rw [linksMatch,←indexed]
      exact few
    exact TeamC18Core.Core.connected_after_deletion (by decide) cut K D available
  have cycle := TeamC18Bicycle.cycle_of_triangle K.graph ordinaryClose advanceLong order lower rfl actualMinimum
    actualConnectivity triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_profile

end Erdos556External.TeamC18Ramsey
