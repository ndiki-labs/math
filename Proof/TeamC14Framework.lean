module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all SmallSeedBicycle
import all C16DepartureSeven
import all C18ShortAdvance
import all ShortBicycleGrowth
import all C32ShortenEight
import all Odd37CloseDetour15
import all TeamC14Foundation
import all TeamSmallEvenSeeds
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC14Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "c14Triangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (order : Fin 54),
    28≤order.val →
    (∀ v,C14ProfileTables.degree order.val-1≤degree G.Adj v) →
    Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C14ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    8≤p → p≤11 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),(∀ a b,P.vertex a≠Q.vertex b) →
    (¬ShortExteriorSplice.ExtendsBy P (13-p)) →
    ∀ (i j : Fin (p+1)), ((i.val+6=j.val ∧ (p=11 → order.val<42)) ∨ (p=11 ∧ 42≤order.val ∧ i.val+7=j.val)) →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

theorem cycle_of_triangle {V : Type} [Fintype V] (G : SimpleGraph V)
    (ordinaryClose : Closer) (order : Fin 54) (lower : 28≤order.val)
    (size : Fintype.card V=order.val)
    (minimum : ∀ v, C14ProfileTables.degree order.val≤degree G.Adj v)
    (connected : ∀ S : Set V, S.ncard<C14ProfileTables.links order.val → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 14 := by
  classical
  let δ := C14ProfileTables.degree order.val
  let links := C14ProfileTables.links order.val
  have checked : ∀ s : Fin 54,28≤s.val →
      s.val+4≤4*C14ProfileTables.degree s.val ∧ 11≤C14ProfileTables.degree s.val ∧
      8≤C14ProfileTables.links s.val := by decide +kernel
  obtain ⟨density,degreeFloor,linkFloor⟩ := checked order lower
  change order.val+4≤4*δ at density
  change 11≤δ at degreeFloor
  change 8≤links at linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := SmallSeedBicycle.at14 G minimum T
    (by omega) (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits 11
  have pCap : p≤11 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=11) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤11) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (c14Triangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤11
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=12 ∨ p+d=13 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=14 by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=14 by omega] using pair.1)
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
  have noGrowth : ¬ShortExteriorSplice.ExtendsBy P (13-p) := by
    intro growth
    obtain ⟨d,positive,small,witness⟩ := ShortBicycleGrowth.fixed_base T B growth
    by_cases room : p+d≤11
    · have bound := optimal (p+d) room witness
      omega
    obtain ⟨grown⟩ := witness
    have pair := BicycleCyclePair.cycles T grown
    rcases (show p+d=12 ∨ p+d=13 by omega) with first|last
    · exact cycleFree (by simpa only [show p+d+1+1=14 by omega] using pair.2)
    exact cycleFree (by simpa only [show p+d+1=14 by omega] using pair.1)
  have pLong : 8≤p := by
    by_contra! short
    exact noGrowth (C18ShortAdvance.grow_to (t:=13) G0 minimum0 (by omega) network (by omega) margin P B.long (by omega) (by omega))
  by_cases wide : p=11 ∧ 42≤order.val
  · have checkedWide : ∀ s : Fin 54,42≤s.val →
        12≤C14ProfileTables.degree s.val ∧ 9≤C14ProfileTables.links s.val := by decide +kernel
    obtain ⟨deg,link⟩ := checkedWide order wide.2
    change 12≤δ at deg
    change 9≤links at link
    rcases C16DepartureSeven.route G0 P minimum0 absent0 network (by omega) margin (by omega) (by omega) (by omega)
      with ⟨i,j,apart,q,long,Q,fresh,enter,leave⟩ | small
    · exact absent0 (ordinaryClose G0 order lower minimum0 localSize network pLong pCap
        long P Q fresh noGrowth i j (Or.inr ⟨wide.1,wide.2,apart⟩) enter leave)
    rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
    · omega
    · omega
  rcases C16DepartureSeven.route_width (w:=6) G0 P minimum0 absent0 network (by omega) margin (by omega) (by decide) (by omega) (by omega)
    with ⟨i,j,apart,q,long,Q,fresh,enter,leave⟩ | small
  · exact absent0 (ordinaryClose G0 order lower minimum0 localSize network pLong pCap
      long P Q fresh noGrowth i j (Or.inl ⟨apart,by omega⟩) enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.TeamC14Bicycle


namespace Erdos556External.TeamC14CloseKernel

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
open C14ProfileTables
set_option autoImplicit false

def Shortener : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (order : Fin 54),
    28≤order.val →
    (∀ v,C14ProfileTables.degree order.val-1≤TwoPathExtension.degree G.Adj v) → Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C14ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    8≤p → p≤11 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b,P.vertex a≠Q.vertex b) →
    ∀ (i j : Fin (p+1)), ((i.val+6=j.val ∧ (p=11 → order.val<42)) ∨ (p=11 ∧ 42≤order.val ∧ i.val+7=j.val)) →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) →
      ¬Extends P → (¬ShortExteriorSplice.ExtendsBy P (13-p)) → j.val-i.val<q →
      ∃ r : Nat,3≤r ∧ r≤j.val-i.val ∧ ∃ R : Path G.Adj (r+1),
        R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
        ∀ a b,P.vertex a≠R.vertex b

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {p r : Nat} (G : SimpleGraph V) (order : Fin 54),
    28≤order.val →
    (∀ v,C14ProfileTables.degree order.val-1≤TwoPathExtension.degree G.Adj v) → Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C14ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    8≤p → p≤11 → 3≤r → r≤5 → (r=5 → p=11 ∧ 42≤order.val) →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
    (¬ShortExteriorSplice.ExtendsBy P (13-p)) →
    ∀ (i j : Fin (p+1)), ((i.val+6=j.val ∧ (p=11 → order.val<42)) ∨ (p=11 ∧ 42≤order.val ∧ i.val+7=j.val)) →
      G.Adj (P.vertex i) (R.vertex 0) → G.Adj (R.vertex (Fin.last r)) (P.vertex j) →
      Extends P ∨ OutsideExtension P R

theorem close (shorten : Shortener) (small : ShortDetours) : TeamC14Bicycle.Closer := by
  intro V _ p q G order row minimum size network pLong roof qLong
    P Q apart noGrowth i j separated enter leave
  classical
  by_contra noStandard
  let target := j.val-i.val
  have exactSpan : target=6 ∨ (target=7 ∧ p=11 ∧ 42≤order.val) := by dsimp only [target];omega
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
      exact shorten G order row minimum size network pLong roof qLong P Q apart i j separated enter leave noStandard noGrowth
        (by omega))
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases short : length≤5
      · have inEdge : G.Adj (P.vertex i) (R.vertex 0) := by
          rw [show R.vertex 0=Q.vertex 0 from start]
          exact enter
        have outEdge : G.Adj (R.vertex (Fin.last length)) (P.vertex j) := by
          rw [show R.vertex (Fin.last length)=Q.vertex (Fin.last q) from finish]
          exact leave
        exact small G order row minimum size network pLong roof long short (by omega) P R newApart noGrowth i j separated inEdge outEdge
      omega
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

end Erdos556External.TeamC14CloseKernel

namespace Erdos556External.TeamC14Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
open TeamC14Profile (Payment)
set_option autoImplicit false
set_option maxHeartbeats 0

theorem from_profile {paid : Payment} (cut : TeamC14Core.CutEngine paid)
    (profile : TeamC14Profile.Profile 7 paid)
    (stockMatches : ∀ s, profile.degree s=C14ProfileTables.degree s)
    (linksMatch : ∀ s, profile.links s=C14ProfileTables.links s)
    (ordinaryClose : TeamC14Bicycle.Closer) : RamseyProperty 14 53 := by
  classical
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := TeamC14Core.recruit (k:=7) rfl TeamC14Seeds.order26 TeamC14Seeds.order27 profile colour symmetric absence
  let V := {v : Fin 53 // v∈K.vertices}
  let : Fintype V := List.Subtype.fintype K.vertices
  let δ := profile.degree K.vertices.length
  let links := profile.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have lo : 28≤Fintype.card V := by
    rw [size]
    have lower := K.lower
    have regular := K.regular
    change 26<K.vertices.length at lower
    omega
  have hi : Fintype.card V<54 := by
    rw [size]
    have upper := K.upper
    change K.vertices.length≤53 at upper
    omega
  let order : Fin 54 := ⟨Fintype.card V,hi⟩
  have lower : 28≤order.val := lo
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      have sameCard {α : Type} (left right : Fintype α) :
          @Fintype.card α left = @Fintype.card α right :=
        (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
      exact Eq.trans (sameCard _ _) reference
    rw [degreeEq]
    exact K.degree v.val v.property
  have actualMinimum (v : V) : C14ProfileTables.degree order.val≤degree K.graph.Adj v := by
    simpa only [order,←size,←stockMatches,δ] using minimum v
  have actualConnectivity (D : Set V) (few : D.ncard<C14ProfileTables.links order.val) :
      (K.graph.induce Dᶜ).Connected := by
    have indexed : order.val=K.vertices.length := size
    have available : D.ncard<profile.links K.vertices.length := by
      rw [linksMatch,←indexed]
      exact few
    exact TeamC14Core.Core.connected_after_deletion (by decide) cut K D available
  have cycle := TeamC14Bicycle.cycle_of_triangle K.graph ordinaryClose order lower rfl actualMinimum
    actualConnectivity triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_profile

end Erdos556External.TeamC14Ramsey
