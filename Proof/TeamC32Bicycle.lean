module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all Even18SeedBicycle
import all C50ExteriorCyclicRoutes
import all TeamC32CyclicNumbers
import all TeamC32ShortRange15
import all C36BicycleGrowth

namespace Erdos556External.TeamC32Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "c32Triangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {s d links p q : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → Fintype.card V=s-1 →
    TeamC32CyclicNumbers.OrderPlan s d links →
    (∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : TeamC32CyclicNumbers.PathPlan s d links p,
    16≤p → p≤29 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),(∀ a b,P.vertex a≠Q.vertex b) →
    (∀ r : Nat,7≤r → r+2≤plan.width → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

theorem cycle_of_triangle {V : Type} [Fintype V] {δ links : Nat} (G : SimpleGraph V)
    (ordinaryClose : Closer)
    (plan : TeamC32CyclicNumbers.OrderPlan (Fintype.card V) δ links)
    (minimum : ∀ v, δ≤degree G.Adj v)
    (orderLower : 64≤Fintype.card V)
    (orderUpper : Fintype.card V<126)
    (stockMatches : TeamC32SeedProfileAudit.stock (Fintype.card V)=δ)
    (linksMatch : TeamC32ShortBook.links (Fintype.card V)=links)
    (connected : ∀ S : Set V, S.ncard<links → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 32 := by
  classical
  have density := plan.density
  have degreeFloor := plan.degree
  have linkFloor := plan.linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := Even18SeedBicycle.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits 29
  have pCap : p≤29 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=29) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤29) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (c32Triangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤29
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=30 ∨ p+d=31 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=32 by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=32 by omega] using pair.1)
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
  have pFrom : EvenAdaptiveDetourNumbers.pathStart (Fintype.card V) δ≤p := by
    by_contra! early
    unfold EvenAdaptiveDetourNumbers.pathStart at early
    have first := Nat.min_le_left (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    have last := Nat.min_le_right (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    exact absent0 ((c32Triangle% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  have pLong : 16≤p := by
    by_contra! short
    let s : Fin 126 := ⟨Fintype.card V,orderUpper⟩
    have originalStock : ∀ v, TeamC32SeedProfileAudit.stock s.val-1≤degree G0.Adj v := by
      change TeamC32SeedProfileAudit.stock (Fintype.card V)=δ at stockMatches
      simpa only [s,stockMatches] using minimum0
    have originalNetwork : ∀ S : Set ↥(Dᶜ),
        S.ncard<TeamC32ShortBook.links s.val-1 → (G0.induce Sᶜ).Connected := by
      simpa only [s,linksMatch] using network
    have growth : C36PathGrowth.ExtendsShort P := by
      by_cases early : p≤12
      · exact TeamC32ShortBook.extend G0 s orderLower order0 originalStock originalNetwork P B.long early
      exact TeamC32ShortRange15.extend G0 s orderLower order0 originalStock originalNetwork P (by omega) (by omega)
    obtain ⟨d,positive,small,witness⟩ := C36BicycleGrowth.fixed_base T B growth
    have bound := optimal (p+d) (by omega) witness
    omega
  let chosen := plan.paths p (by omega) pCap
  have connected0 (S : Set ↥(Dᶜ)) (small : S.ncard<chosen.threshold-1) :
      (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=chosen.threshold-1) (allowance:=1)
      (fun U few => connected U (by have h := chosen.connected;omega)) D (by omega) S small
  rcases C38ExteriorBlock5.recruit (threshold := max 7 (chosen.threshold-1)) G0 minimum0
      (by omega) P chosen.margin absent0
      with ⟨⟨block⟩⟩ | small
  · obtain ⟨i,j,apart,near,q,long,Q,fresh,enter,leave⟩ :=
      C50ExteriorCyclicRoutes.route_from_block G0 connected0 P block
        (by omega) (by have h:=chosen.large;omega) (by omega)
        (by have h:=chosen.fits;omega) chosen.wide chosen.departs
    have longer (r : Nat) (rLong : 7≤r) (rBudget : r+2≤chosen.width)
        (R : Path G0.Adj (r+1)) (clean : ∀ a b,P.vertex a≠R.vertex b) :
        Extends P ∨ OutsideExtension P R :=
      TeamC32LongDetours.extend G0 minimum0 (by omega) P R clean rLong (chosen.detours r rLong rBudget)
    exact absent0 (ordinaryClose G0 minimum0 (by omega) plan network chosen pLong pCap
      long P Q fresh longer i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.TeamC32Bicycle
