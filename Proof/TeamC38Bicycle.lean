module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all Even20SeedBicycle
import all C50ExteriorCyclicRoutes
import all Erdos556External.EvenAdaptiveDetourNumbers
import all C38CyclicOrderNumbers
import all C38ShortConnectivity

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.TeamC38Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "adaptiveC38Triangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

def Short : Prop :=
  ∀ {V : Type} [Fintype V] {δ p links margin : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → 22≤δ → 6≤margin → Fintype.card V+margin≤4*δ →
    2*p+3 < links+margin → (∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected) →
    ∀ P : Path G.Adj (p+1),3≤p → p≤13 → Extends P

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {s d links p q span : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → 26≤d-1 → Fintype.card V=s-1 → Fintype.card V+6≤4*(d-1) →
    C38CyclicOrderNumbers.Stock s d →
    (∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected) →
    s+34≤4*d+links → 14≤p → p≤35 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),(∀ a b,P.vertex a≠Q.vertex b) →
    (∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
    ∀ i j : Fin (p+1),i.val+8≤ j.val → j.val≤ i.val+span →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

theorem short : Short := by
  intro V _ δ p links margin G minimum stock room dense budget linked P long roof
  exact C38ShortConnectivity.extend G minimum stock room dense budget linked P long roof

theorem close_detour {V : Type} [Fintype V] {s d links p q : Nat} (G : SimpleGraph V) (close : Closer)
    (minimum : ∀ v, d-1≤degree G.Adj v) (shortStock : 26≤d-1) (size : Fintype.card V=s-1)
    (margin : Fintype.card V+6≤4*(d-1))
    (stock : C38CyclicOrderNumbers.Stock s d)
    (network : ∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected)
    (linkBudget : s+34≤4*d+links)
    (plan : C38CyclicOrderNumbers.PathPlan s d links p)
    (pLong : 14≤p) (pRoof : p≤35) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+plan.width)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  have longer (r : Nat) (rLong : 7≤r) (rBudget : r+2≤plan.width)
      (R : Path G.Adj (r+1)) (fresh : ∀ a b,P.vertex a≠R.vertex b) :
      Extends P ∨ OutsideExtension P R := by
    obtain ⟨count, lower, upper, h⟩ := plan.detours r rLong rBudget
    unfold C38CyclicOrderNumbers.LongMargin C46CyclicOrderNumbers.LongMargin at h
    rw [←size] at h
    exact OddLongDetoursCropped.extend G minimum P R fresh rLong ⟨count,lower,upper,h⟩
  exact close G minimum shortStock size margin stock network linkBudget pLong pRoof qLong P Q apart
    longer i j separated near enter leave

theorem cycle_of_triangle {V : Type} [Fintype V] {δ links : Nat} (G : SimpleGraph V)
    (shortAdvance : Short) (ordinaryClose : Closer)
    (plan : C38CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links)
    (minimum : ∀ v, δ≤degree G.Adj v)
    (orderLower : 74<Fintype.card V)
    (shortBudget : Fintype.card V+34≤4*δ+links)
    (connected : ∀ S : Set V, S.ncard<links → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 38 := by
  classical
  have density := plan.density
  have degreeFloor := plan.degree
  have linkFloor := plan.linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := Even20SeedBicycle.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits 35
  have pCap : p≤35 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=35) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤35) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (adaptiveC38Triangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤35
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=36 ∨ p+d=37 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=38 by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=38 by omega] using pair.1)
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
  have margin : Fintype.card ↥(Dᶜ)+6≤4*(δ-1) := by omega
  have network : ∀ S : Set ↥(Dᶜ),S.ncard<links-1 → (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=links-1) (allowance:=1)
      (fun U few=>connected U (by omega)) D (by omega)
  have lower : 26≤δ-1 := by omega
  have absent0 : ¬Extends P := absent
  have pFrom : EvenAdaptiveDetourNumbers.pathStart (Fintype.card V) δ≤p := by
    by_contra! early
    unfold EvenAdaptiveDetourNumbers.pathStart at early
    have first := Nat.min_le_left (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    have last := Nat.min_le_right (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    exact absent0 ((adaptiveC38Triangle% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  have pLong : 14≤p := by
    by_contra! short
    let surplus := 4*(δ-1)-Fintype.card ↥(Dᶜ)
    have dense : Fintype.card ↥(Dᶜ)+surplus≤4*(δ-1) := by dsimp [surplus];omega
    have expense : 2*p+3<links-1+surplus := by dsimp [surplus];omega
    exact absent0 (shortAdvance G0 minimum0 (by omega) (by dsimp [surplus];omega) dense expense
      network P B.long (by omega))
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
    exact absent0 (close_detour G0 ordinaryClose minimum0 lower (by omega) margin plan.stock network shortBudget chosen pLong pCap long
      P Q fresh i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.TeamC38Bicycle
