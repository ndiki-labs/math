module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all Erdos556External.SeedBicycleWithDeletionBudget
import all Erdos556External.EvenAdaptiveExteriorRoutes
import all Erdos556External.EvenAdaptiveDetourNumbers
import all Erdos556External.Even47ShortDetours
import all Erdos556External.ExactLongDetours
import all Erdos556External.ShortOutsideEightFinite21

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.EvenAdaptiveBicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "adaptiveTriangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

theorem close_detour {V : Type} [Fintype V] {s d links p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v, d-1≤degree G.Adj v) (size : Fintype.card V=s-1)
    (margin : Fintype.card V+21≤4*(d-1))
    (plan : EvenAdaptiveDetourNumbers.PathPlan s d links p)
    (pLong : 17≤p) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+plan.width)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤plan.width := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    ShortOutsideEightFinite21.shorten_eight G minimum margin P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases small : length≤6
      · exact Even47ShortDetours.extend G minimum margin P R newApart pLong long small
      have longDetour : 7≤length := by omega
      have lengthBudget : length+2≤plan.width := by omega
      obtain ⟨count, lower, upper, h⟩ := plan.detours length longDetour lengthBudget
      unfold EvenAdaptiveDetourNumbers.LongMargin at h
      rw [←size] at h
      exact ExactLongDetours.extend G minimum P R newApart longDetour ⟨count,lower,upper,h⟩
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

theorem cycle_of_triangle {V : Type} [Fintype V] {k δ links : Nat} (G : SimpleGraph V)
    (large : 37≤k) (plan : EvenAdaptiveDetourNumbers.OrderPlan k (Fintype.card V) δ links)
    (minimum : ∀ v, δ≤degree G.Adj v)
    (orderLower : 4*k-2<Fintype.card V)
    (connected : ∀ S : Set V, S.ncard<links → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength (2*k) := by
  classical
  have density := plan.density
  have degreeFloor := plan.degree
  have linkFloor := plan.linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := SeedBicycleWithDeletionBudget.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits (2*k-3)
  have pCap : p≤2*k-3 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=2*k-3) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤2*k-3) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (adaptiveTriangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤2*k-3
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=2*k-2 ∨ p+d=2*k-1 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=2*k by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=2*k by omega] using pair.1)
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
  have margin : Fintype.card ↥(Dᶜ)+21≤4*(δ-1) := by omega
  have lower : k+5≤δ-1 := by omega
  have absent0 : ¬Extends P := absent
  have pFrom : EvenAdaptiveDetourNumbers.pathStart (Fintype.card V) δ≤p := by
    by_contra! early
    unfold EvenAdaptiveDetourNumbers.pathStart at early
    have first := Nat.min_le_left (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    have last := Nat.min_le_right (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    exact absent0 ((adaptiveTriangle% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  let chosen := plan.paths p pFrom pCap
  have pLong : 17≤p := Nat.le_trans plan.start pFrom
  have connected0 (S : Set ↥(Dᶜ)) (small : S.ncard<chosen.threshold-1) :
      (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=chosen.threshold-1) (allowance:=1)
      (fun U few => connected U (by have h := chosen.connected;omega)) D (by omega) S small
  rcases EvenExteriorBlock.recruit G0 minimum0
      (show 3≤chosen.threshold from by have h := chosen.large;omega) P chosen.margin absent0
      with ⟨⟨block⟩⟩ | small
  · obtain ⟨i,j,apart,near,q,long,Q,fresh,enter,leave⟩ :=
      EvenAdaptiveExteriorRoutes.route_from_block G0 connected0 P block
        chosen.large chosen.fits chosen.wide chosen.departs
    exact absent0 (close_detour G0 minimum0 (by omega) margin chosen pLong long
      P Q fresh i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.EvenAdaptiveBicycle
