module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all Erdos556External.SeedBicycleWithDeletionBudget
import all C50ExteriorCyclicRoutes
import all Erdos556External.EvenAdaptiveDetourNumbers
import all Odd36CloseDetour14
import all OddPathTen14
import all OddPathNine12
import all OddPathEleven14
import all OddFourDetour14
import all Odd36FiveDetour
import all Odd36SixDetour
import all OddLongDetoursCharged
import all C50CyclicDetourNumbers
import all Even50CloseDetour13
import all Even50FourDetour
import all Even50FiveDetour
import all Even50SixDetour

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.TeamC50Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "adaptiveC50Triangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

private theorem short_detours_weak : Even50CloseDetour13.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong roof kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact Even50FourDetour.extend G minimum margin stock P Q apart
  · exact Even50FiveDetour.extend G minimum margin stock pLong P Q apart
  exact Even50SixDetour.extend G minimum margin stock pLong roof P Q apart

private theorem short_detours : Odd36CloseDetour14.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact OddFourDetour14.extend G minimum margin pLong P Q apart
  · exact Odd36FiveDetour.extend G minimum margin stock pLong P Q apart
  exact Odd36SixDetour.extend G minimum margin stock pLong P Q apart

theorem close_detour {V : Type} [Fintype V] {s d links p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v, d-1≤degree G.Adj v) (shortStock : 16≤d-1) (size : Fintype.card V=s-1)
    (margin : Fintype.card V+13≤4*(d-1))
    (stock : Fintype.card V+14≤4*(d-1) ∨ 40≤d-1)
    (plan : C50CyclicDetourNumbers.PathPlan s d links p)
    (pLong : 10≤p) (pRoof : p≤47) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+plan.width)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  have longer (r : Nat) (rLong : 7≤r) (rBudget : r+2≤plan.width)
      (R : Path G.Adj (r+1)) (fresh : ∀ a b,P.vertex a≠R.vertex b) :
      Extends P ∨ OutsideExtension P R := by
    obtain ⟨count, lower, upper, h⟩ := plan.detours r rLong rBudget
    unfold C50CyclicDetourNumbers.LongMargin at h
    rw [←size] at h
    exact OddLongDetoursCharged.extend G minimum P R fresh rLong ⟨count,lower,upper,h⟩
  rcases stock with strong|stock
  · by_cases short : p<12
    · rcases (show p=10 ∨ p=11 by omega) with rfl|rfl
      · exact OddPathTen14.extend G minimum shortStock strong P
      exact OddPathEleven14.extend G minimum shortStock strong P
    have enough : 11≤d-1 := by have budget:=plan.margin;omega
    exact Odd36CloseDetour14.close_detour G short_detours minimum strong enough
      (by omega) qLong P Q apart longer i j separated near enter leave
  exact Even50CloseDetour13.close_detour G short_detours_weak minimum margin stock pLong pRoof
    qLong P Q apart longer i j separated near enter leave

theorem cycle_of_triangle {V : Type} [Fintype V] {δ links : Nat} (G : SimpleGraph V)
    (plan : C50CyclicDetourNumbers.OrderPlan 25 (Fintype.card V) δ links)
    (minimum : ∀ v, δ≤degree G.Adj v)
    (orderLower : 98<Fintype.card V)
    (connected : ∀ S : Set V, S.ncard<links → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength (50) := by
  classical
  have density := plan.density
  have degreeFloor := plan.degree
  have linkFloor := plan.linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := SeedBicycleWithDeletionBudget.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits (47)
  have pCap : p≤47 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=47) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤47) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (adaptiveC50Triangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤47
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=48 ∨ p+d=49 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=50 by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=50 by omega] using pair.1)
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
  have margin : Fintype.card ↥(Dᶜ)+13≤4*(δ-1) := by omega
  have stock : Fintype.card ↥(Dᶜ)+14≤4*(δ-1) ∨ 40≤δ-1 := by
    rcases plan.stock with mode|mode
    · exact Or.inl (by omega)
    exact Or.inr (by omega)
  have lower : 30≤δ-1 := by omega
  have absent0 : ¬Extends P := absent
  have pFrom : EvenAdaptiveDetourNumbers.pathStart (Fintype.card V) δ≤p := by
    by_contra! early
    unfold EvenAdaptiveDetourNumbers.pathStart at early
    have first := Nat.min_le_left (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    have last := Nat.min_le_right (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    exact absent0 ((adaptiveC50Triangle% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  let chosen := plan.paths p pFrom pCap
  have extend_nine (l : Nat) (nine : l=9) (R : Path G0.Adj (l+1)) : Extends R := by
    subst l
    exact OddPathNine12.extend G0 minimum0 (by omega) (by omega) R
  have pLong : 10≤p := by
    have lowerPath := Nat.le_trans plan.start pFrom
    by_contra! short
    have pIsNine : p=9 := by omega
    exact absent0 (extend_nine p pIsNine P)
  have connected0 (S : Set ↥(Dᶜ)) (small : S.ncard<chosen.threshold-1) :
      (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=chosen.threshold-1) (allowance:=1)
      (fun U few => connected U (by have h := chosen.connected;omega)) D (by omega) S small
  rcases EvenExteriorBlock.recruit (threshold := max 7 (chosen.threshold-1)) G0 minimum0
      (by omega) P chosen.margin absent0
      with ⟨⟨block⟩⟩ | small
  · obtain ⟨i,j,apart,near,q,long,Q,fresh,enter,leave⟩ :=
      C50ExteriorCyclicRoutes.route_from_block G0 connected0 P block
        (by omega) (by have h:=chosen.large;omega) (by omega)
        (by have h:=chosen.fits;omega) chosen.wide chosen.departs
    exact absent0 (close_detour G0 minimum0 (by omega) (by omega) margin stock chosen pLong pCap long
      P Q fresh i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.TeamC50Bicycle
