module
import all Odd67Routes
import all OddGeneralLongBudget

/-! A wider admissible span permits a smaller retained route count
in the triangle-free branch of the shorter odd departures. -/
namespace Erdos556External.OddNarrowRoutes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def routes (m : Nat) : Nat := if m=48 then 22 else 24
def links (m : Nat) : Nat := routes m+5

theorem link_floor (m : Nat) : 26≤links m := by unfold links routes;split_ifs <;> omega
theorem route_floor (m : Nat) : 17≤routes m := by unfold routes;split_ifs <;> omega
theorem route_roof (m : Nat) : routes m≤24 := by unfold routes;split_ifs <;> omega

def threshold (m p : Nat) : Nat := min (routes m+1) (p+2)
def width (m p : Nat) : Nat :=
  let stock := threshold m p-1
  if shortCapacity p<stock then 8 else max 14 ((p-(stock-1))/((stock-1)/8)+1)

private def Geometry (m : Nat) : Prop :=
  ∀ p : Fin (2*m-1), 17≤p.val →
    8≤width m p.val ∧ Enough p.val (width m p.val) (threshold m p.val-1)

private theorem geometry (m : Nat) (lo : 48≤m) (hi : m≤49) : Geometry m := by
  unfold Geometry
  rcases (show m=48 ∨ m=49 by omega) with rfl|rfl <;> decide +kernel

theorem enough {m p : Nat} (lo : 48≤m) (hi : m≤49) (start : 17≤p) (last : p≤2*m-2) :
    8≤width m p ∧ Enough p (width m p) (threshold m p-1) :=
  geometry m lo hi ⟨p,by omega⟩ start

theorem components_or_route {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lo : 48≤m) (hi : m≤49) (start : 17≤p) (last : p≤2*m-2)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : p+6≤4*(δ-routes m))
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) :
    (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) ∨
    ∃ i j : Fin (p+1), (i.val + 8 ≤ j.val) ∧ (j.val ≤ i.val + width m p) ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  have count : threshold m p-1≤routes m := by unfold threshold;omega
  have enoughThreshold : 7≤threshold m p := by
    have floor := route_floor m
    unfold threshold
    omega
  have estimate : p+6≤4*(δ-(threshold m p-1)) :=
    margin.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left count _))
  rcases EvenExteriorBlock.recruit (threshold := threshold m p) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ⟨wide,spaced⟩ := enough lo hi start last
    exact Or.inr (EvenAdaptiveExteriorRoutes.route_from_block G
      (fun D few=>connected D (few.trans_le count)) P block enoughThreshold
      (Nat.min_le_right _ _) wide spaced)
  exact Or.inl small

private instance (p q a δ : Nat) : Decidable (OddGeneralLongBudget.margin true p q a δ) := by
  unfold OddGeneralLongBudget.margin
  infer_instance

private def checked (m p q : Nat) : Bool :=
  decide (OddGeneralLongBudget.margin true p q 4 (m+7)) ||
    (decide (OddGeneralLongBudget.margin true p q 5 (m+7)) ||
      decide (OddGeneralLongBudget.margin true p q 6 (m+7)))

private def verify (m : Nat) : Bool :=
  (List.range (2*m-18)).all fun i =>
    let p := 17+i
    (List.range (width m p-8)).all fun j => checked m p (7+j)

private theorem verified (m : Nat) (lo : 48≤m) (hi : m≤49) : verify m=true := by
  rcases (show m=48 ∨ m=49 by omega) with rfl|rfl <;> decide +kernel

private theorem sectors {m p q : Nat} (lo : 48≤m) (hi : m≤49) (floor : 17≤p) (last : p≤2*m-2)
    (qLow : 7≤q) (qTop : q+2≤width m p) :
    ∃ a,4≤a ∧ a≤6 ∧ OddGeneralLongBudget.margin true p q a (m+7) := by
  have row := List.all_eq_true.mp (verified m lo hi) (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  rcases Bool.or_eq_true_iff.mp column with a | other
  · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
  rcases Bool.or_eq_true_iff.mp other with a | a
  · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true a⟩

theorem lift {m p q δ : Nat} (lo : 48≤m) (hi : m≤49) (stock : m+7≤δ)
    (floor : 17≤p) (last : p≤2*m-2) (qLow : 7≤q) (qTop : q+2≤width m p) :
    ∃ a,4≤a ∧ a≤6 ∧ OddGeneralLongBudget.margin true p q a δ := by
  obtain ⟨a,lower,upper,first,second⟩ := sectors lo hi floor last qLow qTop
  refine ⟨a,lower,upper,first,?_⟩
  have gain := Nat.mul_le_mul_left (a-4) stock
  omega

#print axioms components_or_route
#print axioms lift
end Erdos556External.OddNarrowRoutes
