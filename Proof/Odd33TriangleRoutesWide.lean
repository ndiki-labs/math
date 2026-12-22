module
import all Odd67Routes
import all Odd33TriangleSpacing

/-! A wider admissible span permits a smaller retained route count
in the triangle-free branch of the shorter odd departures. -/
namespace Erdos556External.Odd33TriangleRoutesWide
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def routes (_m : Nat) : Nat := 21
def links (m : Nat) : Nat := routes m+5

theorem link_floor (m : Nat) : 26≤links m := by unfold links routes;omega
theorem route_floor (m : Nat) : 17≤routes m := by unfold routes;omega
theorem route_roof (m : Nat) : routes m≤24 := by unfold routes;omega

def threshold (m p : Nat) : Nat := min (routes m+1) (p+2)
def width (m p : Nat) : Nat :=
  let stock := threshold m p-1
  if p=36 ∨ p=37 then 9 else if shortCapacity p<stock then 8 else max 14 ((p-(stock-1))/((stock-1)/8)+1)

private def Geometry (m : Nat) : Prop :=
  ∀ p : Fin (2*m-1), 17≤p.val → ¬(p.val=36 ∨ p.val=37) →
    8≤width m p.val ∧ Enough p.val (width m p.val) (threshold m p.val-1)

private theorem geometry (m : Nat) (lo : 33≤m) (hi : m≤33) : Geometry m := by
  unfold Geometry
  rcases (show m=33 by omega) with rfl
  decide +kernel

theorem enough {m p : Nat} (lo : 33≤m) (hi : m≤33) (start : 17≤p) (last : p≤2*m-3) (regular : ¬(p=36 ∨ p=37)) :
    8≤width m p ∧ Enough p (width m p) (threshold m p-1) :=
  geometry m lo hi ⟨p,by omega⟩ start regular

theorem components_or_route {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lo : 33≤m) (hi : m≤33) (start : 17≤p) (last : p≤2*m-3)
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
  by_cases special : p=36 ∨ p=37
  · have cap : p≤37 := by omega
    have enough : p+6≤4*(δ-21) := by
      simpa only [routes] using margin
    simp only [width,ite_eq_left special]
    rcases EvenExteriorBlock.recruit (threshold:=22) G minimum (by decide) P enough absent with ⟨⟨block⟩⟩ | small
    · exact Or.inr (OddSelectExteriorRoutes.route_from_block G
        (fun D few => connected D (by simpa only [routes] using few)) P block
        (by decide) (by omega) (Odd33TriangleSpacing.select cap))
    exact Or.inl small
  have count : threshold m p-1≤routes m := by unfold threshold;omega
  have enoughThreshold : 7≤threshold m p := by
    have floor := route_floor m
    unfold threshold
    omega
  have estimate : p+6≤4*(δ-(threshold m p-1)) :=
    margin.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left count _))
  rcases EvenExteriorBlock.recruit (threshold := threshold m p) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ⟨wide,spaced⟩ := enough lo hi start last special
    exact Or.inr (EvenAdaptiveExteriorRoutes.route_from_block G
      (fun D few=>connected D (few.trans_le count)) P block enoughThreshold
      (Nat.min_le_right _ _) wide spaced)
  exact Or.inl small

def Budget (p q a δ : Nat) : Prop :=
  3*(a-1)+q+2+(p+q+1)/((q+1)/4)<9+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<9+(a-4)*δ+p+q+2

private instance (p q a δ : Nat) : Decidable (Budget p q a δ) := by
  unfold Budget
  infer_instance

private def checked (m p q : Nat) : Bool :=
  decide (Budget p q 4 (m+7)) ||
    (decide (Budget p q 5 (m+7)) ||
      decide (Budget p q 6 (m+7)))

private def verify (m : Nat) : Bool :=
  (List.range (2*m-19)).all fun i =>
    let p := 17+i
    (List.range (width m p-8)).all fun j => checked m p (7+j)

private theorem verified (m : Nat) (lo : 33≤m) (hi : m≤33) : verify m=true := by
  rcases (show m=33 by omega) with rfl
  decide +kernel

private theorem sectors {m p q : Nat} (lo : 33≤m) (hi : m≤33) (floor : 17≤p) (last : p≤2*m-3)
    (qLow : 7≤q) (qTop : q+2≤width m p) :
    ∃ a,4≤a ∧ a≤6 ∧ Budget p q a (m+7) := by
  have row := List.all_eq_true.mp (verified m lo hi) (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  rcases Bool.or_eq_true_iff.mp column with a | other
  · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
  rcases Bool.or_eq_true_iff.mp other with a | a
  · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true a⟩

theorem lift {m p q δ : Nat} (lo : 33≤m) (hi : m≤33) (stock : m+7≤δ)
    (floor : 17≤p) (last : p≤2*m-3) (qLow : 7≤q) (qTop : q+2≤width m p) :
    ∃ a,4≤a ∧ a≤6 ∧ Budget p q a δ := by
  obtain ⟨a,lower,upper,first,second⟩ := sectors lo hi floor last qLow qTop
  refine ⟨a,lower,upper,first,?_⟩
  have gain := Nat.mul_le_mul_left (a-4) stock
  omega

#print axioms components_or_route
#print axioms lift
end Erdos556External.Odd33TriangleRoutesWide
