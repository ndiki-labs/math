module
public meta import Lean.PrivateName
import all Odd43PathFourteen
import all OddVariableCloseDetour
import all Odd43OrdinaryRoutes
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd43OrdinaryAdvance18
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

macro "odd43OrdinaryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

private def Budget (p q a δ : Nat) : Prop :=
  3*(a-1)+3*q+(p+q+1)/((q+1)/4)<18+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<18+(a-4)*δ+p+q+2

private instance (p q a δ : Nat) : Decidable (Budget p q a δ) := by
  unfold Budget
  infer_instance

private def enough (p q : Nat) : Bool :=
  decide (Budget p q 4 50) || (decide (Budget p q 5 50) || decide (Budget p q 6 50))

private def verify : Bool :=
  (List.range 68).all fun i =>
    let p := 17+i
    (List.range (Odd43OrdinaryRoutes.width p-8)).all fun j => enough p (7+j)

private theorem verified : verify=true := by decide +kernel

private theorem sectors {p q δ : Nat} (floor : 17≤p) (cap : p≤84)
    (lo : 7≤q) (hi : q+2≤Odd43OrdinaryRoutes.width p) (stock : 50≤δ) :
    ∃ a,4≤a ∧ a≤6 ∧ Budget p q a δ := by
  have row := List.all_eq_true.mp verified (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  have chosen : ∃ a,4≤a ∧ a≤6 ∧ Budget p q a 50 := by
    rcases Bool.or_eq_true_iff.mp column with a | other
    · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
    rcases Bool.or_eq_true_iff.mp other with a | a
    · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
    exact ⟨6,by decide,by decide,of_decide_eq_true a⟩
  obtain ⟨a,lower,upper,first,second⟩ := chosen
  refine ⟨a,lower,upper,first,?_⟩
  have gain := Nat.mul_le_mul_left (a-4) stock
  omega

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lower : 43≤m) (upper : m≤43) (last : p≤2*m-2)
    (stock : m+7≤δ) (density : Fintype.card V+18≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤13
  · exact odd43OrdinaryShort% G minimum (by omega) (by omega) P start
  by_cases long : 17≤p
  swap
  · exact Odd43PathFourteen.extend G lower (Or.inl rfl) (by omega) (by omega)
      ambient minimum connected P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-25) := by omega
  rcases Odd43OrdinaryRoutes.components_or_route G (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply OddVariableCloseDetour.close_detour G minimum (by omega) long Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := sectors (δ:=δ) long (by omega) rlo rhi (by omega)
  unfold Budget at checked
  apply ExactLongDetours.extend G minimum P R disjoint rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd43OrdinaryAdvance18
