module
public meta import Lean.PrivateName
import all Odd67CloseDetour
import all Odd62ShortStandard
import all Erdos556External.OddAdaptivePathAdvance

/-! Adapted for C125/C127 from Odd64Advance (Christian Hissibini), private. With twenty-five retained routes, the
short departures can be closer than the generic sector bound. At the lowest
surplus the shortest odd seed supplies the triangle-free incidence count. -/
namespace Erdos556External.Odd62Advance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

macro "advanceShortFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance name.getId))

private def margin (free : Bool) (p q a : Nat) : Prop :=
  3*(a-1)+(if free then q+2 else 3*q)+(p+q+1)/((q+1)/4)<
    (if free then 17 else 21)+p+2 ∧
  a*((p+5)/2)/2+a*((q+2)/2)<(if free then 17 else 21)+(a-4)*66+p+q+2

private instance (free : Bool) (p q a : Nat) : Decidable (margin free p q a) := by
  unfold margin
  infer_instance

private def enough (free : Bool) (p q : Nat) : Bool :=
  decide (margin free p q 4) || (decide (margin free p q 5) || decide (margin free p q 6))

private def verify (free : Bool) : Bool :=
  (List.range 108).all fun i =>
    let p := 17+i
    (List.range (Odd67Routes.width p-8)).all fun j => enough free p (7+j)

private theorem ordinary : verify false=true := by decide +kernel
private theorem triangles_absent : verify true=true := by decide +kernel

private theorem lift_budget (free : Bool) {p q : Nat} (floor : 17≤p) (cap : p≤124)
    (lo : 7≤q) (hi : q+2≤Odd67Routes.width p) :
    ∃ a,4≤a ∧ a≤6 ∧ margin free p q a := by
  have checked : verify free=true := by
    cases free
    · exact ordinary
    exact triangles_absent
  have row := List.all_eq_true.mp checked (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  rcases Bool.or_eq_true_iff.mp column with a | other
  · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
  rcases Bool.or_eq_true_iff.mp other with a | a
  · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true a⟩

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lower : 62≤m) (upper : m≤63) (last : p≤2*m-2)
    (stock : m+5≤δ) (density : Fintype.card V+17≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (smallPath : Fintype.card V+21≤4*δ ∨ (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z))
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤12
  · exact (advanceShortFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
      G minimum (by omega) (by omega) P start
  by_cases long : 17≤p
  swap
  · rcases smallPath with spare | triangleFree
    · exact (advanceShortFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
        G minimum (by omega) (by omega) P start
    exact Odd62ShortStandard.extend G lower (Or.inl rfl) (by omega) density ambient minimum connected
      triangleFree P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-25) := by omega
  rcases Odd67Routes.components_or_route G (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd67CloseDetour.close_detour G minimum density long Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  have degreeFloor : 66≤δ := by omega
  rcases smallPath with spare | triangleFree
  · obtain ⟨a,alo,ahi,checked⟩ := lift_budget false long (by omega) rlo rhi
    unfold margin at checked
    simp only [Bool.false_eq_true,ite_false] at checked
    apply ExactLongDetours.extend G minimum P R disjoint rlo
    refine ⟨a,alo,ahi,by omega,?_⟩
    rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨a,alo,ahi,checked⟩ := lift_budget true long (by omega) rlo rhi
  unfold margin at checked
  simp only [ite_true] at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint triangleFree rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd62Advance
