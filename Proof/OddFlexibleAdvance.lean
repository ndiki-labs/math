module
public meta import Lean.PrivateName
import all Odd67CloseDetour
import all OddGeneralLongBudget
import all OddFlexibleShortStandard
import all Erdos556External.OddAdaptivePathAdvance

/-! Adapted for C125/C127 from Odd64Advance (Christian Hissibini), private. With twenty-five retained routes, the
short departures can be closer than the generic sector bound. At the lowest
surplus the shortest odd seed supplies the triangle-free incidence count. -/
namespace Erdos556External.OddFlexibleAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddGeneralLongBudget
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

macro "oddFlexibleShortFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance name.getId))

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lower : 38≤m) (upper : m≤64) (last : p≤2*m-2)
    (stock : m+7≤δ) (density : Fintype.card V+17≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (smallPath : Fintype.card V+21≤4*δ ∨ (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z))
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤12
  · exact (oddFlexibleShortFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
      G minimum (by omega) (by omega) P start
  by_cases long : 17≤p
  swap
  · rcases smallPath with spare | triangleFree
    · exact (oddFlexibleShortFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
        G minimum (by omega) (by omega) P start
    exact OddFlexibleShortStandard.extend G lower (Or.inl rfl) (by omega) density ambient minimum connected
      triangleFree P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-25) := by omega
  rcases Odd67Routes.components_or_route G (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd67CloseDetour.close_detour G minimum density long Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  rcases smallPath with spare | triangleFree
  · obtain ⟨a,alo,ahi,checked⟩ := lift false lower stock last long (by omega) rlo rhi
    unfold margin at checked
    simp only [Bool.false_eq_true,ite_false] at checked
    apply ExactLongDetours.extend G minimum P R disjoint rlo
    refine ⟨a,alo,ahi,by omega,?_⟩
    rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨a,alo,ahi,checked⟩ := lift true lower stock last long (by omega) rlo rhi
  unfold margin at checked
  simp only [ite_true] at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint triangleFree rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#check extend
#print axioms extend
end Erdos556External.OddFlexibleAdvance
