module
public meta import Lean.PrivateName
import all Odd34NarrowLongNumbers
import all Odd35OrdinaryRoutes23
import all Odd37CloseDetour15
import all Odd37FiveDetour
import all Odd37SixDetour
import all Odd34NarrowShortOrdinary
import all OddPathEleven15

namespace Erdos556External.Odd34NarrowOrdinaryAdvance34
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddLongDetoursCharged
open Odd34NarrowLongNumbers
set_option autoImplicit false

macro "odd35NarrowSmall%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

private theorem short : Odd37CloseDetour15.ShortDetours := by
  intro V _ δ p q G minimum density stock long cases P Q apart
  rcases cases with rfl|rfl
  · exact Odd37FiveDetour.extend G minimum density long P Q apart
  exact Odd37SixDetour.extend G minimum density stock long P Q apart

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (lower : 35≤m) (upper : m≤35) (last : p≤66)
    (stock : 53≤δ) (density : Fintype.card V+34≤4*δ) (ambient : 132≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<23 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases early : p≤10
  · exact odd35NarrowSmall% G minimum (by omega) (by omega) P start
  by_cases eleven : p=11
  · subst p
    exact OddPathEleven15.extend G minimum (by omega) (by omega) P
  by_cases long : 17≤p
  swap
  · exact Odd34NarrowShortOrdinary.extend (m:=34) G short (by decide) (Or.inl rfl) (by omega)
      (by omega) ambient minimum connected P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-23) := by omega
  rcases Odd35OrdinaryRoutes23.components_or_route (m:=35) G (by decide) (by decide) long (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd37CloseDetour15.close_detour G short minimum (by omega) (by omega) (by omega) Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := sectors (δ:=δ) long (by omega) rlo rhi (by omega)
  unfold Budget at checked
  apply OddLongDetoursCharged.extend G minimum P R disjoint rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd34NarrowOrdinaryAdvance34
