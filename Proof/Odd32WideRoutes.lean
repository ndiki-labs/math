module
import all Odd32TriangleEnds
import all Odd33Threshold
import all Odd32WideLongNumbers
import all Odd32Window56
import all Odd32Window57
import all Odd32CyclicExteriorRoutes
import all Odd32CloseDetour11

namespace Erdos556External.Odd32WideRoutes
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase PathExtension TwoPathExtension
open Odd32WideLongNumbers
open scoped Classical
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (T : OddBase G 1) (B : Bicycle T p) (small : Odd32CloseDetour11.ShortDetours)
    (stock : 40≤δ) (density : Fintype.card ↥(T.deletedᶜ)+11≤4*δ)
    (ambient : 128≤Fintype.card ↥(T.deletedᶜ))
    (minimum : ∀ v, δ≤degree (G.induce T.deletedᶜ).Adj v)
    (original : ∀ v,41≤degree G.Adj v)
    (noCycle : ¬(labelled G).HasCycleLength 65) (maximal : Maximal B)
    (connected : ∀ D : Set ↥(T.deletedᶜ),D.ncard<25 → ((G.induce T.deletedᶜ).induce Dᶜ).Connected)
    (long : 17≤p) (roof : p≤62) : Extends B.standardDeleted := by
  let H := G.induce T.deletedᶜ
  let P := B.standardDeleted
  let threshold := min 25 (p+1)
  have thresholdLarge : 7≤threshold := by dsimp [threshold];omega
  have thresholdP : threshold≤p+1 := Nat.min_le_right _ _
  have absent := B.nonextendible maximal
  have recruit : Nonempty (EvenExteriorBlock.Block H P threshold) ∨
      (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph H P).Reachable v w}≤2) := by
    by_cases first : p≤58
    · have estimate : p+6≤4*(δ-(threshold-1)) := by dsimp [threshold];omega
      exact EvenExteriorBlock.recruit (threshold:=threshold) H minimum (by omega) P estimate absent
    have eq : threshold=25 := by dsimp [threshold];omega
    rw [eq]
    exact Odd33Threshold.recruit (threshold:=25) H (by decide) P
      (Odd32TriangleEnds.unique_low G T B (by omega) roof original maximal noCycle)
  rcases recruit with ⟨⟨block⟩⟩ | smallComponents
  swap
  · rcases BicycleLengthBound.path_length_cases H minimum P absent smallComponents with all | few
    · change Fintype.card ↥(T.deletedᶜ)≤p+1 at all
      omega
    · omega
  have ready := spacing long roof
  obtain ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩ :=
    Odd32CyclicExteriorRoutes.route_from_block H (fun D few=>connected D (by dsimp [threshold] at few;omega))
      P block thresholdLarge (by omega) thresholdP block.large ready.1 (Or.inr ready.2)
  apply Odd32CloseDetour11.close_detour H small minimum density stock (by omega) roof Qlong P Q apart
    _ i j far near enter leave
  intro r rlo rhi R disjoint
  by_cases rTen : r=10
  · subst r
    by_cases p56 : p=56
    · subst p
      exact Odd32Window56.extend H minimum stock density P R disjoint
    by_cases p57 : p=57
    · subst p
      exact Odd32Window57.extend H minimum stock density P R disjoint
    obtain ⟨a,alo,ahi,first,second⟩ := sectors long roof rlo rhi stock (Or.inl ⟨p56,p57⟩)
    apply OddLongDetoursCharged.extend H minimum P R disjoint rlo
    refine ⟨a,alo,ahi,by omega,?_⟩
    rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨a,alo,ahi,first,second⟩ := sectors long roof rlo rhi stock (Or.inr rTen)
  apply OddLongDetoursCharged.extend H minimum P R disjoint rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd32WideRoutes
