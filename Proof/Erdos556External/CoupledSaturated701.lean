module
import all Erdos556External.DominantBudgetRecruitment
import all Erdos556External.BalancedCutProduct
import all Erdos556External.LowerUniformProfiles701

/-! R66 PRESELECTED CANDIDATE, not kernel-admitted. Christian Hissibini.
The lower701 domain must be proved by the actual terms below; this file
changes no original798 source or historical receipt. Structural helpers
are not progress units. Selected consumer: ActualJFrame701.recruit. -/

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-COUPLAGE-GENERAL and IMPAIRS-COEUR-ET-COTES-COURTS.
Tail analogue of the existing finite-band consumer, with an arbitrary-m
proved budget. Recruit the actual J and the unique-anchor cleaning from
the GLOBAL colour count. No J, local surplus or palettes are premises.
The saturated cut, its paths and its source small-side profile are explicit.
-/
namespace Erdos556External.CoupledSaturated701
open Erdos556 BipartiteLayerTransport SaturatedExterior ExteriorPartitionBudget
open DominantBudgetRecruitment
set_option autoImplicit false

theorem recruit_from_saturated_cut {m lower upper : Nat} (tail : 701 ≤ m)
    (sides : Bool → List (Fin (8*m+1))) (exterior : List (Fin (8*m+1)))
    (partition : (pool sides++exterior).Perm (List.finRange (8*m+1)))
    (cutDistinct : (pool sides).Nodup) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red ≠ green) (rb : red ≠ blue) (gb : green ≠ blue)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-4) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (sideSizes : ∀ i,(sides i).length ≤ 3*m+1)
    (few : (multipleDomain sides exterior colour blue).length ≤ 1)
    (outsideLow : 2*m ≤ exterior.length) (outsideHigh : 25*exterior.length < 53*m+25)
    (dominant : CoreBudgetTail.dominantFloor m ≤ (RamseyC9.colourGraph colour symmetric blue).edgeCount) :
    Nonempty (CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)) := by
  obtain ⟨positive,cutoffSize,dense,slack,strict⟩ := LowerUniformProfiles701.valid_budget_profile m exterior.length
    tail outsideLow outsideHigh
  have size := partition.length_eq
  simp only [List.length_append,List.length_finRange,pool] at size
  have cutSize : (sides false).length+(sides true).length=8*m+1-exterior.length := by omega
  have product := BalancedCutProduct.product_cap (sides false).length (sides true).length
  rw [cutSize] at product
  have global : (sides false).length*(sides true).length+2*exterior.length+(3*m+1)-2+
      RamseyC9.deletionBudget (CoreBudgetTail.cutoff m) (exterior.length-1) <
      (RamseyC9.colourGraph colour symmetric blue).edgeCount := by omega
  exact recruit_from_global_budget (by omega) sides exterior partition cutDistinct extDistinct apart outside
    colour symmetric red green blue rg rb gb independent paths low high cycleFree (3*m+1)
    (CoreBudgetTail.cutoff m) sideSizes few positive slack global dense


#check recruit_from_saturated_cut
#print axioms recruit_from_saturated_cut
end Erdos556External.CoupledSaturated701
