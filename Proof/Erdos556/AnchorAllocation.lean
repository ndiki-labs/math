module
import all Erdos556.DistinctRepresentatives
import all Erdos556.OddReturn

/-! Christian Hissibini, private #556 proof work.
Source r85: uniform J-return, strong transitions have at least 2m-g+1
common anchors; at most D+1 internal-path vertices are unavailable.
This file REALISES the simultaneous allocation and ReturnFor from actual
lists of vertices. Recruitment, the witness order and the lists' lower
bounds are still mathematical hypotheses, explicitly exposed below.
-/
namespace Erdos556.AnchorAllocation

open OddWindows (Path)
open OddReturn (ReturnFor ReservedChain)

/-- Allocate all g-1 internal transitions simultaneously outside a supplied
simple path, then provide the actual return data consumed by closeOdd.
This is the all-strong case; short preallocated pivot lists are separate.
-/
theorem realizeReturnFromCodegrees {N q g : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (inside : Path (fun u v => colour u v = c) q)
    (W order : Fin g → Fin N) (positiveG : 0 < g) (positiveQ : 0 < q)
    (orderDistinct : Function.Injective order)
    (inFamily : ∀ i, ∃ j, order i = W j)
    (witnessFresh : ∀ i j, inside.vertex i ≠ order j)
    (choices : Fin (g-1) → List (Fin N))
    (choicesDistinct : ∀ i, (choices i).Nodup)
    (enough : ∀ i, q+(g-1) ≤ (choices i).length)
    (common : ∀ i x, x ∈ choices i →
      colour (order ⟨i.val, by omega⟩) x = c ∧
      colour x (order ⟨i.val+1, by omega⟩) = c)
    (outsideWitnesses : ∀ i x, x ∈ choices i → ∀ j, order j ≠ x)
    (exit : colour (inside.vertex ⟨q-1, by omega⟩) (order ⟨0, positiveG⟩) = c)
    (enter : colour (order ⟨g-1, by omega⟩) (inside.vertex ⟨0, positiveQ⟩) = c) :
    Nonempty (ReturnFor colour c inside W) := by
  let banned := List.ofFn inside.vertex
  have size : banned.length = q := List.length_ofFn
  obtain ⟨anchors, anchorsDistinct, selected⟩ :=
    DistinctRepresentatives.selectAvoiding (g-1) choices banned choicesDistinct
      (fun i => by rw [size]; have h := enough i; omega)
  let chain : ReservedChain (fun u v => colour u v = c) g := {
    witness := order
    anchor := anchors
    witnessesDistinct := orderDistinct
    anchorsDistinct := anchorsDistinct
    disjoint := fun i j => outsideWitnesses j (anchors j) (selected j).1 i
    enter := fun i => (common i (anchors i) (selected i).1).1
    leave := fun i => (common i (anchors i) (selected i).1).2 }
  have anchorFresh : ∀ i j, inside.vertex i ≠ anchors j := by
    intro i j equal
    apply (selected j).2
    apply List.mem_ofFn.mpr
    exact ⟨i, equal⟩
  exact ⟨{
    chain := chain
    witnessesInFamily := inFamily
    positiveWitnesses := positiveG
    positivePath := positiveQ
    witnessFresh := witnessFresh
    anchorFresh := anchorFresh
    exit := exit
    enter := enter }⟩

/-- The graph-level strong-return lemma with the source's exact threshold.
It constructs the anchors and the closed monochromatic cycle, rather than
assuming an injective anchor assignment or an already realised ReturnFor.
-/
theorem closeOddFromStrongLists {N D g m : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (inside : Path (fun u v => colour u v = c) (D+1))
    (W order : Fin g → Fin N) (positiveG : 0 < g)
    (orderDistinct : Function.Injective order)
    (inFamily : ∀ i, ∃ j, order i = W j)
    (witnessFresh : ∀ i j, inside.vertex i ≠ order j)
    (choices : Fin (g-1) → List (Fin N))
    (choicesDistinct : ∀ i, (choices i).Nodup)
    (enough : ∀ i, 2*m-g+1 ≤ (choices i).length)
    (common : ∀ i x, x ∈ choices i →
      colour (order ⟨i.val, by omega⟩) x = c ∧
      colour x (order ⟨i.val+1, by omega⟩) = c)
    (outsideWitnesses : ∀ i x, x ∈ choices i → ∀ j, order j ≠ x)
    (exit : colour (inside.vertex ⟨D, by omega⟩) (order ⟨0, positiveG⟩) = c)
    (enter : colour (order ⟨g-1, by omega⟩) (inside.vertex ⟨0, by omega⟩) = c)
    (exactLength : D+2*g = 2*m+1) :
    MonochromaticCycle (2*m+1) colour := by
  obtain ⟨back⟩ := realizeReturnFromCodegrees colour c inside W order positiveG
    (by omega) orderDistinct inFamily witnessFresh choices choicesDistinct
    (fun i => by have h := enough i; omega) common outsideWitnesses
    (by simpa using exit) (by simpa using enter)
  exact back.closeOdd exactLength

/-- Complete a realised pivot reserve by allocating the remaining strong
transitions. Weak transitions need no artificial strong-degree bound: their
chosen anchors are fixed, injective and outside the actual internal path.
The resulting ReturnFor preserves every one of those prior choices.
-/
theorem realizeReturnWithFixed {N q g : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (inside : Path (fun u v => colour u v = c) q)
    (W order : Fin g → Fin N) (positiveG : 0 < g) (positiveQ : 0 < q)
    (orderDistinct : Function.Injective order)
    (inFamily : ∀ i, ∃ j, order i = W j)
    (witnessFresh : ∀ i j, inside.vertex i ≠ order j)
    (choices : Fin (g-1) → List (Fin N))
    (fixed : Fin (g-1) → Option (Fin N))
    (choicesDistinct : ∀ i, (choices i).Nodup)
    (fixedDistinct : ∀ i j a, fixed i = some a → fixed j = some a → i = j)
    (fixedMember : ∀ i a, fixed i = some a → a ∈ choices i)
    (fixedFresh : ∀ i a, fixed i = some a → ∀ j, inside.vertex j ≠ a)
    (enough : ∀ i, fixed i = none → q+(g-1) ≤ (choices i).length)
    (common : ∀ i x, x ∈ choices i →
      colour (order ⟨i.val, by omega⟩) x = c ∧
      colour x (order ⟨i.val+1, by omega⟩) = c)
    (outsideWitnesses : ∀ i x, x ∈ choices i → ∀ j, order j ≠ x)
    (exit : colour (inside.vertex ⟨q-1, by omega⟩) (order ⟨0, positiveG⟩) = c)
    (enter : colour (order ⟨g-1, by omega⟩) (inside.vertex ⟨0, positiveQ⟩) = c) :
    ∃ back : ReturnFor colour c inside W,
      ∀ i a, fixed i = some a → back.chain.anchor i = a := by
  let banned := List.ofFn inside.vertex
  have size : banned.length = q := List.length_ofFn
  have fresh : ∀ i a, fixed i = some a → a ∉ banned := by
    intro i a hi member
    obtain ⟨j, equal⟩ := List.mem_ofFn.mp member
    exact fixedFresh i a hi j equal
  obtain ⟨anchors, anchorsDistinct, selected, respects⟩ :=
    DistinctRepresentatives.selectWithFixedAvoiding (g-1) choices fixed banned
      choicesDistinct fixedDistinct fixedMember fresh
      (fun i hi => by rw [size]; have h := enough i hi; omega)
  let chain : ReservedChain (fun u v => colour u v = c) g := {
    witness := order
    anchor := anchors
    witnessesDistinct := orderDistinct
    anchorsDistinct := anchorsDistinct
    disjoint := fun i j => outsideWitnesses j (anchors j) (selected j).1 i
    enter := fun i => (common i (anchors i) (selected i).1).1
    leave := fun i => (common i (anchors i) (selected i).1).2 }
  have anchorFresh : ∀ i j, inside.vertex i ≠ anchors j := by
    intro i j equal
    apply (selected j).2
    exact List.mem_ofFn.mpr ⟨i, equal⟩
  let back : ReturnFor colour c inside W := {
    chain := chain
    witnessesInFamily := inFamily
    positiveWitnesses := positiveG
    positivePath := positiveQ
    witnessFresh := witnessFresh
    anchorFresh := anchorFresh
    exit := exit
    enter := enter }
  exact ⟨back, respects⟩

end Erdos556.AnchorAllocation
