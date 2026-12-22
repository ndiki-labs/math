module
import all Erdos556External.AnchorRepresentativeIndependence
import all Erdos556External.SaturatedExterior

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-INDUIT-BIPARTI: recruit representatives from the canonical
actual simple exterior domain and prove the two joint multiple/anchor
budgets. No representative, anchor count bound or stable set is supplied.
The actual cut, paths and GLOBAL blue stability bound remain explicit.
WIP, not admitted.
-/
namespace Erdos556External.ActualAnchorBudget
open Erdos556 BipartiteLayerTransport SaturatedExterior
set_option autoImplicit false

noncomputable def touchedAnchors {N : Nat} (sides : Bool → List (Fin N))
    (simples : List (Fin N)) (colour : EdgeColouring N) (blue : Fin 3) (side : Bool) : List (Fin N) := by
  classical
  exact (sides side).filter (fun a => decide (∃ w∈simples,colour w a=blue))

theorem budgets_from_actual_simple_domain {N m lower upper cap : Nat} (two : 2≤m)
    (sides : Bool → List (Fin N)) (distinct : ∀ i,(sides i).Nodup)
    (apart : ∀ i,∀ a∈sides i,∀ b∈sides (!i),a≠b)
    (exterior : List (Fin N)) (extDistinct : exterior.Nodup)
    (extOutside : ∀ x∈exterior,x∉pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower≤2*m-2) (high : 2*m-1≤upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (stableCap : ∀ xs : List (Fin N),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤cap) :
    ∀ side,
      (multiple sides exterior colour blue side).length+
      (touchedAnchors sides (simpleDomain sides exterior colour blue) colour blue side).length+
      (sides (!side)).length≤cap := by
  classical
  let Z := simpleDomain sides exterior colour blue
  obtain ⟨_,_,_,zOutside,zSimple⟩ := simple_domain_data two sides exterior extDistinct apart
    extOutside colour symmetric blue paths (by omega) high cycleFree
  intro side
  let L := touchedAnchors sides Z colour blue side
  have lDistinct : L.Nodup := (distinct side).filter _
  let labels := fun i : Fin L.length => L[i.val]'i.isLt
  have labelDistinct : Function.Injective labels := by
    intro i j equal
    exact Fin.ext (lDistinct.eq_of_getElem_eq _ _ equal)
  have labelInfo (i : Fin L.length) :
      labels i∈sides side ∧ ∃ w∈Z,colour w (labels i)=blue := by
    have member : labels i∈L := List.getElem_mem i.isLt
    simpa only [L,touchedAnchors,List.mem_filter,decide_eq_true_eq] using member
  let representatives := fun i : Fin L.length => Classical.choose (labelInfo i).2
  have chosen (i : Fin L.length) :
      representatives i∈Z ∧ colour (representatives i) (labels i)=blue :=
    Classical.choose_spec (labelInfo i).2
  have mDistinct : (multiple sides exterior colour blue side).Nodup := extDistinct.filter _
  have mOutside : ∀ x∈multiple sides exterior colour blue side,x∉pool sides := by
    intro x member
    exact extOutside x ((mem_multiple sides exterior colour blue side x).mp member).1
  have mAttachments : ∀ x∈multiple sides exterior colour blue side,
      TwoAttachments (fun x y => colour x y=blue) (sides side) x := by
    intro x member
    exact ((mem_multiple sides exterior colour blue side x).mp member).2
  exact AnchorRepresentativeIndependence.anchor_budget_with_multiple_vertices two sides distinct apart
    colour symmetric blue independent paths low high cycleFree stableCap side
    (multiple sides exterior colour blue side) mDistinct mOutside mAttachments
    labels representatives labelDistinct (fun i => (labelInfo i).1)
    (fun i => zOutside _ (chosen i).1) (fun i => (chosen i).2)
    (fun i => zSimple _ (chosen i).1)

#check budgets_from_actual_simple_domain
#print axioms budgets_from_actual_simple_domain
end Erdos556External.ActualAnchorBudget
