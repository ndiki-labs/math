module
import all Erdos556External.ExteriorPartitionBudget
import all Erdos556External.ActualBipartiteLayers

/-! Private #556, Christian Hissibini.
r85 equation(4) and IMPAIRS-REDUCTION-COUCHES.md. The number q in the
edge budget is the actual number of vertices added next, since the two
multiple-attachment lists are disjoint. Normalize the global count as
ab+z+(sideCap-1)q+e(exterior). No exterior extremal estimate is assumed
proved by this normalization.
-/
namespace Erdos556External.MultipleLayerBudget

open Erdos556 BipartiteLayerTransport BipartiteLayerCleaning SaturatedExterior ExteriorPartitionBudget

theorem multiple_union_distinct {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N)) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    (multiple sides exterior colour blue false++multiple sides exterior colour blue true).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨extDistinct.filter _,extDistinct.filter _,?_⟩
  intro x hx y hy same
  subst y
  obtain ⟨inExterior,a,ha,_,_,_,xa,_⟩ := (mem_multiple sides exterior colour blue false x).mp hx
  obtain ⟨_,b,hb,_,_,_,xb,_⟩ := (mem_multiple sides exterior colour blue true x).mp hy
  exact no_opposite_touches two sides apart colour symmetric blue paths low high cycleFree
    x (outside x inExterior) false a ha b hb xa xb

theorem union_perm_domain {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (extDistinct : exterior.Nodup)
    (distinct : (multiple sides exterior colour blue false++multiple sides exterior colour blue true).Nodup) :
    (multiple sides exterior colour blue false++multiple sides exterior colour blue true).Perm
      (multipleDomain sides exterior colour blue) := by
  classical
  apply (List.perm_ext_iff_of_nodup distinct (extDistinct.filter _)).mpr
  intro x
  constructor
  · intro hx
    have inExterior : x ∈ exterior := by
      rcases List.mem_append.mp hx with first | second
      · exact ((mem_multiple sides exterior colour blue false x).mp first).1
      · exact ((mem_multiple sides exterior colour blue true x).mp second).1
    exact List.mem_filter.mpr ⟨inExterior,decide_eq_true hx⟩
  · intro hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem global_layer_budget {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (partition : (pool sides++exterior).Perm (List.finRange N))
    (cutDistinct : (pool sides).Nodup) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (sideCap : Nat) (capPositive : 1 ≤ sideCap) (sideSizes : ∀ i,(sides i).length ≤ sideCap) :
    (RamseyC9.colourGraph colour symmetric blue).edgeCount ≤
      (sides false).length*(sides true).length+exterior.length+
      (sideCap-1)*(multiple sides exterior colour blue false++multiple sides exterior colour blue true).length+
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn exterior := by
  let G := RamseyC9.colourGraph colour symmetric blue
  have count := budget_from_actual_partition two sides exterior partition cutDistinct extDistinct apart outside
    colour symmetric blue independent paths low high cycleFree sideCap sideSizes
  have part := actual_partition sides exterior colour blue
  have extCount := G.edgeCountIn_perm part
  rw [extCount] at count
  have sizes := part.length_eq
  simp only [List.length_append] at sizes
  have noDuplicates := multiple_union_distinct two sides exterior extDistinct apart outside colour symmetric blue
    paths low high cycleFree
  have qEqual := (union_perm_domain sides exterior colour blue extDistinct noDuplicates).length_eq
  let q := (multipleDomain sides exterior colour blue).length
  have capSplit : sideCap*q=q+(sideCap-1)*q := by
    have cap : sideCap=1+(sideCap-1) := by omega
    calc
      sideCap*q=(1+(sideCap-1))*q := congrArg (fun c => c*q) cap
      _=q+(sideCap-1)*q := by rw [Nat.add_mul,Nat.one_mul]
  change G.edgeCount ≤ (sides false).length*(sides true).length+
    (simpleDomain sides exterior colour blue).length+sideCap*q+G.edgeCountIn exterior at count
  rw [capSplit] at count
  dsimp [q] at count
  change G.edgeCount ≤ (sides false).length*(sides true).length+exterior.length+
    (sideCap-1)*(multiple sides exterior colour blue false++multiple sides exterior colour blue true).length+
    G.edgeCountIn exterior
  rw [qEqual]
  omega

#check multiple_union_distinct
#print axioms multiple_union_distinct
#check union_perm_domain
#print axioms union_perm_domain
#check global_layer_budget
#print axioms global_layer_budget

end Erdos556External.MultipleLayerBudget
