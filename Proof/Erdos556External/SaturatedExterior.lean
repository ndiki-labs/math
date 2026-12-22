module
import all Erdos556External.LayerBlueAnchor

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-REDUCTION-COUCHES.md and manuscript "Growing a bipartite subgraph".
Classify the ACTUAL exterior vertices by two blue attachments to either
side. Outside those actual multiple-attachment lists, each vertex has at
most one blue attachment to the entire cut. This recruits the simple-
attachment premise; proving that the multiple lists are small still needs
the source density/growth argument and is not assumed discharged here.
-/
namespace Erdos556External.SaturatedExterior

open Erdos556 Erdos556External.BipartiteLayerTransport
open Erdos556External.BipartiteLayerCleaning

noncomputable def multiple {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (i : Bool) : List (Fin N) := by
  classical
  exact exterior.filter (fun x => decide (TwoAttachments (fun x y => colour x y=blue) (sides i) x))

noncomputable def simpleDomain {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) : List (Fin N) :=
  DistinctRepresentatives.available exterior
    (multiple sides exterior colour blue false++multiple sides exterior colour blue true)

theorem mem_multiple {N : Nat} (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (i : Bool) (x : Fin N) :
    x ∈ multiple sides exterior colour blue i ↔
      x ∈ exterior ∧ TwoAttachments (fun x y => colour x y=blue) (sides i) x := by
  classical
  simp [multiple]

theorem outside_multiples_simple {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (x : Fin N) (hx : x ∈ exterior)
    (notMultiple : ∀ i,x ∉ multiple sides exterior colour blue i) :
    ∀ a ∈ pool sides,∀ b ∈ pool sides,colour x a=blue → colour x b=blue → a=b := by
  have sameSide : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,
      colour x a=blue → colour x b=blue → a=b := by
    intro i a ha b hb xa xb
    apply Classical.byContradiction
    intro different
    exact notMultiple i ((mem_multiple sides exterior colour blue i x).mpr
      ⟨hx,a,ha,b,hb,different,xa,xb⟩)
  intro a ha b hb xa xb
  rcases List.mem_append.mp ha with aLeft | aRight <;>
    rcases List.mem_append.mp hb with bLeft | bRight
  · exact sameSide false a aLeft b bLeft xa xb
  · exact False.elim (no_opposite_touches two sides apart colour symmetric blue paths low high
      cycleFree x (outside x hx) false a aLeft b bRight xa xb)
  · exact False.elim (no_opposite_touches two sides apart colour symmetric blue paths low high
      cycleFree x (outside x hx) true a aRight b bLeft xa xb)
  · exact sameSide true a aRight b bRight xa xb

theorem recruit_simple_exterior {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ simples : List (Fin N),simples.Nodup ∧ simples ⊆ exterior ∧
      exterior.length ≤ simples.length+
        (multiple sides exterior colour blue false++multiple sides exterior colour blue true).length ∧
      (∀ x ∈ simples,x ∉ pool sides) ∧
      ∀ x ∈ simples,∀ a ∈ pool sides,∀ b ∈ pool sides,
        colour x a=blue → colour x b=blue → a=b := by
  let removed := multiple sides exterior colour blue false++multiple sides exterior colour blue true
  let simples := DistinctRepresentatives.available exterior removed
  have info : ∀ x,x ∈ simples ↔ x ∈ exterior ∧ x ∉ removed :=
    fun x => DistinctRepresentatives.mem_available x exterior removed
  refine ⟨simples,distinct.filter _,fun x hx => ((info x).mp hx).1,
    DistinctRepresentatives.available_budget exterior removed distinct,?_,?_⟩
  · intro x hx
    exact outside x ((info x).mp hx).1
  · intro x hx
    have facts := (info x).mp hx
    apply outside_multiples_simple two sides exterior apart outside colour symmetric blue paths low high
      cycleFree x facts.1
    intro i member
    apply facts.2
    cases i
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member

theorem simple_domain_data {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    (simpleDomain sides exterior colour blue).Nodup ∧
      simpleDomain sides exterior colour blue ⊆ exterior ∧
      exterior.length ≤ (simpleDomain sides exterior colour blue).length+
        (multiple sides exterior colour blue false++multiple sides exterior colour blue true).length ∧
      (∀ x ∈ simpleDomain sides exterior colour blue,x ∉ pool sides) ∧
      ∀ x ∈ simpleDomain sides exterior colour blue,∀ a ∈ pool sides,∀ b ∈ pool sides,
        colour x a=blue → colour x b=blue → a=b := by
  let removed := multiple sides exterior colour blue false++multiple sides exterior colour blue true
  have info : ∀ x,x ∈ simpleDomain sides exterior colour blue ↔ x ∈ exterior ∧ x ∉ removed :=
    fun x => DistinctRepresentatives.mem_available x exterior removed
  refine ⟨distinct.filter _,fun x hx => ((info x).mp hx).1,
    DistinctRepresentatives.available_budget exterior removed distinct,?_,?_⟩
  · intro x hx
    exact outside x ((info x).mp hx).1
  · intro x hx
    have facts := (info x).mp hx
    apply outside_multiples_simple two sides exterior apart outside colour symmetric blue paths low high
      cycleFree x facts.1
    intro i member
    apply facts.2
    cases i
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member

#check mem_multiple
#print axioms mem_multiple
#check outside_multiples_simple
#print axioms outside_multiples_simple
#check recruit_simple_exterior
#print axioms recruit_simple_exterior
#check simple_domain_data
#print axioms simple_domain_data

end Erdos556External.SaturatedExterior
