module
import all Erdos556External.ActualAnchorBudget
import all Erdos556External.ActualBipartiteLayers

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-INDUIT-BIPARTI and IMPAIRS-NOYAUX-7M-4.
Use the SAME actual cut of order at least7m-4, not an arbitrary
restriction of its vertex set. Joint budgets recruit nine simple
witnesses and actual cleaned sides of order at least3m.
The source global stable bound and actual prescribed paths remain inputs.
Five witnesses with an extra unit of margin are the next open consumer.
WIP, not admitted.
-/
namespace Erdos556External.CanonicalWitnessCleaning
open Erdos556 BipartiteLayerTransport SaturatedExterior ActualAnchorBudget DistinctRepresentatives
set_option autoImplicit false

noncomputable def witnesses {N : Nat} (sides : Bool → List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) :=
  simpleDomain sides (ActualBipartiteLayers.exterior sides) colour blue

noncomputable def cleaned {N : Nat} (sides : Bool → List (Fin N))
    (colour : EdgeColouring N) (blue : Fin 3) (side : Bool) :=
  available (sides side) (touchedAnchors sides (witnesses sides colour blue) colour blue side)

theorem nine_simple_witnesses_and_clean_sides {m lower upper : Nat} (six : 6≤m)
    (sides : Bool → List (Fin (8*m+1))) (cutDistinct : (pool sides).Nodup)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower≤2*m-2) (high : 2*m-1≤upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (large : 7*m-4≤(pool sides).length)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4) :
    (witnesses sides colour blue).Nodup ∧ 9≤(witnesses sides colour blue).length ∧
      (∀ w∈witnesses sides colour blue,w∉pool sides) ∧
      (∀ w∈witnesses sides colour blue,∀ a∈pool sides,∀ b∈pool sides,
        colour w a=blue → colour w b=blue → a=b) ∧
      ∀ i,(cleaned sides colour blue i).Nodup ∧ cleaned sides colour blue i⊆sides i ∧
        3*m≤(cleaned sides colour blue i).length ∧
        ∀ w∈witnesses sides colour blue,∀ a∈cleaned sides colour blue i,colour w a≠blue := by
  classical
  have leftDistinct : (sides false).Nodup := (List.nodup_append.mp cutDistinct).1
  have rightDistinct : (sides true).Nodup := (List.nodup_append.mp cutDistinct).2.1
  have distinct : ∀ i,(sides i).Nodup := by
    intro i;cases i
    · exact leftDistinct
    · exact rightDistinct
  have cross := (List.nodup_append.mp cutDistinct).2.2
  have apart : ∀ i,∀ a∈sides i,∀ b∈sides (!i),a≠b := by
    intro i;cases i
    · exact cross
    · intro a aIn b bIn
      exact Ne.symm (cross b bIn a aIn)
  let E := ActualBipartiteLayers.exterior sides
  have extDistinct : E.Nodup := (List.nodup_finRange (8*m+1)).filter _
  have extOutside : ∀ w∈E,w∉pool sides := by
    intro w member
    exact ((mem_available w (List.finRange (8*m+1)) (pool sides)).mp member).2
  have total := (ActualBipartiteLayers.exterior_partition sides cutDistinct).length_eq
  simp only [List.length_append,List.length_finRange] at total
  have budgets := budgets_from_actual_simple_domain (by omega) sides distinct apart E extDistinct extOutside
    colour symmetric blue independent paths low high cycleFree stableCap
  obtain ⟨zDistinct,_,zBudget,zOutside,zSimple⟩ := simple_domain_data (by omega) sides E extDistinct apart
    extOutside colour symmetric blue paths (by omega) high cycleFree
  have firstBudget := budgets false
  have secondBudget := budgets true
  have enough : 9≤(witnesses sides colour blue).length := by
    simp only [List.length_append] at zBudget
    simp only [pool,List.length_append] at total
    change (sides false).length+(sides true).length+E.length=8*m+1 at total
    change (multiple sides E colour blue false).length+
      (touchedAnchors sides (witnesses sides colour blue) colour blue false).length+
      (sides true).length≤4*m-4 at firstBudget
    change (multiple sides E colour blue true).length+
      (touchedAnchors sides (witnesses sides colour blue) colour blue true).length+
      (sides false).length≤4*m-4 at secondBudget
    change E.length≤(witnesses sides colour blue).length+
      ((multiple sides E colour blue false).length+(multiple sides E colour blue true).length) at zBudget
    omega
  refine ⟨zDistinct,enough,zOutside,zSimple,?_⟩
  intro i
  have reservation := available_budget (sides i)
    (touchedAnchors sides (witnesses sides colour blue) colour blue i) (distinct i)
  have budget := budgets i
  have sameSize : (sides i).length+(sides (!i)).length=(pool sides).length := by
    cases i <;> simp [pool,Nat.add_comm]
  refine ⟨(distinct i).filter _,?_,?_,?_⟩
  · intro a member
    exact ((mem_available a _ _).mp member).1
  · change (sides i).length≤(cleaned sides colour blue i).length+
      (touchedAnchors sides (witnesses sides colour blue) colour blue i).length at reservation
    change (multiple sides E colour blue i).length+
      (touchedAnchors sides (witnesses sides colour blue) colour blue i).length+
      (sides (!i)).length≤4*m-4 at budget
    omega
  · intro w wIn a aIn edge
    have cleanInfo := (mem_available a (sides i)
      (touchedAnchors sides (witnesses sides colour blue) colour blue i)).mp aIn
    apply cleanInfo.2
    simp only [touchedAnchors,List.mem_filter,decide_eq_true_eq]
    exact ⟨cleanInfo.1,w,wIn,edge⟩

#check nine_simple_witnesses_and_clean_sides
#print axioms nine_simple_witnesses_and_clean_sides
end Erdos556External.CanonicalWitnessCleaning
