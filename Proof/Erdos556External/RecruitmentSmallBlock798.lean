module
import all Erdos556External.RetainedCycle798
import all Erdos556External.RecruitmentResidual798

/-! Private #556, Christian Hissibini.
All retained nonempty blocks now close, including singletons. Therefore
the actual m+5 recruitment dichotomy leaves only an initial block of
at most six witnesses, under the cleaned-side/clique hypotheses. The
absorption of that initial small block remains OPEN.
-/
namespace Erdos556External.RecruitmentSmallBlock798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 BridgeOrders SourceParityAttachments798

theorem only_initial_small_block {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (outside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (familySize : family.length=m+5)
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+740*m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ removed A B,
      Separation (Strong (sides 0++sides 1) colour green 306) family removed A B ∧
      A.Nodup ∧ B.Nodup ∧ Disjoint A B ∧ A++B ⊆ family ∧ m+3 ≤ A.length+B.length ∧
      (∀ w z,Internal A B w z →
        m+8 ≤ (common (sides 0++sides 1) colour red w z).length ∧
          m+8 ≤ (common (sides 0++sides 1) colour green w z).length) ∧
      (A.length ≤ 6 ∨ B.length ≤ 6) := by
  obtain ⟨removed,A,B,sep,ad,bd,apart,subset,many,internal,residual⟩ :=
    RecruitmentResidual798.recruitment_reduction lower upper sides family sidesDistinct familyDistinct
      disjointSides outside familySize sideSizes colour symmetric red green palette cutPalette cliqueBound band cycleFree
  refine ⟨removed,A,B,sep,ad,bd,apart,subset,many,internal,?_⟩
  rcases residual with smallA | smallB | rest
  · exact Or.inl smallA
  · exact Or.inr smallB
  · obtain ⟨P,Q,retained,_,_⟩ := rest
    exact False.elim (cycleFree (RetainedCycle798.cycle_from_retained lower upper sides A B P Q
      sidesDistinct disjointSides sideSizes colour symmetric red green palette cliqueBound
      (fun i x hx w hw => cutPalette i x hx w (subset hw))
      (fun i w hw x hx => outside i w (subset hw) x hx)
      (fun w hw => band w (subset hw)) retained))

#check only_initial_small_block
#print axioms only_initial_small_block

end Erdos556External.RecruitmentSmallBlock798
