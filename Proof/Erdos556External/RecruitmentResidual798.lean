module
import all Erdos556External.SeparatedConcentration798

/-! Private #556, Christian Hissibini.
Connect the actual r18 recruitment dichotomy to the verified parity,
three-connected and same-partition concentration consumers. Under the
explicit cleaned-side and clique hypotheses, a cycle-free m+5 family
must leave a small initial block, or a real singleton after concentration.
Neither remaining case is assumed closed.
-/
namespace Erdos556External.RecruitmentResidual798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 Erdos556External.BridgeOrders
open SourceParityAttachments798 SeparatedConcentration798

theorem recruitment_reduction {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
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
      (A.length ≤ 6 ∨ B.length ≤ 6 ∨
        ∃ P Q,Retained m (sides 0++sides 1) A B colour red green P Q ∧
          (P.length=1 ∨ Q.length=1) ∧ (m-7 ≤ P.length ∨ m-7 ≤ Q.length)) := by
  have actualCut : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with s | t
    · exact cutPalette 0 x s w hw
    · exact cutPalette 1 x t w hw
  have cutOrder : 2*(minimumOrder m+134) ≤ (sides 0++sides 1).length := by
    have s := sideSizes 0
    have t := sideSizes 1
    rw [List.length_append]
    omega
  rcases LowBandDichotomy798.recruitment_split m lower upper (sides 0++sides 1) family
    colour red green familyDistinct familySize band actualCut cutOrder with connected | separated
  · exact False.elim (cycleFree (cycle_from_cleaned_sides m lower upper sides family sidesDistinct
      familyDistinct disjointSides outside (by omega) sideSizes colour symmetric red green
      palette cutPalette cliqueBound band connected))
  · obtain ⟨removed,A,B,sep,many,internalA,internalB⟩ := separated
    have allDistinct := sep.2.1.symm.nodup familyDistinct
    have tailDistinct : (A++B).Nodup :=
      (List.nodup_append.mp (by simpa only [List.append_assoc] using allDistinct)).2.1
    have info := List.nodup_append.mp tailDistinct
    have subset : A++B ⊆ family := by
      intro w hw
      apply sep.2.1.mem_iff.mp
      simpa only [List.append_assoc] using List.mem_append_right removed hw
    have internal : ∀ w z,Internal A B w z →
        m+8 ≤ (common (sides 0++sides 1) colour red w z).length ∧
          m+8 ≤ (common (sides 0++sides 1) colour green w z).length := by
      intro w z h
      rcases h.2 with a | b
      · exact (internalA w a.1 z a.2).symm
      · exact (internalB w b.1 z b.2).symm
    refine ⟨removed,A,B,sep,info.1,info.2.1,info.2.2,subset,many,internal,?_⟩
    by_cases smallA : A.length ≤ 6
    · exact Or.inl smallA
    by_cases smallB : B.length ≤ 6
    · exact Or.inr (Or.inl smallB)
    apply Or.inr ∘ Or.inr
    exact source_split_to_singleton lower upper sides A B sidesDistinct info.1 info.2.1
      disjointSides info.2.2 (by omega) (by omega)
      (fun i w hw a ha => outside i w (subset hw) a ha) many sideSizes colour symmetric red green
      palette (fun i a ha w hw => cutPalette i a ha w (subset hw)) cliqueBound
      (by intro w z h; have both := internal w z h; constructor <;> omega)
      (fun w hw => band w (subset hw)) cycleFree

#check recruitment_reduction
#print axioms recruitment_reduction

end Erdos556External.RecruitmentResidual798
