module
import all C5ContactPatternBound
import all C5DegreeSevenFourZeros
import all C5IndependentNearMatching

namespace Erdos556External.C5DegreeSixThreeZerosSixIsolates

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodReserve C5NeighbourhoodBudget
open C5ContactPatternGraph C5IndependentPositiveAccounting
open scoped BigOperators
set_option autoImplicit false

private theorem layout (G : Graph 17) (v : Fin 17) (size : (zeroRows G v).card = 3)
    (noTriple : ∀ U ⊆ zeroRows G v, U.card = 3 → ¬ UniqueNeighbour (relation G) U) :
    Nonempty (Layout G v) := by
  classical
  let H := relation G
  let S := zeroRows G v
  obtain ⟨a,b,c,ab,ac,bc,named⟩ := Finset.card_eq_three.mp (show S.card = 3 from size)
  have az : a ∈ S := by simp [named]
  have bz : b ∈ S := by simp [named]
  have cz : c ∈ S := by simp [named]
  have force (x y z : Fin 17) (xz : x ∈ S) (yz : y ∈ S) (zz : z ∈ S)
      (xy : x ≠ y) (different : x ≠ z) (distinct : y ≠ z) (absent : ¬ H.Adj x y) :
      H.Adj x z := by
    by_contra! missing
    have cover : ({x,y,z} : Finset (Fin 17)) ⊆ S := by simp [Finset.insert_subset_iff, xz,yz,zz]
    have count : ({x,y,z} : Finset (Fin 17)).card = 3 := by simp [xy,different,distinct]
    exact noTriple _ cover count (C5DegreeSevenFourZeros.triple_matching H x y z absent missing)
  by_cases eab : H.Adj a b
  · by_cases ebc : H.Adj b c
    · exact ⟨⟨a,b,c,ab,ac,bc,named,eab,ebc⟩⟩
    · have rotated : S = {b,a,c} := by
        rw [named]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      exact ⟨⟨b,a,c,ab.symm,bc,ac,rotated,H.symmetric eab,
        H.symmetric (force c b a cz bz az bc.symm ac.symm ab.symm (fun e => ebc (H.symmetric e)))⟩⟩
  · have rotated : S = {a,c,b} := by
      rw [named]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨⟨a,c,b,ac,ab,bc.symm,rotated,force a b c az bz cz ab ac bc eab,
      H.symmetric (force b a c bz az cz ab.symm bc ac (fun e => eab (H.symmetric e)))⟩⟩

theorem excluded (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5) (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x ≤ 6) (degree : G.degree v = 6)
    (three : (zeroRows G v).card = 3) (isolated : (isolates G v).card = 6) : False := by
  have noTriple := C5IndependentNearMatching.allZeroTriples G v noMatching degree isolated
  have enough (x : Fin 17) (hx : x ∈ singleRows G v) : 2 ≤ G.degreeIn (zeroRows G v).toList x := by
    have multiple := C5IndependentNearMatching.single G v noMatching degree isolated x hx
    omega
  have independent := C5PositiveShoreIndependence.positive_independent G v avoid three.ge noTriple enough
  have pSize := positive_card G v degree three
  have twice (z : Fin 17) (hz : z ∈ zeroRows G v) :
      2 ≤ G.degreeIn (exterior G v \ zeroRows G v).toList z :=
    C5PositiveShoreIndependence.zero_two G v pSize noMatching independent hz
  obtain ⟨Z⟩ := layout G v three noTriple
  have degreeCap := C5ContactPatternBound.degree_sum_cap G v Z avoid degree maxDegree pSize
    (fun {x y} hx hy => independent x hx y hy) twice
  have count := edge_count_six G v degree isolated (fun {x y} hx hy => independent x hx y hy)
  have eCap := G.edgeCountIn_le_pairBudget (zeroRows G v).toList
  rw [Finset.length_toList, three, pairBudget_eq] at eCap
  omega

end Erdos556External.C5DegreeSixThreeZerosSixIsolates

#print axioms Erdos556External.C5DegreeSixThreeZerosSixIsolates.excluded
