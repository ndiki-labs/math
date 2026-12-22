module
public meta import Lean.PrivateName
import all C5ExteriorIncidentBudget
import all C5IndependentShoreReserve
import all C5DegreeSevenSingletonZero

/-! At a degree-six anchor, two zero rows give at most twelve edges
incident to a zero row. This defeats the density bound unless the
shore is independent, when the matching argument applies. -/
namespace Erdos556External.C5DegreeSixTwoZeros

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5NeighbourhoodEdges C5ArrangeMatching
set_option autoImplicit false

macro "activeAtSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5ExteriorSingles name.getId))

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6)
    (twoZero : (zeroRows G v).card=2) : False := by
  classical
  let H := relation G
  let N := near G v
  let I := isolates G v
  let A := active G v
  let E := exterior G v
  let Z := zeroRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  let M := multiple G v
  change Z.card=2 at twoZero
  obtain ⟨fits,_,total,inside,_,aSize,_,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  change G.edgeCountIn A.toList≤G.degree v-I.card at inside
  change A.card=G.degree v-I.card at aSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree] at fits total inside aSize lSize
  rw [twoZero] at lSize
  have shape : E = (Finset.univ.erase v) \ N := by
    ext x
    simp [E, exterior, N, Finset.mem_sdiff, Finset.mem_erase, not_or]
  have tIn : T⊆M := by
    intro x hx
    unfold T largeRows at hx
    rw [←shape] at hx
    obtain ⟨inE,count⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨inE, by omega⟩
  have mSize := Finset.card_sdiff_add_card_eq_card tIn
  change Q.card+T.card=M.card at mSize
  have matched := C5ExteriorDissociation.exterior_matching_budget G v avoid noMatching
  change 3*M.card+2*L.card≤21 at matched
  have tBound : T.card≤5 := by
    have sum := fits.2.1
    rw [twoZero] at sum
    omega
  have eBound := C5ExteriorIncidentBudget.exterior_cap G v avoid 6 maxDegree
  change G.edgeCountIn E.toList≤Z.card*6+G.edgeCountIn L.toList at eBound
  rw [twoZero] at eBound
  have lBound := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lBound
  have combined : G.edgeCount+2*T.card≤34+G.edgeCountIn A.toList+I.card*T.card := by
    have sum := fits.2.1
    rw [twoZero] at sum
    omega
  have iUpper := fits.1
  have nCount : N.card=6 := (C12AnchorCutBudget.whole G v).trans degree
  have iN : I⊆N := Finset.filter_subset _ _
  by_cases allI : I.card=6
  · have equal := Finset.eq_of_subset_of_card_le iN (by omega : N.card≤I.card)
    have quiet (x : Fin 17) (hx : x∈N) (y : Fin 17) (hy : y∈N) : ¬H.Adj x y :=
      fun edge => Bool.false_ne_true (((Finset.mem_filter.mp (equal.symm ▸ hx)).2 y hy).symm.trans edge)
    exact C5IndependentShoreReserve.excluded G v avoid noMatching quiet (by
      change Z.card≤2
      omega) (by
      change G.degree v+Z.card=8
      omega)
  have iNotFive : I.card≠5 := by
    intro five
    have one : A.card=1 := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    obtain ⟨b,hb,edge⟩ := (activeAtSix% Erdos556External.C5ExteriorSingles.active_neighbour) G v a ha
    have same := Finset.card_le_one.mp (by omega : A.card≤1) a ha b hb
    exact H.loopless b (same ▸ edge)
  by_cases four : I.card=4
  · have aTwo : A.card=2 := by omega
    have cap := G.edgeCountIn_le_pairBudget A.toList
    rw [Finset.length_toList,aTwo] at cap
    change G.edgeCountIn A.toList≤1 at cap
    rw [four] at combined
    omega
  by_cases three : I.card=3
  · rw [three] at inside combined
    omega
  have tPay := Nat.mul_le_mul_right T.card (by omega : I.card≤2)
  omega

theorem three_zero_rows (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    3≤(zeroRows G v).card := by
  have first := C5LowDegreeExteriorProfiles.degree_six_has_two_zero_rows
    G v avoid dense noMatching degree
  by_contra! small
  exact excluded G v avoid dense noMatching maxDegree degree (by omega)

#print axioms excluded
#print axioms three_zero_rows
end Erdos556External.C5DegreeSixTwoZeros
