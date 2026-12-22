module
public meta import Lean.PrivateName
import all C5ExteriorDegreeLedger
import all C5ExteriorPositiveReserve

/-! Three zero rows give seven positive rows. The density excludes
fewer than three idle shore vertices, and the matching transfer
excludes exactly three. The remaining idle counts are four and six. -/
namespace Erdos556External.C5DegreeSixThreeZeros

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

macro "threeZeroActive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5ExteriorSingles name.getId))

theorem profile (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6)
    (threeZeros : (zeroRows G v).card=3) :
    (isolates G v).card=4 ∨ (isolates G v).card=6 := by
  classical
  let H := relation G
  let N := near G v
  let B := insert v N
  let I := isolates G v
  let A := active G v
  let E := exterior G v
  let Z := zeroRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  let P := E\Z
  let X := G.cutCount E.toList B.toList
  change Z.card=3 at threeZeros
  obtain ⟨fits,_,_,inside,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCountIn A.toList≤G.degree v-I.card at inside
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree] at fits inside aSize eSize lSize
  change E.card=10 at eSize
  have room := fits.2.1
  have enough : L.card+Q.card+T.card=7 := by omega
  have upperI := fits.1
  have incident := C5ExteriorIncidentBudget.exterior_cap G v avoid 6 maxDegree
  change G.edgeCountIn E.toList≤Z.card*6+G.edgeCountIn L.toList at incident
  rw [threeZeros] at incident
  have lBound := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lBound
  have ledger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+X at ledger
  rw [degree] at ledger
  have cutCap := C5ExteriorDegreeLedger.cut_cap G v avoid
  change X≤L.card+2*Q.card+I.card*T.card at cutCap
  have iNotSmall : 3≤I.card := by
    by_contra! few
    have tZero := (fits.2.2.2.2).resolve_right (by omega)
    rw [tZero,Nat.mul_zero,Nat.add_zero] at cutCap
    omega
  have iNotThree : I.card≠3 := by
    intro three
    rw [three] at inside aSize cutCap
    have aThree : A.card=3 := by omega
    have few : L.card≤2 := by omega
    have pCount : P.card=7 := by
      have zIn : Z⊆E := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have split := Finset.card_sdiff_add_card_eq_card zIn
      change P.card+Z.card=E.card at split
      omega
    exact C5ExteriorPositiveReserve.excluded G v avoid noMatching aThree pCount few
  have iNotFive : I.card≠5 := by
    intro five
    have one : A.card=1 := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    obtain ⟨b,hb,edge⟩ := (threeZeroActive% Erdos556External.C5ExteriorSingles.active_neighbour) G v a ha
    have same := Finset.card_le_one.mp (by omega : A.card≤1) a ha b hb
    exact H.loopless b (same ▸ edge)
  change I.card=4 ∨ I.card=6
  omega

#print axioms profile
end Erdos556External.C5DegreeSixThreeZeros
