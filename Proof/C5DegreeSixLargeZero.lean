module
import all C5ThreeAttachmentReserve
import all C5DegreeSixTwoZeros
import all C5DoubleRowShoreBudget
import all C5ExteriorDegreeLedger

/-! At a degree-six anchor, combine the cut bound with the same cut
charged against the exterior degrees. Six or more zero rows then force
a double row and six shore edges, in conflict with the double-row cap. -/
namespace Erdos556External.C5DegreeSixLargeZero

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6)
    (large : 6≤(zeroRows G v).card) : False := by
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
  let X := G.cutCount E.toList B.toList
  change 6≤Z.card at large
  obtain ⟨profile,_,_,inside,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at profile
  change G.edgeCountIn A.toList≤G.degree v-I.card at inside
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree] at profile inside aSize eSize lSize
  change E.card=10 at eSize
  let available := L.card+Q.card+T.card
  have room := profile.2.1
  change Z.card+Q.card+T.card≤16-6 at room
  have free : available≤4 := by dsimp only [available]; omega
  have zE (x : Fin 17) (hx : x∈Z) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have zN (x : Fin 17) (hx : x∈Z) : x∉N := fun near=>
    (Finset.mem_sdiff.mp (zE x hx)).2 (Finset.mem_insert_of_mem near)
  have nearZ (a : Fin 17) (ha : a∈N) (x : Fin 17) (hx : x∈Z) : ¬H.Adj a x := by
    intro edge
    have empty := (Finset.mem_filter.mp hx).2
    have inRow : a∈row G v x := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2,H.symmetric edge⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp empty)) ⟨a,inRow⟩
  obtain ⟨W,within,three,good⟩ := C5ThreeAttachmentReserve.recruit G avoid Z (by omega)
  have sep : Disjoint N W := Finset.disjoint_left.mpr (fun x hx hW=>zN x (within hW) hx)
  have reserve := C5ZeroAttachmentReserve.budget_of_matching G v avoid noMatching W sep
    (fun a ha x hx=>nearZ a ha x (within hx)) good
  change 2*G.degree v+I.card+3*W.card≤24 at reserve
  rw [degree,three] at reserve
  have iCap : I.card≤3 := by omega
  have split : Disjoint E B :=
    Finset.disjoint_left.mpr (fun _ hx hB=>(Finset.mem_sdiff.mp hx).2 hB)
  have outer := C5ExteriorIncidentBudget.incident_le G E B split 6 (fun x _=>maxDegree x)
  change 2*G.edgeCountIn E.toList+X≤E.card*6 at outer
  rw [eSize] at outer
  have ledger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+X at ledger
  rw [degree] at ledger
  have cutCap := C5ExteriorDegreeLedger.cut_cap G v avoid
  change X≤L.card+2*Q.card+I.card*T.card at cutCap
  have iSmall : I.card≤2 := by
    by_contra! high
    have threeI : I.card=3 := by omega
    rw [threeI] at inside cutCap
    dsimp only [available] at free
    omega
  have paid := Nat.mul_le_mul_right T.card iSmall
  have paired : X≤2*available := by dsimp only [available]; omega
  have iZero : I.card=0 := by omega
  have aExact : 6≤G.edgeCountIn A.toList := by omega
  have xLower : 8≤X := by omega
  have tZero := profile.2.2.2.2
  change T.card=0 ∨ 3≤I.card at tZero
  have emptyT : T.card=0 := tZero.resolve_right (by omega)
  rw [iZero,Nat.zero_mul,Nat.add_zero] at cutCap
  have qLarge : Q.Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [available] at free
    omega
  have shadow := C5DoubleRowShoreBudget.cap G v avoid qLarge (.inl degree)
  change G.edgeCountIn N.toList≤G.degree v-2 at shadow
  rw [degree] at shadow
  have emptyI := Finset.card_eq_zero.mp iZero
  have aN : A=N := by change N\I=N; rw [emptyI,Finset.sdiff_empty]
  rw [aN] at aExact
  omega

theorem finite_zero_range (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    (zeroRows G v).card=3 ∨ (zeroRows G v).card=4 ∨ (zeroRows G v).card=5 := by
  have atLeast := C5DegreeSixTwoZeros.three_zero_rows G v avoid dense noMatching maxDegree degree
  have atMost : ¬ 6≤(zeroRows G v).card :=
    excluded G v avoid dense noMatching maxDegree degree
  omega

#print axioms excluded
#print axioms finite_zero_range
end Erdos556External.C5DegreeSixLargeZero
