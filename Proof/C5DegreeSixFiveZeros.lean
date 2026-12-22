module
public meta import Lean.PrivateName
import all C5DegreeSixLargeZero
import all C5FiveShoreContactCap

/-! Five zero rows at a degree-six anchor force three isolated shore
vertices and no single rows. The five zero rows then need at least
seven internal edges, so no exterior vertex can have three contacts
to them. This contradicts the required cut size. -/
namespace Erdos556External.C5DegreeSixFiveZeros

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false

macro "fiveZeroPrivate%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodBudget name.getId))

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6)
    (fiveZeros : (zeroRows G v).card=5) : False := by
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
  let M := multiple G v
  let P := E\Z
  let X := G.cutCount E.toList B.toList
  let Y := G.cutCount P.toList Z.toList
  change Z.card=5 at fiveZeros
  obtain ⟨profile,_,_,inside,_,_,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at profile
  change G.edgeCountIn A.toList≤G.degree v-I.card at inside
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree] at profile inside eSize lSize
  change E.card=10 at eSize
  rw [fiveZeros] at lSize
  let available := L.card+Q.card+T.card
  have room := profile.2.1
  change Z.card+Q.card+T.card≤16-6 at room
  have free : available=5 := by dsimp only [available]; omega
  have zE (x : Fin 17) (hx : x∈Z) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have noV (x : Fin 17) (hx : x∈E) : ¬H.Adj x v := by
    intro edge
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.symmetric edge⟩))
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
  have iThree : I.card=3 := by
    by_contra! notThree
    have small : I.card≤2 := by omega
    have noT := profile.2.2.2.2
    change T.card=0 ∨ 3≤I.card at noT
    have tZero := noT.resolve_right (by omega)
    rw [tZero,Nat.mul_zero,Nat.add_zero] at cutCap
    by_cases yes : Q.Nonempty
    · have paid := C5DoubleRowShoreBudget.cap G v avoid yes (.inl degree)
      have subset : A⊆N := Finset.sdiff_subset
      obtain ⟨cover,apart,_⟩ :=
        (fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.partition) N A subset
      have part := edge_split G A (N\A) apart
      rw [cover] at part
      change G.edgeCountIn N.toList≤G.degree v-2 at paid
      rw [degree] at paid
      dsimp only [available] at free
      omega
    have qZero := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp yes)
    rw [qZero,Nat.mul_zero,Nat.add_zero] at cutCap
    dsimp only [available] at free
    omega
  rw [iThree] at inside cutCap
  have xMin : 14≤X := by omega
  have xMax : X≤15 := by dsimp only [available] at free; omega
  have lZero : L.card=0 := by dsimp only [available] at free; omega
  have zIn : Z⊆E := zE
  obtain ⟨pCover,pApart,pCount⟩ :=
    (fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.partition) E Z zIn
  change Z∪P=E at pCover
  change Disjoint Z P at pApart
  change Z.card+P.card=E.card at pCount
  have pFive : P.card=5 := by omega
  have pE : P⊆E := Finset.sdiff_subset
  have pM : P⊆M := by
    intro x hx
    by_contra! absent
    obtain ⟨inE,outZ⟩ := Finset.mem_sdiff.mp hx
    have xL : x∈L := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inE,absent⟩,outZ⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp lZero)) ⟨x,xL⟩
  have pZero : G.edgeCountIn P.toList=0 := by
    apply no_edges G
    intro x hx y hy
    have xM := pM (Finset.mem_toList.mp hx)
    have yM := pM (Finset.mem_toList.mp hy)
    have positive : (row G v y).Nonempty :=
      Finset.card_pos.mp (by have count := (Finset.mem_filter.mp yM).2; omega)
    exact Bool.eq_false_of_not_eq_true (C5ExteriorSingles.nonlink_of_multiple G v avoid
      xM (pE (Finset.mem_toList.mp hy)) positive)
  have edgeE := edge_split G P Z pApart.symm
  rw [Finset.union_comm P Z,pCover,pZero,Nat.zero_add] at edgeE
  change G.edgeCountIn E.toList=G.edgeCountIn Z.toList+Y at edgeE
  have zQuiet : G.cutCount Z.toList B.toList=0 := by
    apply G.cutCount_zero
    intro x hx y hy
    apply Bool.eq_false_of_not_eq_true
    intro edge
    have zx := Finset.mem_toList.mp hx
    have insideB : y∈insert v N := Finset.mem_toList.mp hy
    rcases Finset.mem_insert.mp insideB with eq|inN
    · exact noV x (zE x zx) (eq ▸ edge)
    exact nearZ y inN x zx (H.symmetric edge)
  have xCut : X=G.cutCount P.toList B.toList := by
    change G.cutCount E.toList B.toList=_
    rw [←pCover,(fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.across),
      Finset.sum_union pApart,←(fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.across),
      ←(fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.across),zQuiet,Nat.zero_add]
  have bzSep : Disjoint B Z := split.symm.mono_right zIn
  have pSep : Disjoint P (B∪Z) :=
    Finset.disjoint_left.mpr (fun x hP hBZ=>
      (Finset.mem_union.mp hBZ).elim
        (fun inB=>Finset.disjoint_left.mp split (pE hP) inB)
        (fun inZ=>(Finset.mem_sdiff.mp hP).2 inZ))
  have cutTotal : G.cutCount P.toList (B∪Z).toList=X+Y := by
    rw [xCut]
    change G.cutCount P.toList (B∪Z).toList =
      G.cutCount P.toList B.toList+G.cutCount P.toList Z.toList
    simp only [(fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.across)]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.filter_union]
    exact Finset.card_union_of_disjoint (bzSep.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have degreeP := C5ExteriorIncidentBudget.incident_le G P (B∪Z) pSep 6
    (fun x _=>maxDegree x)
  rw [pZero,cutTotal,pFive,Nat.mul_zero,Nat.zero_add] at degreeP
  have denseZ : 7≤G.edgeCountIn Z.toList := by omega
  have capY : Y≤10 := by
    change G.cutCount P.toList Z.toList≤10
    rw [(fiveZeroPrivate% Erdos556External.C5NeighbourhoodBudget.across)]
    have pay := Finset.sum_le_sum (s:=P) (fun x hx=>C5FiveShoreContactCap.cap
      G avoid Z fiveZeros denseZ x (Finset.mem_sdiff.mp hx).2)
    simpa [pFive] using pay
  have capZ := G.edgeCountIn_le_pairBudget Z.toList
  rw [Finset.length_toList,fiveZeros] at capZ
  change G.edgeCountIn Z.toList≤10 at capZ
  omega

theorem only_three_or_four (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6) :
    (zeroRows G v).card=3 ∨ (zeroRows G v).card=4 := by
  rcases C5DegreeSixLargeZero.finite_zero_range G v avoid dense noMatching maxDegree degree
    with three|four|five
  · exact .inl three
  · exact .inr four
  exact (excluded G v avoid dense noMatching maxDegree degree five).elim

#print axioms excluded
#print axioms only_three_or_four
end Erdos556External.C5DegreeSixFiveZeros
