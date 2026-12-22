module
public meta import Lean.PrivateName
import all C5ExteriorDegreeLedger
import all C5TwoDoubleRowShoreBudget
import all C5SmallInducedCap

/-! With four zero rows, a small number of isolated shore vertices
forces a double row, equality in the incident budget, and hence at
least five double rows. Two disjoint contact components then force a
strict loss on the shore. -/
namespace Erdos556External.C5DegreeSixFourZeros

open RamseyC12 C12ShortCircumference C5NeighbourhoodReserve C5NeighbourhoodEdges
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

macro "fourZeroPrivate%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodBudget name.getId))
macro "fourZeroActive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5ExteriorSingles name.getId))

theorem profile (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤6) (degree : G.degree v=6)
    (fourZeros : (zeroRows G v).card=4) :
    (isolates G v).card=3 ∨ (isolates G v).card=4 ∨ (isolates G v).card=6 := by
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
  change Z.card=4 at fourZeros
  obtain ⟨fits,_,_,inside,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCountIn A.toList≤G.degree v-I.card at inside
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree] at fits inside aSize eSize lSize
  change E.card=10 at eSize
  have room := fits.2.1
  have enough : L.card+Q.card+T.card=6 := by omega
  have upperI := fits.1
  have incident := C5ExteriorIncidentBudget.exterior_cap G v avoid 6 maxDegree
  change G.edgeCountIn E.toList≤Z.card*6+G.edgeCountIn L.toList at incident
  rw [fourZeros] at incident
  have lBound := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lBound
  have ledger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+X at ledger
  rw [degree] at ledger
  have cutCap := C5ExteriorDegreeLedger.cut_cap G v avoid
  change X≤L.card+2*Q.card+I.card*T.card at cutCap
  have eBound := C5SmallInducedCap.ten G avoid E eSize
  have subset : A⊆N := Finset.sdiff_subset
  obtain ⟨cover,apart,_⟩ :=
    (fourZeroPrivate% Erdos556External.C5NeighbourhoodBudget.partition) N A subset
  have part := edge_split G A (N\A) apart
  rw [cover] at part
  have smaller : G.edgeCountIn A.toList≤G.edgeCountIn N.toList := by omega
  have iNotSmall : 3≤I.card := by
    by_contra! few
    have tZero := (fits.2.2.2.2).resolve_right (by omega)
    rw [tZero,Nat.mul_zero,Nat.add_zero] at cutCap
    have qSome : Q.Nonempty := by
      by_contra! h
      have hZero := Finset.card_eq_zero.mpr h
      rw [hZero,Nat.mul_zero,Nat.add_zero] at cutCap
      omega
    have nCap := C5DoubleRowShoreBudget.cap G v avoid qSome (.inl degree)
    change G.edgeCountIn N.toList≤G.degree v-2 at nCap
    rw [degree] at nCap
    have aMin : 4≤G.edgeCountIn A.toList := by omega
    have lFew : L.card≤1 := by omega
    have qMany : 5≤Q.card := by omega
    have iNotTwo : I.card≠2 := by
      intro two
      have aFour : A.card=4 := by omega
      have noP := C5NeighbourhoodDegree.no_three G v A
        (fun _ hA=>(Finset.mem_filter.mp (subset hA)).2) avoid
      obtain ⟨aCap,mod⟩ := C5NeighbourhoodEdges.at_most_vertices_and_equality G A noP
      have tie : G.edgeCountIn A.toList=A.card := by omega
      have bad := mod tie
      rw [aFour] at bad
      contradiction
    have nSmaller := C5TwoDoubleRowShoreBudget.cap G v avoid maxDegree degree
      (by change I.card≤1;omega) qMany
    change G.edgeCountIn N.toList≤3 at nSmaller
    omega
  have iNotFive : I.card≠5 := by
    intro five
    have one : A.card=1 := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    obtain ⟨b,hb,edge⟩ := (fourZeroActive% Erdos556External.C5ExteriorSingles.active_neighbour) G v a ha
    have same := Finset.card_le_one.mp (by omega : A.card≤1) a ha b hb
    exact H.loopless b (same ▸ edge)
  change I.card=3 ∨ I.card=4 ∨ I.card=6
  omega

#print axioms profile
end Erdos556External.C5DegreeSixFourZeros
