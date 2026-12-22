module
import all C13Order44Five14
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Use the short exterior path to bound
the edges incident to seven-contact rows in the order-45 profile. -/
namespace Erdos556External.C13Order45FiveFourteen

open RamseyC12 C13PathsOnDisjointSets C13ColourSmallCliqueReturns
open C13SmallCliquePhysicalCut (exterior)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13Order43MotifPaid (support)
open C13Order43MotifModel (V row connects)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem budget : ∀ h : Fin 26,
    65+min 156 (min (C13SmallCliqueExteriorCaps.cap (25-h.val)) (SimpleGraph.turanNumber (25-h.val) 5)+
      min (C13SmallCliqueExteriorCaps.cap h.val) (3*h.val)+
      min (h.val*(25-h.val)) (h.val+2*(25-h.val)))+150+2*h.val<382 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=2)
    (length : T.route.length=14) (width : (exterior T).card=25)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let h : C13Order43MotifEmbedding.ModeOf T 5 := ⟨length.symm,by rw [size];decide⟩
  let f (z : Fin n) := (support h z).length
  let H := W.filter (fun z=>7≤f z)
  let L := W\H
  let e := G.edgeCountIn W.toList
  have wSize : W.card=25 := width
  have sub : H⊆W := Finset.filter_subset _ _
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ hh hl=>(Finset.mem_sdiff.mp hl).2 hh)
  have whole : H∪L=W := Finset.union_sdiff_of_subset sub
  have sides := Finset.card_union_of_disjoint apart
  rw [whole,wSize] at sides
  have noRoute (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 4 x y (↑(H∪L) : Set (Fin n))) := by
    rintro ⟨P⟩
    rw [whole] at P
    exact (fiveRoute% C13Order44Five14 Erdos556External.C13Order44Five14.noFour) h avoid (sub hx) (sub hy) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  obtain ⟨smallH,cut⟩ := C13ExteriorFourPathBound.cuts G H L apart noRoute
  have usual : directed G H L≤H.card*L.card := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have tally := Finset.sum_le_sum (s:=H)
      (fun z _=>Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) L))
    simpa [C13CliqueTenRowLedger.row] using tally
  have fitH := C13SmallCliqueExteriorCaps.paid G H (by omega) avoid
  have fitL := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  have noSix := T.maximal
  rw [show C13SmallCliqueMarkedBlocks.clique T.a=5 by rw [size];decide] at noSix
  have lightCap := le_min fitL (C13Order45TuranReturn.inducedCap (r:=5) G L noSix)
  have total := (liveEdgeSplit%) G H L apart
  rw [whole] at total
  change e=G.edgeCountIn H.toList+G.edgeCountIn L.toList+directed G H L at total
  have all := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at all
  have sparse : e≤156 := all
  have fit : e≤min 156 (min (C13SmallCliqueExteriorCaps.cap (25-H.card)) (SimpleGraph.turanNumber (25-H.card) 5)+
      min (C13SmallCliqueExteriorCaps.cap H.card) (3*H.card)+
      min (H.card*(25-H.card)) (H.card+2*(25-H.card))) := by
    apply le_min sparse
    rw [show 25-H.card=L.card by omega]
    omega
  have feeH (z : Fin n) (hz : z∈H) : f z≤8 := C13Order43MotifPaid.row_le h (sub hz) avoid
  have feeL (z : Fin n) (hz : z∈L) : f z≤6 := by
    obtain ⟨spot,lo⟩ := Finset.mem_sdiff.mp hz
    by_contra! large
    exact lo (Finset.mem_filter.mpr ⟨spot,large⟩)
  have a := Finset.sum_le_sum feeH
  have b := Finset.sum_le_sum feeL
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at a b
  have sum := Finset.sum_union (f:=f) apart
  rw [whole] at sum
  have parent := (fiveRoute% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 3 length.symm avoid h
  have fixedFee : fixed T.a 3=65 := by rw [size];decide
  rw [fixedFee] at parent
  change G.edgeCount≤65+e+(∑ z∈W,f z) at parent
  let idx : Fin 26 := ⟨H.card,by omega⟩
  have tooFew := budget idx
  change 65+min 156 (min (C13SmallCliqueExteriorCaps.cap (25-H.card)) (SimpleGraph.turanNumber (25-H.card) 5)+
    min (C13SmallCliqueExteriorCaps.cap H.card) (3*H.card)+
    min (H.card*(25-H.card)) (H.card+2*(25-H.card)))+150+2*H.card<382 at tooFew
  omega

#print axioms excludes
end Erdos556External.C13Order45FiveFourteen
