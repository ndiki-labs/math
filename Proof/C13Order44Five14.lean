module
public meta import Lean.PrivateName
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. Use the short exterior path to bound
the edges incident to seven-contact rows for the fourteen-edge return. -/
namespace Erdos556External.C13Order44Five14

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

macro "fiveRoute%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

private theorem sevenCovered :
    (fiveRoute% C13Order43MotifModel Erdos556External.C13Order43MotifModel.coverage) 5 7 7 7=true := by
  decide +kernel

private theorem noFour {n : Nat} {G : Graph n} {T : Triangular G}
    (h : C13Order43MotifEmbedding.ModeOf T 5) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xc : 7≤(support h x).length) (yc : 7≤(support h y).length)
    (P : On (relation G) 4 x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support h x).take 7
  let B := (support h y).take 7
  have aSub : A.Sublist (support h x) := List.take_sublist _ _
  have bSub : B.Sublist (support h y) := List.take_sublist _ _
  have aOK :=
    (fiveRoute% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member) 5
      ((fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.support_subset) h aSub)
      (show A.length=7 by simp [A,xc])
      ((fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) h hx aSub avoid)
  have bOK :=
    (fiveRoute% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member) 5
      ((fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.support_subset) h bSub)
      (show B.length=7 by simp [B,yc])
      ((fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) h hy bSub avoid)
  have certified := List.all_eq_true.mp (List.all_eq_true.mp sevenCovered A aOK) B bOK
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp certified
  obtain ⟨b,hb,path⟩ := List.any_eq_true.mp found
  exact (fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.conflictOn) h P
    (by decide) (by decide) (by decide) avoid
    ((fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.member) h aSub ha)
    ((fiveRoute% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.member) h bSub hb) path

private theorem budget : ∀ h : Fin 25,
    65+min 133 (C13SmallCliqueExteriorCaps.cap (24-h.val)+
      min (C13SmallCliqueExteriorCaps.cap h.val) (3*h.val)+
      min (h.val*(24-h.val)) (h.val+2*(24-h.val)))+144+2*h.val<377 := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=2)
    (length : T.route.length=14) (width : (exterior T).card=24)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤133) : False := by
  classical
  let W := exterior T
  let h : C13Order43MotifEmbedding.ModeOf T 5 := ⟨length.symm,by rw [size];decide⟩
  let f (z : Fin n) := (support h z).length
  let H := W.filter (fun z=>7≤f z)
  let L := W\H
  let e := G.edgeCountIn W.toList
  have wSize : W.card=24 := width
  have sub : H⊆W := Finset.filter_subset _ _
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ hh hl=>(Finset.mem_sdiff.mp hl).2 hh)
  have whole : H∪L=W := Finset.union_sdiff_of_subset sub
  have sides := Finset.card_union_of_disjoint apart
  rw [whole,wSize] at sides
  have noRoute (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 4 x y (↑(H∪L) : Set (Fin n))) := by
    rintro ⟨P⟩
    rw [whole] at P
    exact noFour h avoid (sub hx) (sub hy) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  obtain ⟨smallH,cut⟩ := C13ExteriorFourPathBound.cuts G H L apart noRoute
  have usual : directed G H L≤H.card*L.card := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have tally := Finset.sum_le_sum (s:=H)
      (fun z _=>Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) L))
    simpa [C13CliqueTenRowLedger.row] using tally
  have fitH := C13SmallCliqueExteriorCaps.paid G H (by omega) avoid
  have fitL := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  have total := (liveEdgeSplit%) G H L apart
  rw [whole] at total
  change e=G.edgeCountIn H.toList+G.edgeCountIn L.toList+directed G H L at total
  change e≤133 at sparse
  have fit : e≤min 133 (C13SmallCliqueExteriorCaps.cap (24-H.card)+
      min (C13SmallCliqueExteriorCaps.cap H.card) (3*H.card)+
      min (H.card*(24-H.card)) (H.card+2*(24-H.card))) := by
    apply le_min sparse
    rw [show 24-H.card=L.card by omega]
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
  let idx : Fin 25 := ⟨H.card,by omega⟩
  have tooFew := budget idx
  change 65+min 133 (C13SmallCliqueExteriorCaps.cap (24-H.card)+
    min (C13SmallCliqueExteriorCaps.cap H.card) (3*H.card)+
    min (H.card*(24-H.card)) (H.card+2*(24-H.card)))+144+2*H.card<377 at tooFew
  omega

#print axioms excludes
end Erdos556External.C13Order44Five14
