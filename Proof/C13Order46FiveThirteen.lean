module
import all C13Order45CrownLight
import all C13Order45CutBound
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. At a thirteen-edge return on a
five-clique, the marked path bound and the cap of four for light rows
give incompatible edge budgets at order 46. -/
namespace Erdos556External.C13Order46FiveThirteen

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed)
open C13Order44CrownEmbedding (embedding)
open C13Order49AnchorWindows (contacts)
open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support)
open C13Order45CrownLight (candidates)
open C13SmallCliqueDenseRows (fixed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem noFiveLight : (candidates 1 5).isEmpty=true := by decide +kernel

private abbrev V := C13Order44CrownModel.V 1
private abbrev domain := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 1 7
private def hits (A B : List V) : Bool := A.any (fun a=>B.any (C13Order44CrownModel.connects 1 7 a))
private theorem checked : domain.all (fun A=>domain.all (hits A))=true := by decide +kernel

private theorem forbid {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (fx : 7≤(support v x).length) (fy : 7≤(support v y).length)
    (P : On (relation G) 4 x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support v x).take 7
  let B := (support v y).take 7
  have aSub : A.Sublist (support v x) := List.take_sublist _ _
  have bSub : B.Sublist (support v y) := List.take_sublist _ _
  have allowed {z : Fin n} (out : z∈exterior T) {F : List V}
      (sub : F.Sublist (support v z)) (len : F.length=7) : F∈domain :=
    (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.member)
      1 (sub.trans List.filter_sublist) len
      ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.permitted) v out sub avoid)
  have aOkay := allowed hx aSub (by simp [A,fx])
  have bOkay := allowed hy bSub (by simp [B,fy])
  obtain ⟨a,ha,step⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked A aOkay) B bOkay)
  obtain ⟨b,hb,jump⟩ := List.any_eq_true.mp step
  exact (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.conflictOn)
    v P (by decide) (by decide) (by decide) avoid
    ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.member) v aSub ha)
    ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.member) v bSub hb) jump

private theorem numbers : ∀ m h : Fin 28,h.val≤m.val→
    let l := 27-m.val
    let r := 27-h.val
    60+min (min 182 (C13SmallCliqueExteriorCaps.cap r+3*h.val/2+h.val+2*r))
      (min (3*m.val) (SimpleGraph.turanNumber m.val 5)+
        min (m.val*l) (max 72 (69+l))+SimpleGraph.turanNumber l 5)+6*m.val+h.val+4*l<386 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=13) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let view : ModeOf T 1 := ⟨length.symm,by rw [five];decide⟩
  have wSize : W.card=27 := width
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : M∪L=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,wSize] at sizes
  have ledger := (priorTuran% C13Order44CrownLedger Erdos556External.C13Order44CrownLedger.coreLedger)
    T view 2 length.symm avoid
  rw [show fixed T.a 2=60 by rw [five];decide] at ledger
  change G.edgeCount≤60+G.edgeCountIn W.toList+(∑ z∈W,(support view z).length) at ledger
  have add := Finset.sum_union (f:=fun z=>(support view z).length) apart
  rw [cover] at add
  let H := M.filter (fun z=>7≤(support view z).length)
  let R := W \ H
  let f (z : Fin n) := (support view z).length
  have mSub : M⊆W := Finset.filter_subset _ _
  have hm : H⊆M := Finset.filter_subset _ _
  have hw := hm.trans mSub
  have hSize := Finset.card_le_card hm
  have dis : Disjoint H R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have full : H∪R=W := Finset.union_sdiff_of_subset hw
  have rSize : R.card=27-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hw,wSize]
  have high (z : Fin n) (hz : z∈M) : f z≤6+(if z∈H then 1 else 0) := by
    by_cases rich : z∈H
    · simpa only [f,rich,ite_true,show C13Order44CrownModel.cap 1=7 by decide] using
        C13Order44CrownPaid.row_le view (mSub hz) avoid
    simp only [rich,ite_false,Nat.add_zero]
    by_contra! top
    exact rich (Finset.mem_filter.mpr ⟨hz,top⟩)
  have noFour (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 4 x y (↑(H∪R) : Set (Fin n))) := by
    rintro ⟨P⟩
    rw [full] at P
    exact forbid view avoid (hw hx) (hw hy) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  have crossing := (C13ExteriorFourPathBound.cuts G H R dis noFour).2
  have noPath : C13SmallCliqueMarkedPathBound.Free G H 4 := by
    rintro x y ⟨P⟩
    exact noFour x (head_mem P) y (tail_mem P) ⟨⟨P.path,fun i=>Finset.mem_union_left _ (P.contained i)⟩⟩
  have inside := C13SmallCliqueMarkedPathBound.paid G H (by decide : 1≤4) noPath
  have rCap := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  have split := (liveEdgeSplit%) G H R dis
  rw [full] at split
  have wholeCap : G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (27-H.card)+3*H.card/2+H.card+2*(27-H.card) := by
    rw [←rSize,split]
    omega
  have low (z : Fin n) (hz : z∈L) : (support view z).length≤4 :=
    C13Order45CrownLight.cap view hz avoid noFiveLight
  have highSum := Finset.sum_le_sum high
  have lowSum := Finset.sum_le_sum low
  have highFilter : M.filter (·∈H)=H := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨hm hz,hz⟩⟩
  have pay : (∑ z∈M, (6+(if z∈H then 1 else 0)))=6*M.card+H.card := by
    rw [Finset.sum_add_distrib,←Finset.sum_filter,highFilter,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm M.card 6]
  rw [pay] at highSum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at lowSum
  have edges := (liveEdgeSplit%) G M L apart
  rw [cover] at edges
  have capW := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at capW
  change G.edgeCountIn W.toList≤182 at capW
  have noSix := T.maximal
  rw [show clique T.a=5 by rw [five];decide] at noSix
  have capL := C13Order45TuranReturn.inducedCap (r:=5) G L noSix
  have capM := C13Order45TuranReturn.inducedCap (r:=5) G M noSix
  have free : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro u v ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>(Finset.mem_filter.mp (P.contained i)).1⟩⟩
  have paidM := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) free
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←sizes,five] at cut
  change directed G M L≤max 72 (81+L.card-12) at cut
  rw [show 81+L.card-12=69+L.card by omega] at cut
  have cutProduct : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have capM' : G.edgeCountIn M.toList≤min (3*M.card) (SimpleGraph.turanNumber M.card 5) :=
    le_min (by omega) capM
  have cut' := le_min cutProduct cut
  have exact : G.edgeCountIn W.toList≤min 182
    (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
      min (M.card*L.card) (max 72 (69+L.card))+SimpleGraph.turanNumber L.card 5) :=
    le_min capW (by omega)
  have bad := numbers ⟨M.card,by omega⟩ ⟨H.card,by omega⟩ hSize
  change 60+min (min 182 (C13SmallCliqueExteriorCaps.cap (27-H.card)+3*H.card/2+H.card+2*(27-H.card)))
      (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
        min (M.card*(27-M.card)) (max 72 (69+(27-M.card)))+SimpleGraph.turanNumber (27-M.card) 5)+
      6*M.card+H.card+4*(27-M.card)<386 at bad
  rw [show 27-M.card=L.card by omega] at bad
  change (∑ z∈M,(support view z).length)≤6*M.card+H.card at highSum
  omega

#print axioms excludes
end Erdos556External.C13Order46FiveThirteen
