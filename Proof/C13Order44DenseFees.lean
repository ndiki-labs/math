module
public meta import Lean.PrivateName
import all C13Order44CleanFee

/-! Christian Hissibini, private. Couple the clean-side fee with
the defects forced by the six-contact rows in the four-clique case. -/
namespace Erdos556External.C13Order44DenseFees

open RamseyC12 C13PathsOnDisjointSets C13ColourSmallCliqueReturns
open C13SmallCliquePhysicalCut (exterior marked)
open C13SixGoodCut (defect totalDefect)
open C13CliqueTenRowLedger (row)
open C13Order44DenseCut (DenseParts)
open C13Order44CleanFee (clean)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13Order43MotifPaid (support row_le no_exterior_path)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

macro "reuseDense%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

private def corner (a b e h : Nat) : Nat :=
  if h=0 then 0 else min a b-(a*b-e)/((h+1)/2)

private def paired (a b e h : Nat) : Nat :=
  min (49+e+122+(if h=0 then 2 else 4)*((a*b-e)/2))
    (49+e+(140+h-2*corner a b e h))

private def paidRow (a : Nat) : Bool :=
  let b := 28-a
  (List.range (a*b-183)).all fun j=>
    (List.range 29).all fun h=>decide (paired a b (184+j) h<377)

private theorem checked : ∀ a : Fin 29,paidRow a.val=true := by decide +kernel

private theorem finishRow (a b e h : Nat) (sides : a+b=28)
    (low : 184≤e) (high : e≤a*b) (count : h≤28) : paired a b e h<377 := by
  let idx : Fin 29 := ⟨a,by omega⟩
  have row := checked idx
  change paidRow a=true at row
  unfold paidRow at row
  rw [show 28-a=b by omega] at row
  have listed := List.all_eq_true.mp row (e-184) (List.mem_range.mpr (by omega))
  rw [show 184+(e-184)=e by omega] at listed
  exact of_decide_eq_true (List.all_eq_true.mp listed h (List.mem_range.mpr (by omega)))

theorem triangle12 {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=0)
    (length : T.route.length=12) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 377≤G.edgeCount) (exteriorDense : 184≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let h : C13Order43MotifEmbedding.ModeOf T 1 := ⟨length.symm,by rw [size];decide⟩
  obtain ⟨D⟩ := C13Order44DenseCut.recruit G W width avoid noSix exteriorDense
  have remain := C13Order44CleanFee.dirtyCap D
  have fee := C13Order44CleanFee.pays T h D avoid (by omega) 6 (by decide) (fun _ hz=>row_le h hz avoid)
  have main := (reuseDense% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 1 length.symm avoid h
  have cost : fixed T.a 1=48 := by rw [size];decide
  have cliqueSize : C13SmallCliqueMarkedBlocks.clique T.a=3 := by rw [size];decide
  rw [cost] at main
  change G.edgeCount≤48+G.edgeCountIn W.toList+(∑ z∈W,(support h z).length) at main
  change (∑ z∈W,(support h z).length)≤4*W.card+2*(C13SmallCliqueMarkedBlocks.clique T.a-2)+6+
    (6-4)*(W\clean D).card at fee
  rw [width,cliqueSize] at fee
  have sizeAB := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sizeAB
  have product : D.A.card*D.B.card≤196 := by
    have check : ∀ a : Fin 29,a.val*(28-a.val)≤196 := by decide +kernel
    have law := check ⟨D.A.card,by omega⟩
    change D.A.card*(28-D.A.card)≤196 at law
    rwa [show 28-D.A.card=D.B.card by omega] at law
  have er := D.product
  change 184≤G.edgeCountIn W.toList at exteriorDense
  omega

theorem four11 {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true)
    (dense : 377≤G.edgeCount) (exteriorDense : 184≤G.edgeCountIn (exterior T).toList) : False := by
  classical
  let W := exterior T
  let view : C13Order43MotifEmbedding.ModeOf T 2 := ⟨length.symm,by rw [size];decide⟩
  let f (z : Fin n) := (support view z).length
  let H := W.filter (fun z=>6≤f z)
  let L := W.filter (fun z=>f z≤3)
  let h := H.card
  let e := G.edgeCountIn W.toList
  obtain ⟨D⟩ := C13Order44DenseCut.recruit G W width avoid noSix exteriorDense
  let d := D.A.card*D.B.card-e
  have sides := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sides
  have aSub : D.A⊆W := fun _ hz=>D.cover ▸ Finset.mem_union_left _ hz
  have bSub : D.B⊆W := fun _ hz=>D.cover ▸ Finset.mem_union_right _ hz
  have hFit : h≤28 := by
    have count := Finset.card_le_card (Finset.filter_subset (fun z=>6≤f z) W)
    change h≤W.card at count
    exact count.trans_eq width
  have highAcross {u v : Fin n} (hu : u∈H) (hv : v∈W) (vMany : 4≤f v) :
      ¬(relation G).Adj u v := by
    intro uv
    obtain ⟨uW,uMany⟩ := Finset.mem_filter.mp hu
    let edge := (reuseDense% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
      uW hv uv
    exact no_exterior_path view .four11 uW hv avoid uMany vMany edge (by decide)
  have debts (A B : Finset (Fin n)) (aSub : A⊆W) (bSub : B⊆W)
      (balance : totalDefect G A B=d) :
      (A.filter (fun z=>6≤f z)).card*(B.card-(B.filter (fun z=>f z≤3)).card)≤d := by
    let HA := A.filter (fun z=>6≤f z)
    let LB := B.filter (fun z=>f z≤3)
    have each (z : Fin n) (hz : z∈HA) : B.card-LB.card≤defect G B z := by
      have sub : row G B z⊆LB := by
        intro y hy
        obtain ⟨yB,edge⟩ := Finset.mem_filter.mp hy
        obtain ⟨zA,high⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨yB,?_⟩
        by_contra! enough
        exact highAcross (Finset.mem_filter.mpr ⟨aSub zA,high⟩) (bSub yB) enough edge
      have size := Finset.card_le_card sub
      unfold defect
      omega
    have paid := Finset.sum_le_sum (s:=HA) each
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
    have all := Finset.sum_le_sum_of_subset (f:=defect G B) (Finset.filter_subset _ A :
      HA⊆A)
    have tally := (reuseDense% C13SixGoodCut Erdos556External.C13SixGoodCut.defect_sum) G A B
    have sumEq : (∑ x∈A,defect G B x)=d := by unfold totalDefect at balance;omega
    exact paid.trans (all.trans_eq sumEq)
  have small : corner D.A.card D.B.card e h≤L.card := by
    unfold corner
    by_cases empty : h=0
    · simp [empty]
    rw [ite_eq_right empty]
    let k := (h+1)/2
    have positive : 0<k := by omega
    let HA := D.A.filter (fun z=>6≤f z)
    let HB := D.B.filter (fun z=>6≤f z)
    have cover : HA∪HB=H := by
      ext z
      rw [Finset.mem_union]
      have crossed : (z∈D.A ∨ z∈D.B) ↔ z∈W := by rw [←Finset.mem_union,D.cover]
      simp only [HA,HB,H,Finset.mem_filter]
      rw [←crossed]
      tauto
    have hSize : h=HA.card+HB.card := by
      have dis : Disjoint HA HB :=
        D.apart.mono (Finset.filter_subset (fun z=>6≤f z) D.A)
          (Finset.filter_subset (fun z=>6≤f z) D.B)
      change H.card=HA.card+HB.card
      rw [←cover,Finset.card_union_of_disjoint dis]
    have certify {B : Finset (Fin n)} (bSub : B⊆W) (cmp : min D.A.card D.B.card≤B.card)
        {strong : Nat} (many : k≤strong)
        (bounds : strong*(B.card-(B.filter (fun z=>f z≤3)).card)≤d) :
        min D.A.card D.B.card-d/k≤L.card := by
      let LB := B.filter (fun z=>f z≤3)
      have cap : k*(B.card-LB.card)≤d :=
        (Nat.mul_le_mul_right (B.card-LB.card) many).trans bounds
      have debt : B.card-LB.card≤d/k :=
        (Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm];exact cap)
      have sub : LB⊆L := by
        intro z hz
        obtain ⟨zB,bill⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨bSub zB,bill⟩
      have count := Finset.card_le_card sub
      omega
    change min D.A.card D.B.card-d/k≤L.card
    by_cases many : k≤HA.card
    · exact certify bSub (min_le_right ..) many (debts D.A D.B aSub bSub D.defectA)
    exact certify aSub (min_le_left ..) (show k≤HB.card by omega) (debts D.B D.A bSub aSub D.defectB)
  have rowBound (z : Fin n) (hz : z∈W) : f z≤6 := row_le view hz avoid
  have tariff (z : Fin n) (hz : z∈W) : f z+(if z∈L then 2 else 0)≤5+(if z∈H then 1 else 0) := by
    by_cases top : z∈H
    · have notLow : z∉L := fun inside=>by
        have high := (Finset.mem_filter.mp top).2
        have low := (Finset.mem_filter.mp inside).2
        omega
      simpa [top,notLow] using rowBound z hz
    by_cases low : z∈L
    · have bound := (Finset.mem_filter.mp low).2
      change f z≤3 at bound
      simp [top,low]
      omega
    simp [top,low]
    by_contra! fail
    exact top (Finset.mem_filter.mpr ⟨hz,fail⟩)
  have sum := Finset.sum_le_sum tariff
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at sum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have filtH : W.filter (·∈H)=H := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,
      fun hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hz⟩⟩
  have filtL : W.filter (·∈L)=L := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,
      fun hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hz⟩⟩
  rw [filtH,filtL,show W.card=28 from width] at sum
  have credit : (∑ z∈W,f z)≤140+h-2*corner D.A.card D.B.card e h := by
    change (∑ z∈W,f z)+L.card*2≤140+h at sum
    omega
  have noBig (empty : h=0) (z : Fin n) (hz : z∈W) : f z≤5 := by
    by_contra! many
    have atH : z∈H := Finset.mem_filter.mpr ⟨hz,many⟩
    have count := Finset.card_pos.mpr ⟨z,atH⟩
    change 0<h at count
    omega
  have usual : (∑ z∈W,f z)≤122+(if h=0 then 2 else 4)*(d/2) := by
    have rem := C13Order44CleanFee.dirtyCap D
    change (W\clean D).card≤2*(d/2) at rem
    by_cases empty : h=0
    · rw [ite_eq_left empty]
      have bound := C13Order44CleanFee.pays T view D avoid (by omega) 5 (by decide) (noBig empty)
      change (∑ z∈W,f z)≤4*W.card+2*(C13SmallCliqueMarkedBlocks.clique T.a-2)+6+
        (5-4)*(W\clean D).card at bound
      rw [show W.card=28 from width,show C13SmallCliqueMarkedBlocks.clique T.a=4 by rw [size];decide] at bound
      omega
    rw [ite_eq_right empty]
    have bound := C13Order44CleanFee.pays T view D avoid (by omega) 6 (by decide) rowBound
    change (∑ z∈W,f z)≤4*W.card+2*(C13SmallCliqueMarkedBlocks.clique T.a-2)+6+
      (6-4)*(W\clean D).card at bound
    rw [show W.card=28 from width,show C13SmallCliqueMarkedBlocks.clique T.a=4 by rw [size];decide] at bound
    omega
  have main := (reuseDense% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid view
  rw [show fixed T.a 0=49 by rw [size];decide] at main
  change G.edgeCount≤49+e+(∑ z∈W,f z) at main
  have finish := finishRow D.A.card D.B.card e h sides.symm exteriorDense D.product hFit
  unfold paired at finish
  change min (49+e+122+(if h=0 then 2 else 4)*(d/2))
    (49+e+(140+h-2*corner D.A.card D.B.card e h))<377 at finish
  clear * - dense main credit usual finish
  omega

#print axioms triangle12
#print axioms four11
end Erdos556External.C13Order44DenseFees
