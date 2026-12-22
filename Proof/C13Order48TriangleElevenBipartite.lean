module
import all C13Order48TriangleElevenDense
import all C13Order47TriangleElevenLarge

/-! The real exterior of the eleven-edge triangle return at order 48
cannot be bipartite, even at the larger bound for the core with chords. -/
namespace Erdos556External.C13Order48TriangleElevenBipartite

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SixGoodCut (kept totalDefect)
open C13SixNearCutBudget (inducedExterior)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private noncomputable def marks {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0) :=
  (exterior T).filter (fun z => 5 ≤ (support v z).length)

private theorem markNumbers : ∀ h : Fin 34,
    391 ≤ 41 + C13SmallCliqueExteriorCaps.cap (33-h.val) + 33 + 132 + 2*h.val →
    h.val ≤ 6 := by decide +kernel

theorem markBudget {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (width : (exterior T).card = 33) (avoid : ¬G.ContainsCycle 13)
    (dense : 391 ≤ G.edgeCount)
    (cash : G.edgeCount ≤ 41 + G.edgeCountIn (exterior T).toList +
      ∑ z ∈ exterior T, (support v z).length) :
    (marks v).card ≤ 6 ∧ 206 ≤ G.edgeCountIn (exterior T).toList := by
  classical
  let W := exterior T
  let H := marks v
  let R := W \ H
  let fee (z : Fin n) := (support v z).length
  have stock : W.card = 33 := width
  have inside : H ⊆ W := Finset.filter_subset _ _
  have apart : Disjoint H R := Finset.disjoint_left.mpr
    (fun _ atH atR => (Finset.mem_sdiff.mp atR).2 atH)
  have cover : H ∪ R = W := Finset.union_sdiff_of_subset inside
  have rSize : R.card = 33-H.card := by
    rw [Finset.card_sdiff_of_subset inside,stock]
  have one (z : Fin n) (hz : z∈W) : (row G H z).card ≤ 1 :=
    (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.once_by_two)
      T v avoid z hz
  have count := Finset.sum_le_sum one
  rw [←directed_rows, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one, stock] at count
  have split : directed G W H = directed G H H + directed G R H := by
    rw [←cover,directed_rows,Finset.sum_union apart,←directed_rows,←directed_rows]
  rw [split,diagonal,symmetric G R H] at count
  have partition := (liveEdgeSplit%) G H R apart
  change G.edgeCountIn (H∪R).toList =
    G.edgeCountIn H.toList + G.edgeCountIn R.toList + directed G H R at partition
  rw [cover] at partition
  have room : H.card ≤ 33 := (Finset.card_le_card inside).trans_eq stock
  have cap := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  rw [rSize] at cap
  have rows (z : Fin n) (hz : z∈W) : fee z ≤ 4 + (if z∈H then 2 else 0) := by
    by_cases hm : z∈H
    · have bound : fee z≤6 := C13Order43MotifPaid.row_le v hz avoid
      simpa [hm] using bound
    · have low : ¬5 ≤ fee z := fun h => hm (Finset.mem_filter.mpr ⟨hz,h⟩)
      simp only [hm,ite_false,Nat.add_zero]
      omega
  have budget := Finset.sum_le_sum rows
  have selected : W.filter (·∈H) = H := Finset.filter_mem_eq_inter.trans
    (Finset.inter_eq_right.mpr inside)
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,selected,
    Finset.sum_const,Nat.nsmul_eq_mul,stock] at budget
  change (∑ z∈W,fee z) ≤ 132+H.card*2 at budget
  change G.edgeCount ≤ 41+G.edgeCountIn W.toList+∑ z∈W,fee z at cash
  have few := markNumbers ⟨H.card,by omega⟩
    (by change 391 ≤ 41+C13SmallCliqueExteriorCaps.cap (33-H.card)+33+132+2*H.card; omega)
  change H.card≤6 at few
  refine ⟨few,?_⟩
  change 206 ≤ G.edgeCountIn W.toList
  omega

def loss (m : Nat) : Nat := (33-m)*(34-m)/2

private theorem numbers : ∀ k : Fin 9, ∀ a : Fin 34, ∀ e : Fin 258,
    let m := 25+k.val
    206≤e.val+loss m → e.val≤a.val*(m-a.val) →
    let b := m-a.val
    let t := (b-5)/2
    let u := (a.val-5)/2
    let d := a.val*b-e.val
    let x := d/(t+1)
    let y := d/(u+1)
    5+2*t≤b ∧ 5+2*u≤a.val ∧ 6≤a.val-x ∧ 6≤b-y ∧
      41+e.val+loss m+66+2*(x+y+(33-m))+12≤390 := by decide +kernel

theorem excludes_large_part {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a = 0)
    (eleven : T.route.length = 11) (width : (exterior T).card = 33)
    (avoid : ¬G.ContainsCycle 13) (dense : 391 ≤ G.edgeCount)
    (cash : G.edgeCount ≤ 41 + G.edgeCountIn (exterior T).toList +
      ∑ z ∈ exterior T, (support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)
    (S : Finset (Fin n)) (keptExterior : S⊆exterior T) (large : 25≤S.card)
    (payLoss : G.edgeCountIn (exterior T).toList≤G.edgeCountIn S.toList+loss S.card)
    (bip : (relation (inducedExterior G S)).Bipartite) : False := by
  classical
  let W := exterior T
  let e := G.edgeCountIn S.toList
  let v : ModeOf T 0 := ⟨eleven.symm,by rw [tri];decide⟩
  let H := marks v
  let fee (z : Fin n) := (support v z).length
  have stock : W.card = 33 := width
  have ⟨few,low⟩ := markBudget v width avoid dense cash
  have high := C13Order48TriangleElevenDense.sparse tri eleven width avoid dense cash
  have le : e≤G.edgeCountIn W.toList := by
    have apart : Disjoint S (W\S) := Finset.disjoint_left.mpr
      (fun _ hs hw=>(Finset.mem_sdiff.mp hw).2 hs)
    have split := (liveEdgeSplit%) G S (W\S) apart
    rw [Finset.union_sdiff_of_subset keptExterior] at split
    change G.edgeCountIn W.toList=
      e+G.edgeCountIn (W\S).toList+directed G S (W\S) at split
    omega
  have eHigh : e≤257 := le.trans high
  have eLow : 206≤e+loss S.card := low.trans payLoss
  have hSize : H.card≤6 := few
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G S bip
  have counted := (denseThirtyCross%) G apart cover qa qb
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover] at sizes
  have product : e≤A.card*B.card := by
    change G.edgeCountIn S.toList≤_
    rw [counted,directed_rows]
    have cap := Finset.sum_le_sum (s:=A) (fun z _ =>
      Finset.card_le_card (Finset.filter_subset (fun y=>G.adj z y=true) B))
    simpa [row] using cap
  let t := (B.card-5)/2
  let u := (A.card-5)/2
  let d := A.card*B.card-e
  have bSize : S.card-A.card = B.card := by omega
  have mFit : S.card≤33 := (Finset.card_le_card keptExterior).trans_eq width
  have mEq : 25+(S.card-25)=S.card := by omega
  have ⟨af,bf,ar,br,finish⟩ := numbers ⟨S.card-25,by omega⟩
    ⟨A.card,by omega⟩ ⟨e,by omega⟩
    (by change 206≤e+loss (25+(S.card-25)); rwa [mEq])
    (by change e≤A.card*(25+(S.card-25)-A.card); rwa [mEq,bSize])
  dsimp only at af bf ar br finish
  rw [mEq,bSize] at af ar br finish
  change 5+2*t≤B.card at af
  change 5+2*u≤A.card at bf
  change 6≤A.card-d/(t+1) at ar
  change 6≤B.card-d/(u+1) at br
  change 41+e+loss S.card+66+2*(d/(t+1)+d/(u+1)+(33-S.card))+12≤390 at finish
  have dA : totalDefect G A B=d := by unfold totalDefect;rw [←counted]
  have dB : totalDefect G B A=d := by
    rw [totalDefect,symmetric G B A,←counted,Nat.mul_comm B.card]
  let U := kept G A B t
  let V := kept G B A u
  have uStock := C13SixGoodCut.size G A B t
  have vStock := C13SixGoodCut.size G B A u
  rw [dA] at uStock
  rw [dB] at vStock
  change A.card-d/(t+1)≤U.card at uStock
  change B.card-d/(u+1)≤V.card at vStock
  have uSub : U⊆A := Finset.filter_subset _ _
  have vSub : V⊆B := Finset.filter_subset _ _
  have apartUV := apart.mono uSub vSub
  let C := U∪V
  let R := W\C
  have part : C⊆S := cover ▸ Finset.union_subset_union uSub vSub
  have inside : C⊆W := part.trans keptExterior
  have cSize : C.card=U.card+V.card := Finset.card_union_of_disjoint apartUV
  have rSize : R.card=W.card-C.card := Finset.card_sdiff_of_subset inside
  have cFit : C.card≤W.card := Finset.card_le_card inside
  have partition : U.card+V.card+R.card=33 := by omega
  have dirty : R.card≤d/(t+1)+d/(u+1)+(33-S.card) := by omega
  have rows : A∪B⊆exterior T := cover.symm ▸ keptExterior
  have reverse : B∪A⊆exterior T := Finset.union_comm A B ▸ rows
  have aFee := C13Order48TriangleElevenShore.fee v avoid apart rows t (ar.trans uStock) af
  have bFee := C13Order48TriangleElevenShore.fee v avoid apart.symm reverse u (br.trans vStock) bf
  have cFee := Finset.sum_union (f:=fee) apartUV
  change (∑ z∈C,fee z)=(∑ z∈U,fee z)+(∑ z∈V,fee z) at cFee
  have charge (z : Fin n) (hz : z∈R) : fee z≤4+(if z∈H then 2 else 0) := by
    have hzW := Finset.sdiff_subset hz
    by_cases hm : z∈H
    · have bound : fee z≤6 := C13Order43MotifPaid.row_le v hzW avoid
      simpa [hm] using bound
    · have low : ¬5≤fee z := fun h=>hm (Finset.mem_filter.mpr ⟨hzW,h⟩)
      simp only [hm,ite_false,Nat.add_zero]
      omega
  have rFee := Finset.sum_le_sum charge
  have marked : (R.filter (·∈H)).card≤H.card :=
    Finset.card_le_card (fun _ h=>(Finset.mem_filter.mp h).2)
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.sum_const,Nat.nsmul_eq_mul] at rFee
  have cR : Disjoint C R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have whole := Finset.sum_union (f:=fee) cR
  rw [Finset.union_sdiff_of_subset inside] at whole
  change (∑ z∈U,fee z)≤2*U.card at aFee
  change (∑ z∈V,fee z)≤2*V.card at bFee
  change G.edgeCount≤41+G.edgeCountIn W.toList+(∑ z∈W,fee z) at cash
  change G.edgeCountIn W.toList≤e+loss S.card at payLoss
  clear * - dense cash payLoss aFee bFee cFee rFee whole partition dirty finish marked hSize
  omega

theorem excludes {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a = 0)
    (eleven : T.route.length = 11) (width : (exterior T).card = 33)
    (avoid : ¬G.ContainsCycle 13) (dense : 391 ≤ G.edgeCount)
    (cash : G.edgeCount ≤ 41 + G.edgeCountIn (exterior T).toList +
      ∑ z ∈ exterior T, (support (⟨eleven.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)
    (bip : (relation (inducedExterior G (exterior T))).Bipartite) : False :=
  excludes_large_part tri eleven width avoid dense cash (exterior T) (Finset.Subset.rfl)
    (by omega) (Nat.le_add_right _ _) bip

#print axioms excludes
end Erdos556External.C13Order48TriangleElevenBipartite
