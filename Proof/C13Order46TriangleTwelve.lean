module
import all C13Order45TriangleTwelveMotif
import all C13Order45Dense30
import all C13Order46TriangleTwelveShore
import all C13Order46TriangleTwelveIncidence

/-! Christian Hissibini, private. At order 46, the triangular return with
twelve edges is excluded by the shore contact bound or by counting the
real edges toward the high-contact rows. -/
namespace Erdos556External.C13Order46TriangleTwelve

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap paid)
open C13Order44DenseCut (DenseParts)
open C13SixGoodCut (kept)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem cleanStock {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {S : Finset (Fin n)} (sub : S⊆exterior T)
    (D : DenseParts G S) :
    (∑ z∈S,(support v z).length) ≤ 2*S.card+8+4*(D.A.card*D.B.card-G.edgeCountIn S.toList) := by
  classical
  let U := kept G D.A D.B 1
  let V := kept G D.B D.A 1
  let C := U∪V
  let R := S \ C
  let f (z : Fin n) := (support v z).length
  have uA : U⊆D.A := Finset.filter_subset _ _
  have vB : V⊆D.B := Finset.filter_subset _ _
  have cS : C⊆S := D.cover ▸ Finset.union_subset_union uA vB
  have split : C∪R=S := Finset.union_sdiff_of_subset cS
  have sep : Disjoint C R := Finset.disjoint_left.mpr (fun _ hc hr=>(Finset.mem_sdiff.mp hr).2 hc)
  have uv := D.apart.mono uA vB
  have fmax (z : Fin n) (hz : z∈S) : f z≤6 := C13Order43MotifPaid.row_le v (sub hz) avoid
  have shore {L : Finset (Fin n)} (inside : L⊆S) (few : (L.filter (fun z=>3≤f z)).card≤1) :
      (∑ z∈L,f z) ≤ 2*L.card+4 := by
    have fee (z : Fin n) (hz : z∈L) : f z≤2+(if 3≤f z then 4 else 0) := by
      by_cases hot : 3≤f z
      · simpa [hot] using fmax z (inside hz)
      simp only [hot,ite_false,Nat.add_zero]
      omega
    have sum := Finset.sum_le_sum fee
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul] at sum
    omega
  have u := shore (fun z hz=>cS (Finset.mem_union_left V hz))
    (C13Order46TriangleTwelveShore.atMostOne v avoid D.apart (D.cover.symm ▸ sub) D.cleanA D.balanceB)
  have vPaid := shore (fun z hz=>cS (Finset.mem_union_right U hz))
    (C13Order46TriangleTwelveShore.atMostOne v avoid D.apart.symm
      (by rw [Finset.union_comm,D.cover];exact sub) D.cleanB D.balanceA)
  have rest := Finset.sum_le_sum (s:=R) (fun z hz=>fmax z (Finset.sdiff_subset hz))
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at rest
  have cPay : (∑ z∈C,f z)≤2*C.card+8 := by
    rw [show C=U∪V from rfl,Finset.sum_union uv,Finset.card_union_of_disjoint uv]
    omega
  have sum := Finset.sum_union (f:=f) sep
  have sizes := Finset.card_union_of_disjoint sep
  rw [split] at sum sizes
  have dirt := C13Order44CleanFee.dirtyCap D
  change R.card≤2*((D.A.card*D.B.card-G.edgeCountIn S.toList)/2) at dirt
  change (∑ z∈S,f z)≤_
  omega

private def raw (h z : Nat) : Nat := 120+h+z

private theorem sparseNumber : ∀ h z : Fin 31, z.val≤h.val →
    48+min (min (cap (30-h.val)+h.val+2*(30-h.val)+raw h.val z.val)
      (211+raw h.val z.val)) (cap (30-z.val)+raw h.val z.val)<386 := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=12) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 1 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := W.filter (fun z=>5≤f z)
  let Z := W.filter (fun z=>6≤f z)
  let R := W \ H
  let S := W \ Z
  let U := S.filter (fun z=>(row G Z z).Nonempty)
  let e := G.edgeCountIn W.toList
  let fees := ∑ z∈W,f z
  have wSize : W.card=30 := width
  have hw : H⊆W := Finset.filter_subset _ _
  have zw : Z⊆W := Finset.filter_subset _ _
  have zh : Z⊆H := fun x hx => by
    have hxParts := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxParts.1, Nat.le_trans (by decide : 5 ≤ 6) hxParts.2⟩
  have zH := Finset.card_le_card zh
  have hW := Finset.card_le_card hw
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have zS : Disjoint Z S := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have coverR : H∪R=W := Finset.union_sdiff_of_subset hw
  have coverS : Z∪S=W := Finset.union_sdiff_of_subset zw
  have rSize : R.card=30-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hw,wSize]
  have sSize : S.card=30-Z.card := by rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zw,wSize]
  have uSub : U⊆W := (Finset.filter_subset _ _ : U⊆S).trans Finset.sdiff_subset
  have adjacent {x y : Fin n} (hx : x∈H) (hy : y∈H) : ¬(relation G).Adj x y :=
    C13Order45TriangleTwelveMotif.noEdge v avoid (hw hx) (hw hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have pair {z x y : Fin n} (hz : z∈W) (hx : x∈Z) (hy : y∈H)
      (zx : (relation G).Adj z x) (zy : (relation G).Adj z y) : x=y := by
    by_contra different
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (zw hx) hz (hw hy) different ((relation G).symmetric zx) zy
    exact C13Order45TriangleTwelveMotif.noTwo v avoid (zw hx) (hw hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  have independent (A : Finset (Fin n)) (sub : A⊆H) : G.edgeCountIn A.toList=0 := by
    have zero : directed G A A=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      exact ite_eq_right (adjacent (sub hx) (sub hy))
    rw [diagonal] at zero
    omega
  have live (z : Fin n) (hz : z∈W) : (row G Z z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xZ,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yZ,zy⟩ := Finset.mem_filter.mp hy
    exact pair hz xZ (zh yZ) zx zy
  have edgeR : directed G H R≤H.card+2*R.card :=
    C13Order46TriangleTwelveIncidence.edges_le v avoid
  have edgeS : directed G Z S≤U.card := by
    rw [symmetric G Z S,directed_rows]
    have each (z : Fin n) (hz : z∈S) : (row G Z z).card ≤ (if z∈U then 1 else 0) := by
      by_cases yes : z∈U
      · simpa [yes] using live z (Finset.sdiff_subset hz)
      simp [yes]
      by_contra! more
      exact yes (Finset.mem_filter.mpr ⟨hz,more⟩)
    have sum := Finset.sum_le_sum each
    have eq : S.filter (·∈U)=U := by
      ext z
      exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hz⟩⟩
    rwa [←Finset.sum_filter,eq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have smaller (z : Fin n) (hz : z∈U) : f z≤3 := by
    obtain ⟨atS,⟨x,near⟩⟩ := Finset.mem_filter.mp hz
    obtain ⟨xZ,zx⟩ := Finset.mem_filter.mp near
    by_contra! many
    exact C13Order45TriangleTwelveMotif.noEdgeWithFour v avoid (zw xZ) (Finset.sdiff_subset atS)
      (Finset.mem_filter.mp xZ).2 many ((relation G).symmetric zx)
  have tariff (z : Fin n) (hz : z∈W) :
      f z+(if z∈U then 1 else 0)≤4+(if z∈H then 1 else 0)+(if z∈Z then 1 else 0) := by
    by_cases atU : z∈U
    · have low := smaller z atU
      have notH : z∉H := fun mem=>by have := (Finset.mem_filter.mp mem).2;omega
      have notZ : z∉Z := fun mem=>notH (zh mem)
      simp [atU,notH,notZ]
      omega
    by_cases atZ : z∈Z
    · have top : f z≤6 := C13Order43MotifPaid.row_le v hz avoid
      simpa [atU,atZ,zh atZ] using top
    by_cases atH : z∈H
    · simp [atU,atZ,atH]
      by_contra! high
      exact atZ (Finset.mem_filter.mpr ⟨hz,high⟩)
    simp [atU,atZ,atH]
    by_contra! high
    exact atH (Finset.mem_filter.mpr ⟨hz,high⟩)
  have feeSum := Finset.sum_le_sum tariff
  have filt {A : Finset (Fin n)} (sub : A⊆W) : W.filter (·∈A)=A := by
    ext x
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,filt uSub,filt hw,filt zw,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.mul_one] at feeSum
  rw [Nat.mul_comm W.card 4] at feeSum
  change fees+U.card≤4*W.card+H.card+Z.card at feeSum
  rw [wSize] at feeSum
  have loose : fees≤raw H.card Z.card := by unfold raw;omega
  have ledgerR := (liveEdgeSplit%) G H R hR
  rw [coverR,independent H (fun _ h=>h),Nat.zero_add] at ledgerR
  have rBound := paid G R (by omega) avoid
  have capE : e≤cap (30-H.card)+H.card+2*(30-H.card) := by
    change G.edgeCountIn W.toList≤_
    rw [←rSize,ledgerR]
    omega
  have ledgerS := (liveEdgeSplit%) G Z S zS
  rw [coverS,independent Z zh,Nat.zero_add] at ledgerS
  have outer := paid G S (by omega) avoid
  rw [sSize] at outer
  have joint : e+fees≤cap (30-Z.card)+raw H.card Z.card := by
    unfold raw
    change e=G.edgeCountIn S.toList+directed G Z S at ledgerS
    omega
  have main := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 1 length.symm avoid v
  rw [show fixed T.a 1=48 by rw [tri];decide] at main
  change G.edgeCount≤48+e+fees at main
  let h : Fin 31 := ⟨H.card,by omega⟩
  let z : Fin 31 := ⟨Z.card,by omega⟩
  by_cases high : 212≤e
  · have noSix : ¬∃ f : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true := by
      rintro ⟨F,edges⟩
      let lift : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      have noFour := T.maximal
      rw [show clique T.a=3 by rw [tri];decide] at noFour
      exact noFour ⟨lift.trans F,fun i j ne=>edges _ _ (fun eq=>ne (lift.injective eq))⟩
    obtain ⟨D⟩ := C13Order45Dense30.recruit G W width avoid noSix high
    have pays := cleanStock v avoid (Finset.Subset.refl W) D
    change fees≤2*W.card+8+4*(D.A.card*D.B.card-e) at pays
    rw [wSize] at pays
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at sizes
    have check : ∀ x : Fin 31,x.val*(30-x.val)≤225 := by decide +kernel
    have limit := check ⟨D.A.card,by omega⟩
    change D.A.card*(30-D.A.card)≤225 at limit
    rw [show 30-D.A.card=D.B.card by omega] at limit
    have dp := D.product
    change e≤D.A.card*D.B.card at dp
    omega
  have bad := sparseNumber h z zH
  change 48+min (min (cap (30-H.card)+H.card+2*(30-H.card)+raw H.card Z.card)
    (211+raw H.card Z.card)) (cap (30-Z.card)+raw H.card Z.card)<386 at bad
  omega

#print axioms excludes
end Erdos556External.C13Order46TriangleTwelve
