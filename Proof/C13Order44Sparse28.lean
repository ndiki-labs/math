module
public meta import Lean.PrivateName
import all C13Order43ExteriorLedger

/-! Christian Hissibini, private. Use the exterior ledger at order 44 when the six-contact rows have no edges to each other and meet only rows of fee at most three. -/
namespace Erdos556External.C13Order44Sparse28

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount row_le no_exterior_path)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768


macro "priorSparse%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43ExteriorLedger name.getId))

private theorem table : ∀ h b : Fin 29,h.val+b.val≤28 →
    49+min 183 (C13SmallCliqueExteriorCaps.cap (28-h.val)+h.val*b.val)+140+h.val <377+2*b.val := by
  decide +kernel

private theorem few_high_count (base : Nat) (cap : base≤49) (h b : Fin 29) (share : h.val+b.val≤28) :
    base+min 183 (C13SmallCliqueExteriorCaps.cap (28-h.val)+h.val*b.val)+140+h.val <377+2*b.val := by
  have number := table h b share
  omega

theorem sparse_high {n : Nat} {G : Graph n} {base : Nat} (T : Triangular G) {m : Fin 6} (h : ModeOf T m)
    (window : C13Order43MotifModel.Window m 10 6 4) (mode : m=1 ∨ m=2)
    (q : Fin 12) (length : q.val+11=T.route.length) (fixedFee : fixed T.a q≤base) (baseCap : base≤49)
    (width : (exterior T).card=28) (avoid : ¬G.ContainsCycle 13)
    (dense : 377≤G.edgeCount) (sparse : G.edgeCountIn (exterior T).toList≤183) : False := by
  classical
  let W := exterior T
  let f (z : Fin n) := (support h z).length
  let M := W.filter (fun z=>6≤f z)
  let L := W.filter (fun z=>f z≤3)
  let R := W\M
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆R := by
    intro z hz
    obtain ⟨inW,little⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨inW,fun hm=>by have := (Finset.mem_filter.mp hm).2;omega⟩
  have apart : Disjoint M R := Finset.disjoint_left.mpr (fun _ hM hR=>(Finset.mem_sdiff.mp hR).2 hM)
  have whole : M∪R=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint apart
  rw [whole,width] at sizes
  have noBig (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈W) (large : 4≤f y) :
      ¬(relation G).Adj x y := by
    intro xy
    exact no_exterior_path h window (mSub hx) hy avoid (Finset.mem_filter.mp hx).2 large
      ((priorSparse% Erdos556External.C13Order43ExteriorLedger.edgePath) (mSub hx) hy xy) (by decide)
  have zero (x : Fin n) (hx : x∈M) : (row G M x).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨yM,adj⟩ := Finset.mem_filter.mp hy
    have yFee : 6≤f y := (Finset.mem_filter.mp yM).2
    exact noBig x hx y (mSub yM) (by omega) adj
  have zeroSum : directed G M M=0 := by
    rw [directed_rows]
    exact Finset.sum_eq_zero zero
  rw [diagonal] at zeroSum
  have cut : directed G M R≤M.card*L.card := by
    rw [directed_rows]
    have each (x : Fin n) (hx : x∈M) : (row G R x).card≤L.card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨yR,xy⟩ := Finset.mem_filter.mp hy
      have yW := (Finset.mem_sdiff.mp yR).1
      apply Finset.mem_filter.mpr
      refine ⟨yW,?_⟩
      by_contra! large
      exact noBig x hx y yW large xy
    have count := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at count
  have split := (liveEdgeSplit%) G M R apart
  rw [whole,show G.edgeCountIn M.toList=0 by omega,Nat.zero_add] at split
  have rest := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  change G.edgeCountIn W.toList≤183 at sparse
  have exteriorCap : G.edgeCountIn W.toList≤ min 183 (C13SmallCliqueExteriorCaps.cap (28-M.card)+M.card*L.card) := by
    apply le_min sparse
    rw [show 28-M.card=R.card by omega]
    omega
  have mMax : C13Order43MotifModel.cap m=6 := mode.elim (fun eq=>eq.symm ▸ (by decide : C13Order43MotifModel.cap 1=6))
    (fun eq=>eq.symm ▸ (by decide : C13Order43MotifModel.cap 2=6))
  have pay (z : Fin n) (hz : z∈W) : f z+(if z∈L then 2 else 0)≤5+(if z∈M then 1 else 0) := by
    by_cases high : z∈M
    · have away : z∉L := fun atL=>Finset.disjoint_left.mp apart high (lSub atL)
      have top := row_le h hz avoid
      rw [mMax] at top
      simpa [high,away,f] using top
    by_cases low : z∈L
    · have fee : f z≤3 := (Finset.mem_filter.mp low).2
      simp [high,low]
      omega
    have fee : f z≤5 := by by_contra! big; exact high (Finset.mem_filter.mpr ⟨hz,big⟩)
    simpa [high,low] using fee
  have sum := Finset.sum_le_sum pay
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at sum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have eqL : W.filter (·∈L)=L := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨Finset.sdiff_subset (lSub hz),hz⟩⟩
  have eqM : W.filter (·∈M)=M := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨mSub hz,hz⟩⟩
  rw [eqL,eqM] at sum
  have cards := Finset.card_le_card lSub
  have count := few_high_count base baseCap ⟨M.card,by omega⟩ ⟨L.card,by omega⟩ (by
    change M.card+L.card≤28
    omega)
  change base+min 183 (C13SmallCliqueExteriorCaps.cap (28-M.card)+M.card*L.card)+140+M.card<377+2*L.card at count
  have main := (priorSparse% Erdos556External.C13Order43ExteriorLedger.exterior_pay) T q length avoid h
  change G.edgeCount≤fixed T.a q+G.edgeCountIn W.toList+(∑ z∈W,(support h z).length) at main
  change (∑ z∈W,(support h z).length)+L.card*2≤W.card*5+M.card at sum
  rw [show W.card=28 from width] at sum
  omega

#print axioms sparse_high
end Erdos556External.C13Order44Sparse28
