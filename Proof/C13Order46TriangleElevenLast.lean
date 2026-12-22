module
import all C13Order46TriangleElevenChordIncidence
import all C13Order46TriangleElevenDense

/-! Christian Hissibini, private. Pay the two high contact levels for
the last order-46 triangle. This keeps the true exterior of the block. -/
namespace Erdos556External.C13Order46TriangleElevenLast

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (present)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13Order46TriangleElevenChordIncidence (high forbiddenFour)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13SmallCliqueExteriorCaps (cap paid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def ceiling (h z : Nat) : Nat :=
  let s := 31-h
  min 226 (min (cap s+3*h/2+min (h*s) (h+2*s)) (cap (31-z)+(31-z)+z/2))

private theorem numeric : ∀ h z : Fin 32,z.val≤h.val→
    48+ceiling h.val z.val+93+h.val+2*z.val<386 := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (presentChord : present T≠∅) (skips : ∀ P : C13Order45MaxChord.Pick T,3≤C13Order45MaxChord.skip P.code) :
    False := by
  classical
  rcases C13Order45MaxChord.recruit T with empty|hit
  · exact presentChord empty
  obtain ⟨P⟩ := hit
  have large := skips P
  have small := C13Order45MaxChord.small P
  rw [show threshold T.a=9 by rw [tri];decide] at small
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := high v
  let Z := W.filter (fun z=>5≤f z)
  let L := W\H
  let R := W\Z
  have wSize : W.card=31 := width
  have hSub : H⊆W := Finset.filter_subset _ _
  have zSub : Z⊆W := Finset.filter_subset _ _
  have zH : Z⊆H := by
    intro z hz
    obtain ⟨atW,big⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨atW,Nat.le_trans (by decide : 4≤5) big⟩
  have lSize : L.card=31-H.card := by
    rw [show L.card=W.card-H.card from Finset.card_sdiff_of_subset hSub,wSize]
  have rSize : R.card=31-Z.card := by
    rw [show R.card=W.card-Z.card from Finset.card_sdiff_of_subset zSub,wSize]
  have disH : Disjoint H L := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have disZ : Disjoint Z R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have coverH : H∪L=W := Finset.union_sdiff_of_subset hSub
  have coverZ : Z∪R=W := Finset.union_sdiff_of_subset zSub
  have freeH : C13SmallCliqueMarkedPathBound.Free G H 4 := by
    rintro x y ⟨Q⟩
    exact forbiddenFour v P large small avoid (head_mem Q) (tail_mem Q)
      ⟨Q.path,fun i=>hSub (Q.contained i)⟩ (Q.contained 2)
  have hPaid := C13SmallCliqueMarkedPathBound.paid G H (by decide : 1≤4) freeH
  have cutH := C13Order46TriangleElevenChordIncidence.cut v P large small avoid H L disH
    (fun _ h=>h) Finset.sdiff_subset
  have capH := Finset.sum_le_sum (s:=H) (fun x _=>Finset.card_le_card
    (Finset.filter_subset (fun y=>G.adj x y=true) L))
  have product : directed G H L≤H.card*L.card := by
    rw [directed_rows]
    simpa [row] using capH
  have leftH := paid G L (by omega) avoid
  have hSplit := (liveEdgeSplit%) G H L disH
  rw [coverH] at hSplit
  have hCombine : G.edgeCountIn W.toList≤cap (31-H.card)+3*H.card/2+
      min (H.card*(31-H.card)) (H.card+2*(31-H.card)) := by
    rw [←lSize,hSplit]
    have within : G.edgeCountIn H.toList≤3*H.card/2 := by omega
    exact (Nat.add_le_add (Nat.add_le_add within leftH) (le_min product cutH)).trans_eq (by ac_rfl)
  have once (z : Fin n) (hz : z∈W) : (row G Z z).card≤1 :=
    (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.once_by_two) T v avoid z hz
  have zCount (S : Finset (Fin n)) (sub : S⊆W) : directed G S Z≤S.card := by
    rw [directed_rows]
    have total := Finset.sum_le_sum (s:=S) (fun z hz=>once z (sub hz))
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  have edgesZ := zCount Z zSub
  rw [diagonal] at edgesZ
  have edgesR := zCount R Finset.sdiff_subset
  rw [symmetric G R Z] at edgesR
  have right := paid G R (by omega) avoid
  have zSplit := (liveEdgeSplit%) G Z R disZ
  rw [coverZ] at zSplit
  have zCombine : G.edgeCountIn W.toList≤cap (31-Z.card)+(31-Z.card)+Z.card/2 := by
    rw [←rSize,zSplit]
    have inside : G.edgeCountIn Z.toList≤Z.card/2 := by omega
    exact (Nat.add_le_add (Nat.add_le_add inside right) edgesR).trans_eq (by ac_rfl)
  have sparse := C13Order46TriangleElevenDense.sparse T tri length width avoid dense
  have bill : G.edgeCountIn W.toList≤ceiling H.card Z.card := le_min sparse (le_min hCombine zCombine)
  have tally (z : Fin n) (hz : z∈W) : f z≤3+(if z∈H then 1 else 0)+(if z∈Z then 2 else 0) := by
    by_cases hot : z∈Z
    · have top : f z≤6 := C13Order43MotifPaid.row_le v hz avoid
      simp [hot,zH hot]
      omega
    have cold : f z≤4 := by
      by_contra! too
      exact hot (Finset.mem_filter.mpr ⟨hz,too⟩)
    by_cases middle : z∈H
    · simpa [hot,middle] using cold
    have low : f z≤3 := by
      by_contra! too
      exact middle (Finset.mem_filter.mpr ⟨hz,too⟩)
    simpa [hot,middle] using low
  have paid := Finset.sum_le_sum tally
  have hEq : W.filter (·∈H)=H := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hSub h,h⟩⟩
  have zEq : W.filter (·∈Z)=Z := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨zSub h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,hEq,zEq,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.mul_one] at paid
  have ledger := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid v
  rw [show C13SmallCliqueDenseRows.fixed T.a 0=48 by rw [tri];decide] at ledger
  have hFit := Finset.card_le_card hSub
  have zFit := Finset.card_le_card zH
  have tested := numeric ⟨H.card,by omega⟩ ⟨Z.card,by omega⟩ zFit
  change 48+ceiling H.card Z.card+93+H.card+2*Z.card<386 at tested
  change G.edgeCount≤48+G.edgeCountIn W.toList+∑ z∈W,f z at ledger
  rw [wSize] at paid
  omega

#print axioms excludes
end Erdos556External.C13Order46TriangleElevenLast
