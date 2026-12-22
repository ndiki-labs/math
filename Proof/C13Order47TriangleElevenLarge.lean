module
import all C13Order46TriangleElevenChordIncidence
import all C13Order47TriangleElevenDense
import all C13Order47TriangleElevenCore
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Pay the two high contact levels for
the last order-46 triangle. This keeps the true exterior of the block. -/
namespace Erdos556External.C13Order47TriangleElevenLarge

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (present pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open C13Order46TriangleElevenChordIncidence (high forbiddenFour)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13SmallCliqueExteriorCaps (cap paid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem ledger {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0) :
    G.edgeCount=G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList+
      G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,(support v z).length) := by
  classical
  let K := pathSet T∪cliqueSet T.vertices
  let W := exterior T
  have complement : W=Kᶜ := by
    unfold W C13SmallCliquePhysicalCut.exterior K
    rw [Finset.union_comm]
    rfl
  have apart : Disjoint K W := Finset.disjoint_left.mpr
    (fun _ a b=>(Finset.mem_compl.mp (complement ▸ b)) a)
  have cover : K∪W=Finset.univ := by rw [complement,Finset.union_compl]
  have count := (liveEdgeSplit%) G W K apart.symm
  change G.edgeCountIn (W∪K).toList=G.edgeCountIn W.toList+G.edgeCountIn K.toList+directed G W K at count
  rw [Finset.union_comm W K,cover] at count
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    apply G.edgeCountIn_perm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
      (fun i=>by simp)
  have contacts : directed G W K=(∑ z∈W,(support v z).length) := by
    rw [directed_rows]
    apply Finset.sum_congr rfl
    intro z hz
    rw [contactCount]
    simp only [K,Finset.union_comm]
  rw [all,contacts] at count
  change G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn W.toList+(∑ z∈W,(support v z).length)
  rw [Nat.add_comm (G.edgeCountIn K.toList) (G.edgeCountIn W.toList)]
  exact count

private def ceiling (h z : Nat) : Nat :=
  let s := 32-h
  min 241 (min (cap s+3*h/2+min (h*s) (h+2*s)) (cap (32-z)+(32-z)+z/2))

private theorem numeric : ∀ h z : Fin 33,z.val≤h.val→
    41+ceiling h.val z.val+96+h.val+2*z.val<389 := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (core : G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤41)
    (P : C13Order45MaxChord.Pick T) (large : 3≤C13Order45MaxChord.skip P.code) :
    False := by
  classical
  have small := C13Order45MaxChord.small P
  rw [show threshold T.a=9 by rw [tri];decide] at small
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := high v
  let Z := W.filter (fun z=>5≤f z)
  let L := W\H
  let R := W\Z
  have wSize : W.card=32 := width
  have hSub : H⊆W := Finset.filter_subset _ _
  have zSub : Z⊆W := Finset.filter_subset _ _
  have zH : Z⊆H := by
    intro z hz
    obtain ⟨atW,big⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨atW,Nat.le_trans (by decide : 4≤5) big⟩
  have lSize : L.card=32-H.card := by
    rw [show L.card=W.card-H.card from Finset.card_sdiff_of_subset hSub,wSize]
  have rSize : R.card=32-Z.card := by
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
  have hCombine : G.edgeCountIn W.toList≤cap (32-H.card)+3*H.card/2+
      min (H.card*(32-H.card)) (H.card+2*(32-H.card)) := by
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
  have zCombine : G.edgeCountIn W.toList≤cap (32-Z.card)+(32-Z.card)+Z.card/2 := by
    rw [←rSize,zSplit]
    have inside : G.edgeCountIn Z.toList≤Z.card/2 := by omega
    exact (Nat.add_le_add (Nat.add_le_add inside right) edgesR).trans_eq (by ac_rfl)
  have tallyAll := ledger v
  have cash : G.edgeCount≤41+G.edgeCountIn W.toList+(∑ z∈W,f z) := by
    change G.edgeCount=G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList+
      G.edgeCountIn W.toList+(∑ z∈W,f z) at tallyAll
    omega
  have sparse := C13Order47TriangleElevenDense.sparse tri length width avoid dense cash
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
  have hFit := Finset.card_le_card hSub
  have zFit := Finset.card_le_card zH
  have tested := numeric ⟨H.card,by omega⟩ ⟨Z.card,by omega⟩ zFit
  change 41+ceiling H.card Z.card+96+H.card+2*Z.card<389 at tested
  rw [wSize] at paid
  omega

#print axioms excludes
end Erdos556External.C13Order47TriangleElevenLarge
