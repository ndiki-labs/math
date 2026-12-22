module
import all C13Order48To49BoundaryContactPaths
import all C13Order47LongLightCharge
import all C13Order45CutBound
import all C13ExteriorFourPathBound

/-! Christian Hissibini, private. Turn the prescribed exterior-return
exclusion into bounds on both the light induced graph and the whole exterior. -/
namespace Erdos556External.C13Order48To49BoundaryLightCharge

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueExteriorCaps (cap paid)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13Order48To49BoundaryContactPaths (len crown ret)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

open C13Order47LongLightCharge (high)

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 3)
    (length : T.route.length=len mode) (tag : T.a=crown mode) (avoid : ¬G.ContainsCycle 13)
    (width : (exterior T).card≤34) :
    let W := exterior T
    let L := light T
    let H := high T
    let R := L \ H
    (∑ z∈L,((C12CliqueExteriorPaths.attachments G T.vertices z).card+(slots T.route z).card))≤
      5*L.card+H.card ∧
      G.edgeCountIn L.toList≤(ret mode-1)*H.card/2+
        (if ret mode=2 then min (H.card*R.card) R.card else H.card*R.card)+
        SimpleGraph.turanNumber R.card (clique T.a) ∧
      (ret mode=2→G.edgeCountIn W.toList≤cap (W.card-H.card)+(W.card-H.card)+H.card/2) ∧
      (ret mode=4→G.edgeCountIn W.toList≤cap (W.card-H.card)+3*H.card/2+H.card+2*(W.card-H.card)) := by
  classical
  intro W L H R
  let f (z : Fin n) := (C12CliqueExteriorPaths.attachments G T.vertices z).card+(slots T.route z).card
  have lSub : L⊆W := Finset.sdiff_subset
  have hSub : H⊆L := Finset.filter_subset _ _
  have sub := hSub.trans lSub
  have apart : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have brief : T.route.length≤22 := length.trans_le
    ((by decide +kernel : ∀ m : Fin 3,len m≤22) mode)
  have bound (z : Fin n) (hz : z∈L) : f z≤5+(if z∈H then 1 else 0) := by
    have out : z∈W := lSub hz
    have one : (C12CliqueExteriorPaths.attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨out,many⟩)
    have anySlot := C13SmallCliqueRowBounds.any T brief out
    have fmax : f z≤6 := by
      by_cases pos : 0<(C12CliqueExteriorPaths.attachments G T.vertices z).card
      · have attachSlot := C13SmallCliqueRowBounds.attached_row T brief out pos
        unfold f
        omega
      unfold f
      omega
    by_cases rich : z∈H
    · simpa only [rich,ite_true] using fmax
    have slotSmall : (slots T.route z).card≤4 := by
      by_contra! five
      exact rich (Finset.mem_filter.mpr ⟨hz,five⟩)
    simp only [rich,ite_false,Nat.add_zero,f]
    omega
  have fees := Finset.sum_le_sum bound
  have filterEq : L.filter (·∈H)=H := by
    ext z
    exact ⟨fun m=>(Finset.mem_filter.mp m).2,fun m=>Finset.mem_filter.mpr ⟨hSub m,m⟩⟩
  have feeTotal : (∑ i∈L, (5+(if i∈H then 1 else 0)))=5*L.card+H.card := by
    rw [Finset.sum_add_distrib,←Finset.sum_filter,filterEq,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm L.card 5]
  rw [feeTotal] at fees
  have free : C13SmallCliqueMarkedPathBound.Free G H (ret mode) := by
    rintro x y ⟨P⟩
    have hx : x∈H := head_mem P
    have hy : y∈H := tail_mem P
    exact C13Order48To49BoundaryContactPaths.noReturn T mode length tag avoid (sub hx) (sub hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      ⟨P.path,fun k=>sub (P.contained k)⟩
  have qPos : 1≤ret mode := (by decide : ∀ m : Fin 3,1≤ret m) mode
  have hBound := C13SmallCliqueMarkedPathBound.paid G H qPos free
  have live (q : ret mode=2) (z : Fin n) (hz : z∈W) : (row G H z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (sub xH) hz (sub yH) ne ((relation G).symmetric zx) zy
    exact C13Order48To49BoundaryContactPaths.noReturn T mode length tag avoid (sub xH) (sub yH)
      (Finset.mem_filter.mp xH).2 (Finset.mem_filter.mp yH).2 (q.symm ▸ P)
  refine ⟨fees,?_,?_⟩
  · have split := (liveEdgeSplit%) G H R apart
    rw [cover] at split
    rw [split]
    have rBound := C13Order45TuranReturn.inducedCap (r:=clique T.a) G R T.maximal
    have cross : directed G H R≤H.card*R.card := by
      rw [directed_rows]
      have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have sum := Finset.sum_le_sum each
      rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
    have paidCut : directed G H R≤(if ret mode=2 then min (H.card*R.card) R.card else H.card*R.card) := by
      split
      · rename_i two
        apply le_min cross
        rw [symmetric G H R,directed_rows]
        have tally := Finset.sum_le_sum (s:=R)
          (fun z hz=>live two z (lSub (Finset.sdiff_subset hz)))
        rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at tally
      exact cross
    omega
  let S := W \ H
  have hs : Disjoint H S := Finset.disjoint_left.mpr (fun _ h s=>(Finset.mem_sdiff.mp s).2 h)
  have full : H∪S=W := Finset.union_sdiff_of_subset sub
  have sSize : S.card=W.card-H.card := Finset.card_sdiff_of_subset sub
  have sizeS := Finset.card_le_card (Finset.sdiff_subset : S⊆W)
  have sizeW : W.card≤34 := width
  have sBound := C13SmallCliqueExteriorCaps.paid G S (by omega) avoid
  have split := (liveEdgeSplit%) G H S hs
  rw [full] at split
  constructor
  · intro q
    have left := Finset.sum_le_sum (s:=H) (fun z hz=>live q z (sub hz))
    have right := Finset.sum_le_sum (s:=S) (fun z hz=>live q z (Finset.sdiff_subset hz))
    rw [←directed_rows,diagonal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at left
    rw [←directed_rows,symmetric G S H,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at right
    rw [←sSize,split]
    omega
  intro q
  have forbidden (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 4 x y (↑(H∪S) : Set (Fin n))) := by
    rintro ⟨P⟩
    rw [full,←q] at P
    exact C13Order48To49BoundaryContactPaths.noReturn T mode length tag avoid (sub hx) (sub hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  have cutBound := (C13ExteriorFourPathBound.cuts G H S hs forbidden).2
  rw [q] at hBound
  rw [←sSize,split]
  omega

#print axioms paid
end Erdos556External.C13Order48To49BoundaryLightCharge
