module
import all C13Order47LongLightCharge
import all C13Order48To49BoundaryContactPaths
import all C13LightThreeEdgeCut

/-! Spend the absence of a three-edge return in the actual exterior. -/
namespace Erdos556External.C13FourTerminalLight

open RamseyC12 C13PathsOnDisjointSets C12CliqueExteriorPaths
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order47LongLightCharge (high)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem paid {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=16 ∨ T.route.length=17) (crown : T.a=1)
    (avoid : ¬G.ContainsCycle 13) (width : (exterior T).card≤34) :
    let _W := exterior T
    let L := light T
    let H := high T
    let R := L \ H
    (∑ z∈L,((attachments G T.vertices z).card+(slots T.route z).card))≤5*L.card+H.card ∧
      G.edgeCountIn L.toList≤C13LightThreeEdgeCut.cap (clique T.a) H.card R.card := by
  classical
  intro W L H R
  let f (z : Fin n) := (C12CliqueExteriorPaths.attachments G T.vertices z).card+(slots T.route z).card
  have lSub : L⊆W := Finset.sdiff_subset
  have hSub : H⊆L := Finset.filter_subset _ _
  have sub := hSub.trans lSub
  have hFit : H.card≤34 := (Finset.card_le_card sub).trans width
  have apart : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have brief : T.route.length≤22 := (show T.route.length≤17 from length.elim
    (fun h=>h.trans_le (by decide)) (fun h=>h.le)).trans (by decide)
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
  have free (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 3 x y (↑(H∪R) : Set (Fin n))) := by
    rintro ⟨P⟩
    let Q : On (relation G) 3 x y (↑W : Set (Fin n)) :=
      ⟨P.path,fun i=>lSub (cover ▸ P.contained i)⟩
    rcases length with len16|len17
    · exact C13Order47LongContactPaths.noReturn T 1 len16 crown avoid (sub hx) (sub hy)
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 Q
    exact C13Order48To49BoundaryContactPaths.noReturn T 0 len17 crown avoid (sub hx) (sub hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 Q
  have cap := C13LightThreeEdgeCut.paid G H R apart hFit
    (k:=clique T.a) (fun S _=>C13Order45TuranReturn.inducedCap G S T.maximal) free
  rw [cover] at cap
  exact ⟨fees,cap⟩

#print axioms paid
end Erdos556External.C13FourTerminalLight
