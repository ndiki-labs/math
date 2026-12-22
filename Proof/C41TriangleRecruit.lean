module
import all Odd28TrianglePlan6
import all C41TriangleOutside

namespace Erdos556External.C41TriangleRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd28TrianglePlan6 (slot Recruit)
open scoped Classical
set_option autoImplicit false
universe u

theorem recruit {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : p+27≤2*δ) (width : 3≤q ∧ q≤6)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (noStandard : ¬Extends P)
    (score : Fin (q-2)→Nat) (roof : ∀ h,score h≤16)
    (covered : ∀ (h : Fin (q-2)) (U : Finset (Exterior P Q apart)),
      (∀ z∈U,∀ r,¬G.Adj (Q.vertex (slot h r)) z.val.val) → U.card+(q+6)≤score h) :
    Recruit G P Q apart := by
  classical
  intro source h used small
  let Z := Exterior P Q apart
  let raw : Finset Z := Finset.univ.filter (fun z=>G.Adj source.val z.val.val)
  have abundant := C41TriangleOutside.count G P Q apart minimum stock free noStandard source raw (fun z=>by simp [raw])
  let fresh := raw \ used
  have losses : raw.card≤fresh.card+used.card := by
    have eq := Finset.card_sdiff_add_card_inter raw used
    have diff := Finset.card_le_card (show raw∩used⊆used from Finset.inter_subset_right)
    change raw.card≤(raw \ used).card+used.card
    omega
  by_contra! noPair
  have misses := covered h fresh (fun z present r edge =>
    (Finset.mem_sdiff.mp present).2 (noPair z r (Finset.mem_filter.mp (Finset.mem_sdiff.mp present).1).2 edge))
  have bound := roof h
  have smallWidth := width.1
  have largeWidth := width.2
  omega

#print axioms recruit
end Erdos556External.C41TriangleRecruit
