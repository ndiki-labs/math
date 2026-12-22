module
import all C13Order47LongLightCharge

/-! A forbidden two-edge return between five-contact vertices also
bounds the cut to the remaining light vertices, row by row. -/
namespace Erdos556External.C13FiveShortenLight

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13Order47LongLightCharge (high)
open C13Order47LongContactPaths (len crown ret)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (mode : Fin 5)
    (length : T.route.length=len mode) (tag : T.a=crown mode)
    (two : ret mode=2) (avoid : ¬G.ContainsCycle 13) (width : (exterior T).card≤34) :
    let W := exterior T
    let L := light T
    let H := high T
    let R := L\H
    (∑ z∈L,((attachments G T.vertices z).card+(slots T.route z).card))≤5*L.card+H.card ∧
    G.edgeCountIn L.toList≤H.card/2+min (H.card*R.card) R.card+
      SimpleGraph.turanNumber R.card (clique T.a) ∧
    G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (W.card-H.card)+(W.card-H.card)+H.card/2 := by
  classical
  intro W L H R
  obtain ⟨fees,_,whole,_⟩ := C13Order47LongLightCharge.paid T mode length tag avoid width
  have hSub : H⊆L := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have inside := hSub.trans lSub
  have apart : Disjoint H R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have fits (z : Fin n) (hz : z∈W) : (row G H z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xh,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yh,zy⟩ := Finset.mem_filter.mp hy
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (inside xh) hz (inside yh) ne ((relation G).symmetric zx) zy
    exact C13Order47LongContactPaths.noReturn T mode length tag avoid (inside xh) (inside yh)
      (Finset.mem_filter.mp xh).2 (Finset.mem_filter.mp yh).2 (two.symm ▸ P)
  have left := Finset.sum_le_sum (s:=H) (fun z hz=>fits z (inside hz))
  have right := Finset.sum_le_sum (s:=R) (fun z hz=>fits z (lSub (Finset.sdiff_subset hz)))
  rw [←directed_rows,diagonal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at left
  rw [←directed_rows,symmetric G R H,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at right
  have product : directed G H R≤H.card*R.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have tally := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at tally
  have cut := le_min product right
  have tail := C13Order45TuranReturn.inducedCap (r:=clique T.a) G R T.maximal
  have split := (liveEdgeSplit%) G H R apart
  rw [cover] at split
  refine ⟨fees,?_,whole two⟩
  omega

#print axioms paid
end Erdos556External.C13FiveShortenLight
