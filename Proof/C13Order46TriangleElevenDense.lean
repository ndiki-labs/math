module
import all C13Order45TriangleElevenShore
import all C13Order46Dense31
import all C13Order43ExteriorLedger

/-! Christian Hissibini, private. In the 31-vertex exterior,
the dense bipartite case is excluded by the real same-shore paths
and the small number of rows with more than four contacts. -/
namespace Erdos556External.C13Order46TriangleElevenDense

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueExteriorCaps (cap paid)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SmallCliqueDenseRows (fixed)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13Order44DenseCut (DenseParts)
open C13SixGoodCut (kept)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem cleanStock {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (avoid : ¬G.ContainsCycle 13) {S : Finset (Fin n)} (sub : S⊆exterior T)
    (D : DenseParts G S) :
    (∑ z∈S,(support v z).length) ≤ 2*S.card+8+2*(D.A.card*D.B.card-G.edgeCountIn S.toList)
      +2*(S.filter (fun z=>5≤(support v z).length)).card := by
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
    (C13Order45TriangleElevenShore.atMostOne v avoid D.apart (D.cover.symm ▸ sub) D.cleanA D.balanceB)
  have vPaid := shore (fun z hz=>cS (Finset.mem_union_right U hz))
    (C13Order45TriangleElevenShore.atMostOne v avoid D.apart.symm
      (by rw [Finset.union_comm,D.cover];exact sub) D.cleanB D.balanceA)
  let high := S.filter (fun z=>5≤f z)
  let rich := R.filter (fun z=>5≤f z)
  have stockLimit : rich.card≤high.card := Finset.card_le_card
    (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have remainder (z : Fin n) (hz : z∈R) :
      f z≤4+(if 5≤f z then 2 else 0) := by
    by_cases richRow : 5≤f z
    · simpa [richRow] using fmax z (Finset.sdiff_subset hz)
    simp only [richRow,ite_false,Nat.add_zero]
    omega
  have rest := Finset.sum_le_sum remainder
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul] at rest
  change (∑ z∈R,f z)≤R.card*4+rich.card*2 at rest
  have cPay : (∑ z∈C,f z)≤2*C.card+8 := by
    rw [show C=U∪V from rfl,Finset.sum_union uv,Finset.card_union_of_disjoint uv]
    omega
  have sum := Finset.sum_union (f:=f) sep
  have sizes := Finset.card_union_of_disjoint sep
  rw [split] at sum sizes
  have dirt := C13Order44CleanFee.dirtyCap D
  change R.card≤2*((D.A.card*D.B.card-G.edgeCountIn S.toList)/2) at dirt
  change (∑ z∈S,f z)≤2*S.card+8+2*(D.A.card*D.B.card-G.edgeCountIn S.toList)+2*high.card
  omega


private theorem fewHigh : ∀ h : Fin 32, 227≤cap (31-h.val)+31→h.val≤3 := by decide +kernel

theorem sparse {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) :
    G.edgeCountIn (exterior T).toList≤226 := by
  classical
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let f (x : Fin n) := (support v x).length
  let H := W.filter (fun x=>5≤f x)
  let L := W \ H
  let e := G.edgeCountIn W.toList
  let fee := ∑ z∈W,f z
  change e≤226
  by_contra! heavy
  have eFloor : 227≤e := by omega
  have hSub : H⊆W := Finset.filter_subset _ _
  have sep : Disjoint H L := Finset.disjoint_left.mpr (fun _ hx hl=>(Finset.mem_sdiff.mp hl).2 hx)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hSub
  have sizes := Finset.card_union_of_disjoint sep
  rw [cover,width] at sizes
  have ledger := (liveEdgeSplit%) G H L sep
  rw [cover] at ledger
  have once (z : Fin n) (hz : z∈W) : (row G H z).card≤1 :=
    (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.once_by_two) T v avoid z hz
  have total := Finset.sum_le_sum once
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,width] at total
  have mixed : directed G W H=directed G H H+directed G L H := by
    rw [←cover,directed_rows,Finset.sum_union sep,←directed_rows,←directed_rows]
  rw [mixed,diagonal,symmetric G L H] at total
  have lCap := paid G L (by omega) avoid
  have interior : e≤cap (31-H.card)+31 := by
    rw [show 31-H.card=L.card by omega]
    change e=G.edgeCountIn H.toList+G.edgeCountIn L.toList+directed G H L at ledger
    omega
  let hi : Fin 32 := ⟨H.card,by omega⟩
  have top : H.card≤3 := fewHigh hi (eFloor.trans interior)
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    rintro ⟨F,edges⟩
    have no := T.maximal
    rw [show clique T.a=3 by rw [tri];decide] at no
    let cast : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact no ⟨cast.trans F,fun i j ne=>edges _ _ (fun same=>ne (cast.injective same))⟩
  obtain ⟨D⟩ := C13Order46Dense31.recruit G W width avoid noSix eFloor
  have pay := cleanStock v avoid (Finset.Subset.refl W) D
  change fee≤2*W.card+8+2*(D.A.card*D.B.card-e)+2*H.card at pay
  rw [width] at pay
  have sum := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sum
  have fixedProduct : ∀ a : Fin 32, a.val*(31-a.val)≤240 := by decide +kernel
  have product := fixedProduct ⟨D.A.card,by omega⟩
  change D.A.card*(31-D.A.card)≤240 at product
  rw [show 31-D.A.card=D.B.card by omega] at product
  have admissible := D.product
  change e≤D.A.card*D.B.card at admissible
  have main := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid v
  rw [show fixed T.a 0=48 by rw [tri];decide] at main
  change G.edgeCount≤48+e+fee at main
  omega

#print axioms sparse
end Erdos556External.C13Order46TriangleElevenDense
