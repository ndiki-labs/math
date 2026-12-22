module
import Mathlib.Data.Finset.Basic
import all C13Order45TriangleElevenShore
import all C13Order45Dense30
import all C13Order45Dense29
import all C13Order44Triangle11

/-! Christian Hissibini, private. A dense thirty-vertex exterior, or a
dense twenty-nine-vertex exterior left by deleting one real vertex,
supplies the shore paths required to exclude the eleven-edge return. -/
namespace Erdos556External.C13Order45TriangleEleven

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
    (C13Order45TriangleElevenShore.atMostOne v avoid D.apart (D.cover.symm ▸ sub) D.cleanA D.balanceB)
  have vPaid := shore (fun z hz=>cS (Finset.mem_union_right U hz))
    (C13Order45TriangleElevenShore.atMostOne v avoid D.apart.symm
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

private theorem fewHigh : ∀ h : Fin 31, ∀ e : Fin 226,
    e.val≤cap (30-h.val)+30 → 382≤48+e.val+120+2*h.val →
      h.val≤3 ∧ 208≤e.val := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=30)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let old : C13Order41ContactEmbedding.ModeOf T 0 := ⟨v.length,v.clique⟩
  let f (x : Fin n) := (support v x).length
  let H := W.filter (fun x=>5≤f x)
  let L := W \ H
  let e := G.edgeCountIn W.toList
  let fee := ∑ z∈W,f z
  have wSize : W.card=30 := width
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    rintro ⟨F,edges⟩
    have no := T.maximal
    rw [show clique T.a=3 by rw [tri];decide] at no
    let cast : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact no ⟨cast.trans F,fun i j ne=>edges _ _ (fun same=>ne (cast.injective same))⟩
  have main := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid v
  rw [show fixed T.a 0=48 by rw [tri];decide] at main
  change G.edgeCount≤48+e+fee at main
  by_cases heavy : 212≤e
  · obtain ⟨D⟩ := C13Order45Dense30.recruit G W width avoid noSix heavy
    have pay := cleanStock v avoid (Finset.Subset.refl W) D
    change fee≤2*W.card+8+4*(D.A.card*D.B.card-e) at pay
    rw [wSize] at pay
    have total := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at total
    have fixedProduct : ∀ a : Fin 31, a.val*(30-a.val)≤225 := by decide +kernel
    have product := fixedProduct ⟨D.A.card,by omega⟩
    change D.A.card*(30-D.A.card)≤225 at product
    rw [show 30-D.A.card=D.B.card by omega] at product
    have admissible := D.product
    change e≤D.A.card*D.B.card at admissible
    omega
  have hSub : H⊆W := Finset.filter_subset _ _
  have sep : Disjoint H L := Finset.disjoint_left.mpr (fun _ hx hl=>(Finset.mem_sdiff.mp hl).2 hx)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hSub
  have sizes := Finset.card_union_of_disjoint sep
  rw [cover,wSize] at sizes
  have ledger := (liveEdgeSplit%) G H L sep
  rw [cover] at ledger
  have once (z : Fin n) (hz : z∈W) : (row G H z).card≤1 :=
    (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.once_by_two) T v avoid z hz
  have total := Finset.sum_le_sum once
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,wSize] at total
  have mixed : directed G W H=directed G H H+directed G L H := by
    rw [←cover,directed_rows,Finset.sum_union sep,←directed_rows,←directed_rows]
  rw [mixed,diagonal,symmetric G L H] at total
  have hDegree : (∑ z∈H,(row G W z).card)≤30 := by
    rw [←directed_rows,symmetric G H W]
    rw [mixed,diagonal,symmetric G L H]
    exact total
  have lCap := paid G L (by omega) avoid
  have interior : e≤cap (30-H.card)+30 := by
    rw [show 30-H.card=L.card by omega]
    change e=G.edgeCountIn H.toList+G.edgeCountIn L.toList+directed G H L at ledger
    omega
  have lightFee (z : Fin n) (hz : z∈L) : f z≤4 := by
    obtain ⟨hz,notH⟩ := Finset.mem_sdiff.mp hz
    by_contra! hot
    exact notH (Finset.mem_filter.mpr ⟨hz,hot⟩)
  have fmax (z : Fin n) (hz : z∈W) : f z≤6 := C13Order43MotifPaid.row_le v hz avoid
  have highFee := Finset.sum_le_sum (s:=H) (fun z hz=>fmax z (hSub hz))
  have cheap := Finset.sum_le_sum lightFee
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at highFee cheap
  have feeSplit := Finset.sum_union (f:=f) sep
  rw [cover] at feeSplit
  change fee=(∑ z∈H,f z)+(∑ z∈L,f z) at feeSplit
  have numerical : 382≤48+e+120+2*H.card := by omega
  let hi : Fin 31 := ⟨H.card,by omega⟩
  let ei : Fin 226 := ⟨e,by omega⟩
  have highBound : H.card≤3 ∧ 208≤e := fewHigh hi ei interior numerical
  obtain ⟨hCap,eFloor⟩ := highBound
  have deletion (x : Fin n) (hx : x∈W) :
      e=G.edgeCountIn (W.erase x).toList+(row G W x).card := by
    have apart : Disjoint ({x} : Finset (Fin n)) (W.erase x) := Finset.disjoint_left.mpr (by
      intro z hz hd
      obtain rfl := Finset.mem_singleton.mp hz
      exact Finset.notMem_erase _ _ hd)
    have all : ({x} : Finset (Fin n))∪W.erase x=W := by
      rw [Finset.singleton_union]
      exact Finset.insert_erase hx
    have split := (liveEdgeSplit%) G {x} (W.erase x) apart
    rw [all,directed_rows,Finset.sum_singleton] at split
    have empty : G.edgeCountIn ({x} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have same : row G (W.erase x) x=row G W x := by
      ext z
      simp only [row,Finset.mem_filter,Finset.mem_erase]
      exact ⟨fun ⟨⟨_,hz⟩,adj⟩=>⟨hz,adj⟩, fun ⟨hz,adj⟩=>⟨⟨fun eq=>
        (relation G).loopless x (eq ▸ adj),hz⟩,adj⟩⟩
    simpa only [empty,Nat.zero_add,same] using split
  have recruit : ∃ x∈W,198≤G.edgeCountIn (W.erase x).toList := by
    by_cases existsSix : ∃ x∈W,6≤f x
    · obtain ⟨x,hx,six⟩ := existsSix
      let neighbours := row G W x
      let N := neighbours.filter (fun z=>f z≤3)
      let F := neighbours.filter (fun z=>f z=4)
      have fFour : F.card≤1 :=
        (priorTuran% C13Order44Triangle11 Erdos556External.C13Order44Triangle11.atMostOne) v avoid hx six
      have sides : F∪N=neighbours := by
        ext y
        constructor
        · intro h
          exact (Finset.mem_union.mp h).elim
            (fun near=>(Finset.mem_filter.mp near).1)
            (fun near=>(Finset.mem_filter.mp near).1)
        intro near
        obtain ⟨hy,xy⟩ := Finset.mem_filter.mp near
        have small : f y≤4 := by
          by_contra! hot
          exact C13Order42TriangleWindows.no_high_neighbour old hx hy avoid six hot xy
        by_cases four : f y=4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨near,four⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨near,by omega⟩)
      have degree := Finset.card_union_le F N
      rw [sides] at degree
      have nSub : N⊆L := by
        intro y hy
        obtain ⟨near,low⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp near).1,fun hot=>by
          have := (Finset.mem_filter.mp hot).2
          change f y ≤ 3 at low
          omega⟩
      have limit (z : Fin n) (hz : z∈L) : f z+(if z∈N then 1 else 0)≤4 := by
        by_cases near : z∈N
        · have small := (Finset.mem_filter.mp near).2
          change f z≤3 at small
          simp only [near,ite_true]
          omega
        simpa [near] using lightFee z hz
      have debit := Finset.sum_le_sum limit
      have filterEq : L.filter (·∈N)=N := by
        ext z
        exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨nSub h,h⟩⟩
      rw [Finset.sum_add_distrib,←Finset.sum_filter,filterEq,Finset.sum_const,Finset.sum_const,
        Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one] at debit
      have split := deletion x hx
      change neighbours.card≤F.card+N.card at degree
      change e=G.edgeCountIn (W.erase x).toList+neighbours.card at split
      exact ⟨x,hx,by omega⟩
    have maxFive (z : Fin n) (hz : z∈H) : f z≤5 := by
      by_contra! top
      exact existsSix ⟨z,hSub hz,top⟩
    have totalFive := Finset.sum_le_sum maxFive
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at totalFive
    have enough : 3≤H.card := by omega
    have small : ∃ x∈H,(row G W x).card≤10 := by
      by_contra! high
      have counted := Finset.sum_le_sum (s:=H) (fun z hz=>(show 11≤(row G W z).card from high z hz))
      rw [Finset.sum_const,Nat.nsmul_eq_mul] at counted
      omega
    obtain ⟨x,xH,low⟩ := small
    have hx := hSub xH
    have split := deletion x hx
    exact ⟨x,hx,by omega⟩
  obtain ⟨x,hx,large⟩ := recruit
  let S := W.erase x
  have sSub : S⊆W := Finset.erase_subset _ _
  have sWidth : S.card=29 := by rw [show S=W.erase x from rfl,Finset.card_erase_of_mem hx,wSize]
  obtain ⟨D⟩ := (priorTuran% C13Order45Dense29 Erdos556External.C13Order45Dense29.recruit)
    G S sWidth avoid noSix large
  have bill := cleanStock v avoid sSub D
  rw [sWidth] at bill
  have countSplit : fee=f x+∑ z∈S,f z := by
    have split := Finset.sum_erase_add (s:=W) (a:=x) f hx
    change (∑ z∈S,f z)+f x=fee at split
    omega
  have xFee := fmax x hx
  have both := Finset.card_union_of_disjoint D.apart
  rw [D.cover,sWidth] at both
  have pairCheck : ∀ a : Fin 30,a.val*(29-a.val)≤210 := by decide +kernel
  have product := pairCheck ⟨D.A.card,by omega⟩
  change D.A.card*(29-D.A.card)≤210 at product
  rw [show 29-D.A.card=D.B.card by omega] at product
  have possible := D.product
  change 198≤G.edgeCountIn S.toList at large
  change (∑ z∈S,f z)≤2*29+8+4*(D.A.card*D.B.card-G.edgeCountIn S.toList) at bill
  omega

#print axioms excludes
end Erdos556External.C13Order45TriangleEleven
