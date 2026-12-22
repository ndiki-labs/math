module
import Mathlib.Data.Finset.Basic
import all C13Order46TriangleElevenDense
import all C13Order45TriangleEleven
import all C13Order45MarkedSlotFee
import all C13Order45TriangleElevenShore
import all C13Order45Dense30
import all C13Order45Dense29
import all C13Order44Triangle11

/-! Christian Hissibini, private. The order-46 triangle cannot have
an eleven-edge return with no chord or a maximal chord of skip at most two. -/
namespace Erdos556External.C13Order46TriangleElevenSmallChord

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueExteriorCaps (cap paid)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13SmallCliqueDenseRows (fixed)
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueNineShortBudget (cliqueSet)
open C13SmallCliqueChordCap (pathSet present)
open C13Order45AnchorProfile (Position Chord)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13Order44DenseCut (DenseParts)
open C13SixGoodCut (kept)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem closesSmallCore {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (stock : G.edgeCount≤33+G.edgeCountIn (exterior T).toList+
      (∑ z∈exterior T,(support (⟨length.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let old : C13Order41ContactEmbedding.ModeOf T 0 := ⟨v.length,v.clique⟩
  let f (x : Fin n) := (support v x).length
  let H := W.filter (fun x=>5≤f x)
  let L := W \ H
  let e := G.edgeCountIn W.toList
  let fee := ∑ z∈W,f z
  have wSize : W.card=31 := width
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    rintro ⟨F,edges⟩
    have no := T.maximal
    rw [show clique T.a=3 by rw [tri];decide] at no
    let cast : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
    exact no ⟨cast.trans F,fun i j ne=>edges _ _ (fun same=>ne (cast.injective same))⟩
  have main : G.edgeCount≤33+e+fee := stock
  have cool : e≤226 := C13Order46TriangleElevenDense.sparse T tri length width avoid dense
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
  have hDegree : (∑ z∈H,(row G W z).card)≤31 := by
    rw [←directed_rows,symmetric G H W]
    rw [mixed,diagonal,symmetric G L H]
    exact total
  have lCap := paid G L (by omega) avoid
  have interior : e≤cap (31-H.card)+31 := by
    rw [show 31-H.card=L.card by omega]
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
  have numerical : 386≤33+e+124+2*H.card := by omega
  let hi : Fin 32 := ⟨H.card,by omega⟩
  let ei : Fin 227 := ⟨e,by omega⟩
  have numbers : ∀ h : Fin 32,∀ e : Fin 227,
       e.val≤cap (31-h.val)+31→386≤33+e.val+124+2*h.val→h.val≤3 := by decide +kernel
  have hCap : H.card≤3 := numbers hi ei interior numerical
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
  have recruit : ∃ x∈W,212≤G.edgeCountIn (W.erase x).toList := by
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
  have sWidth : S.card=30 := by rw [show S=W.erase x from rfl,Finset.card_erase_of_mem hx,wSize]
  obtain ⟨D⟩ := C13Order45Dense30.recruit G S sWidth avoid noSix large
  have bill := (priorTuran% C13Order45TriangleEleven Erdos556External.C13Order45TriangleEleven.cleanStock)
    v avoid sSub D
  rw [sWidth] at bill
  have countSplit : fee=f x+∑ z∈S,f z := by
    have split := Finset.sum_erase_add (s:=W) (a:=x) f hx
    change (∑ z∈S,f z)+f x=fee at split
    omega
  have xFee := fmax x hx
  have both := Finset.card_union_of_disjoint D.apart
  rw [D.cover,sWidth] at both
  have pairCheck : ∀ a : Fin 31,a.val*(30-a.val)≤225 := by decide +kernel
  have product := pairCheck ⟨D.A.card,by omega⟩
  change D.A.card*(30-D.A.card)≤225 at product
  rw [show 30-D.A.card=D.B.card by omega] at product
  have possible := D.product
  change 212≤G.edgeCountIn S.toList at large
  change (∑ z∈S,f z)≤2*30+8+4*(D.A.card*D.B.card-G.edgeCountIn S.toList) at bill
  omega

private def weight (b : Nat × Nat) (A : Finset Nat) (i : Nat) : Nat :=
  if ∃ j∈A, (C13Order45MarkedSlotFee.lengthsAt (some b) i j).any
       (fun d=>decide (9≤d ∧ d<11))=true then 1 else 2

private theorem numeric : ∀ c : Fin 64, C13Order45MaxChord.skip c.val≤2 →
    ∀ A∈(Finset.range 12).powerset,0∈A→11∈A→
      14+(C13Order45MaxChord.candidates 9 11 c.val).length+
        (∑ i∈A,weight (c.val/8,11-c.val%8) A i)≤33 := by
  decide +kernel

private theorem coreWith {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (avoid : ¬G.ContainsCycle 13)
    (shortChord : present T=∅ ∨ ∃ P : C13Order45MaxChord.Pick T,C13Order45MaxChord.skip P.code≤2) :
    G.edgeCountIn (pathSet T).toList+directed G (pathSet T) (cliqueSet T.vertices)≤30 := by
  classical
  rcases shortChord with none|⟨P,small⟩
  · have line := C13Order45MaxChord.straight T none
    have fee := C13SmallCliqueShortContactCap.paid T avoid
    have bill : C13SmallCliqueShortContactCap.cap T.a T.route.length=18 := by rw [length,tri];decide
    rw [bill] at fee
    omega
  let C := C13Order45MaxChord.actual P
  let B := C13Order45AnchorProfile.active T
  let A := B.image Fin.val
  let b := (P.code/8,11-P.code%8)
  have first : (0 : Position T)∈B :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
  have last : Fin.last T.route.length∈B :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeLast) T
  have zero : 0∈A := Finset.mem_image.mpr ⟨0,first,rfl⟩
  have endAt : 11∈A := Finset.mem_image.mpr ⟨Fin.last T.route.length,last,length⟩
  have inside : A⊆Finset.range 12 := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have := i.isLt;omega)
  have code : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  have budget := numeric ⟨P.code,code⟩ small A (Finset.mem_powerset.mpr inside) zero endAt
  change 14+(C13Order45MaxChord.candidates 9 11 P.code).length+(∑ i∈A,weight b A i)≤33 at budget
  have aValue : C.a.val=P.code/8 := C13Order45MaxChord.actualLeft P
  have bValue : C.b.val=11-P.code%8 := (C13Order45MaxChord.actualRight P).trans (by rw [length])
  have thresholdEq : threshold T.a=9 := by rw [tri];decide
  have cliqueEq : clique T.a=3 := by rw [tri];decide
  have weighs (i : Position T) : C13Order45AnchorProfile.fee (some C) B i=weight b A i.val := by
    have condition (j : Position T) : C13Order45AnchorProfile.sameAnchor (some C) i j =
        (C13Order45MarkedSlotFee.lengthsAt (some b) i.val j.val).any (fun e=>decide (9≤e ∧ e<11)) := by
      unfold C13Order45AnchorProfile.sameAnchor C13Order45AnchorProfile.lengths
        C13Order45MarkedSlotFee.lengthsAt
      simp only [thresholdEq,length,aValue,bValue,b]
      rfl
    have same : (B.Nonempty ∧ ∃ j∈B,C13Order45AnchorProfile.sameAnchor (some C) i j=true) ↔
        (∃ j∈A,(C13Order45MarkedSlotFee.lengthsAt (some b) i.val j).any
          (fun e=>decide (9≤e ∧ e<11))=true) := by
      constructor
      · rintro ⟨_,j,hj,h⟩
        exact ⟨j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,(condition j).symm ▸ h⟩
      rintro ⟨j,hj,h⟩
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨⟨0,first⟩,k,hk,condition k ▸ h⟩
    unfold C13Order45AnchorProfile.fee weight
    by_cases h : B.Nonempty ∧ ∃ j∈B,C13Order45AnchorProfile.sameAnchor (some C) i j=true
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
    rw [ite_eq_right h,ite_eq_right (fun y=>h (same.mpr y))]
    omega
  have sumEq : (∑ i∈B,C13Order45AnchorProfile.fee (some C) B i)=∑ i∈A,weight b A i := by
    rw [show A=B.image Fin.val from rfl,Finset.sum_image (fun _ _ _ _ eq=>Fin.ext eq)]
    exact Finset.sum_congr rfl (fun i _=>weighs i)
  have cost := C13Order45AnchorProfile.cliqueContacts T (some C)
  rw [sumEq] at cost
  have pathBill := C13Order45MaxChord.paid P
  rw [length,thresholdEq] at pathBill
  have duplicate := List.toFinset_card_le (C13Order45MaxChord.candidates 9 11 P.code)
  omega

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount)
    (shortChord : present T=∅ ∨ ∃ P : C13Order45MaxChord.Pick T,C13Order45MaxChord.skip P.code≤2) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let K := cliqueSet T.vertices
  let L := pathSet T
  have apart : Disjoint K L := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have whole : K∪L∪W=Finset.univ := Finset.union_compl _
  have separate : Disjoint (K∪L) W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have count : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have split := (liveEdgeSplit%) G (K∪L) W separate
  have inner := (liveEdgeSplit%) G K L apart
  have across : directed G W (K∪L)=∑ z∈W,(support v z).length := by
    rw [directed_rows]
    exact Finset.sum_congr rfl (fun z _=>(C13Order43MotifPaid.contactCount v z).symm)
  rw [whole,count,inner,symmetric G K L,symmetric G (K∪L) W,across] at split
  have capCore := coreWith T tri length avoid shortChord
  change G.edgeCountIn L.toList+directed G L K≤30 at capCore
  have kSize : K.card=3 := by
    change (Finset.univ.map T.vertices).card=3
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,tri]
    decide
  have edges := C13CliqueNineShortBudget.edges_cap G K
  rw [kSize] at edges
  change G.edgeCountIn K.toList≤3 at edges
  refine closesSmallCore T tri length width avoid dense ?_
  change G.edgeCount≤33+G.edgeCountIn W.toList+∑ z∈W,(support v z).length
  omega

#print axioms excludes
end Erdos556External.C13Order46TriangleElevenSmallChord
