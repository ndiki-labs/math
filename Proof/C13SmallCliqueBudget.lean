module
import all C13SmallCliqueShortContactCap
import all C13SmallCliqueTightChords
import all C13SmallCliqueRowBounds
import all C13SmallCliqueExteriorCaps
import all C13SmallCliqueMarkedPathBound

/-! Christian Hissibini, private. Couple the true cut and the true
attachment losses in a single edge count on the dense block. -/
namespace Erdos556External.C13SmallCliqueBudget

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueCoreDebits (Debits)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row by_image directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13SmallCliqueChordCap (pathSet)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def markedFee (a : Fin 3) (h c : Nat) : Nat :=
  (clique a+3)*(h-degree a*c)+(clique a-1+(if a=1 then 2 else 0))*(degree a*c)

def lightFee (a : Fin 3) (l v : Nat) : Nat := 6*(l-v)+(if a=1 then 1 else 0)*v

def exteriorCap (a : Fin 3) (h l c v : Nat) : Nat :=
  min (C13SmallCliqueExteriorCaps.cap (h+l))
    (min (C13SmallCliqueExteriorCaps.cap h) ((threshold a-1)*h/2)+C13SmallCliqueExteriorCaps.cap l+
      min (h*l) ((degree a-1)*(h+l)+v-(degree a-1)*(degree a*c)))

def scoreWith (a : Fin 3) (q : Fin 12) (h l c v e : Nat) : Nat :=
  let p := q.val+11
  (RamseyC9.edgePairs (clique a)).length+p+C13SmallCliqueTightChords.cap a q+
    C13SmallCliqueShortContactCap.cap a p+e+
      markedFee a h c+lightFee a l v

def score (a : Fin 3) (q : Fin 12) (h l c v : Nat) : Nat :=
  scoreWith a q h l c v (exteriorCap a h l c v)

variable {n : Nat} {G : Graph n}

private theorem slotCount (T : Triangular G) (z : Fin n) :
    (row G (pathSet T) z).card=(slots T.route z).card := by
  let V : Fin (T.route.length+1) ↪ Fin n := ⟨T.route.route.path.vertex,T.route.route.path.injective⟩
  change (row G (Finset.univ.map V) z).card=_
  unfold slots
  rw [Finset.card_image_of_injective _ Fin.val_injective]
  exact by_image G _ V z

private theorem anchorCount (T : Triangular G) (z : Fin n) :
    (row G (cliqueSet T.vertices) z).card=(attachments G T.vertices z).card := by
  change (row G (Finset.univ.map T.vertices) z).card=_
  rw [by_image]
  rfl

theorem paid (T : Triangular G) (D : Debits T) (q : Fin 12) (length : q.val+11=T.route.length)
    (upper : n ≤ 49) (avoid : ¬G.ContainsCycle 13) :
    let h := (marked T).card
    let l := (light T).card
    clique T.a+T.route.length+1+h+l=n ∧
      degree T.a*D.cut.parts ≤ h ∧ degree T.a*D.cut.parts ≤ D.cut.core.right.card ∧
      D.cut.core.right.card ≤ l ∧ (D.cut.parts=0↔D.cut.core.right.card=0) ∧
      G.edgeCount ≤ score T.a q h l D.cut.parts D.cut.core.right.card ∧
      G.edgeCount ≤ scoreWith T.a q h l D.cut.parts D.cut.core.right.card
        (G.edgeCountIn (exterior T).toList) := by
  classical
  let H := marked T
  let L := light T
  let W := exterior T
  let P := pathSet T
  let K := cliqueSet T.vertices
  let h := H.card
  let l := L.card
  let c := D.cut.parts
  let v := D.cut.core.right.card
  let d := degree T.a
  let X := D.cut.core.left
  let Y := D.cut.core.right
  have hp : H⊆W := Finset.filter_subset _ _
  have lp : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hp
  have wh : W.card=h+l := by rw [←cover,Finset.card_union_of_disjoint apart]
  have kSize : K.card=clique T.a := by simp [K,cliqueSet]
  have pSize : P.card=T.route.length+1 := by simp [P,pathSet]
  have kp : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have partition : K∪P∪W=Finset.univ := Finset.union_compl _
  have outside : Disjoint (K∪P) W := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have sizeTotal := Finset.card_union_of_disjoint outside
  rw [partition,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint kp,kSize,pSize,wh] at sizeTotal
  have count : clique T.a+T.route.length+1+h+l=n := by omega
  have room : W.card ≤ 34 := by
    have aSmall : 3 ≤ clique T.a := by unfold clique;omega
    have pLarge := T.long
    omega
  have pBrief : T.route.length≤22 := by have := q.isLt;omega
  have capW := C13SmallCliqueExteriorCaps.paid G W room avoid
  have capL := C13SmallCliqueExteriorCaps.paid G L ((Finset.card_le_card lp).trans room) avoid
  have capH := C13SmallCliqueExteriorCaps.paid G H ((Finset.card_le_card hp).trans room) avoid
  have values : ∀ a : Fin 3,1≤threshold a ∧ clique a+threshold a=12 ∧ threshold a≤10 := by decide +kernel
  obtain ⟨positive,total,small⟩ := values T.a
  have free : C13SmallCliqueMarkedPathBound.Free G H (threshold T.a) := by
    rintro x y ⟨Q⟩
    have a := (Finset.mem_filter.mp (head_mem Q)).2
    have b : 0<(attachments G T.vertices y).card := by have := (Finset.mem_filter.mp (tail_mem Q)).2;omega
    obtain ⟨i,j,ne,first,last⟩ := distinct_labels a b
    exact avoid (forbidden_length G T.vertices T.complete (by omega) small
      ⟨x,y,i,j,ne,first,last,Q.path,fun u=>
        (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) (hp (Q.contained u))⟩)
  have inner := C13SmallCliqueMarkedPathBound.paid G H positive free
  have budget := D.cut.cut
  have markedSize : X.card=d*c := D.cut.marked_size
  have coreMarked : d*c≤h := by rw [←markedSize];exact Finset.card_le_card D.cut.core.left_sub
  have coreLight : v≤l := Finset.card_le_card D.cut.core.right_sub
  have cutFit : directed G H L ≤ h*l := by
    rw [directed_rows]
    have estimate := Finset.sum_le_sum (s:=H) (fun z _=>
      (Finset.card_le_card (Finset.filter_subset _ _) : (row G L z).card≤L.card))
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using estimate
  have cutBudget : directed G H L ≤ (d-1)*(h+l)+v-(d-1)*(d*c) := by
    change directed G H L+(d-1)*(d*c) ≤ (d-1)*(h+l)+v at budget
    omega
  have cut := le_min cutFit cutBudget
  have half : G.edgeCountIn H.toList≤(threshold T.a-1)*h/2 := by
    change 2*G.edgeCountIn H.toList≤(threshold T.a-1)*h at inner
    omega
  have splitW := (liveEdgeSplit%) G H L apart
  rw [cover] at splitW
  have edgesW : G.edgeCountIn W.toList ≤ exteriorCap T.a h l c v := by
    have left := le_min capH half
    unfold exteriorCap
    apply le_min
    · simpa only [wh] using capW
    change G.edgeCountIn L.toList≤C13SmallCliqueExteriorCaps.cap l at capL
    exact splitW.le.trans (Nat.add_le_add (Nat.add_le_add left capL) cut)
  let fee (z : Fin n) := (row G K z).card+(row G P z).card
  have fees : directed G W K+directed G W P=∑ z∈W,fee z := by
    rw [directed_rows,directed_rows,←Finset.sum_add_distrib]
  have anchorUpper {z : Fin n} (hz : z∈W) : (row G K z).card ≤ clique T.a-1 := by
    rw [anchorCount]
    exact (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
        ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
  have hFee (z : Fin n) (hz : z∈H) : fee z ≤ clique T.a+3 := by
    have a := anchorUpper (hp hz)
    have b := C13SmallCliqueRowBounds.marked_row T pBrief hz
    unfold fee P
    rw [slotCount]
    have fit : 1 ≤ clique T.a := by unfold clique;omega
    omega
  have xFee (z : Fin n) (hz : z∈X) : fee z ≤ clique T.a-1+(if T.a=1 then 2 else 0) := by
    have a := anchorUpper (hp (D.cut.core.left_sub hz))
    have b : (slots T.route z).card ≤ (if T.a=1 then 2 else 0) := by
      by_cases middle : T.a=1
      · rw [if_pos middle]
        have sub : slots T.route z⊆({0,T.route.length} : Finset Nat) := by
          intro i hi
          exact Finset.mem_insert.mpr (Or.imp_right Finset.mem_singleton.mpr (D.markedPositions z hz i hi).2)
        exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))
      rw [if_neg middle]
      have none : slots T.route z=∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>middle (D.markedPositions z hz i hi).1)
      simp [none]
    unfold fee P
    rw [slotCount]
    exact Nat.add_le_add a b
  have lFee (z : Fin n) (hz : z∈L) : fee z ≤ 6 := by
    have outside := lp hz
    have one : (attachments G T.vertices z).card ≤ 1 := by
      have no := (Finset.mem_sdiff.mp hz).2
      have room : ¬2 ≤ (attachments G T.vertices z).card := fun big=>no (Finset.mem_filter.mpr ⟨outside,big⟩)
      omega
    unfold fee P K
    rw [slotCount,anchorCount]
    by_cases positive : 0 < (attachments G T.vertices z).card
    · have b := C13SmallCliqueRowBounds.attached_row T pBrief outside positive
      omega
    have b := C13SmallCliqueRowBounds.any T pBrief outside
    omega
  have yFee (z : Fin n) (hz : z∈Y) : fee z ≤ (if T.a=1 then 1 else 0) := by
    have hzL := D.cut.core.right_sub hz
    unfold fee P K
    rw [slotCount,anchorCount,D.lightPositions z hz,Finset.card_empty,Nat.add_zero]
    by_cases mid : T.a=1
    · rw [if_pos mid]
      have no := (Finset.mem_sdiff.mp hzL).2
      have room : ¬2 ≤ (attachments G T.vertices z).card := fun big=>no (Finset.mem_filter.mpr ⟨lp hzL,big⟩)
      omega
    rw [if_neg mid,D.lightAnchors mid z hz]
  have countFee {S U : Finset (Fin n)} (sub : U⊆S) {a b : Nat}
      (on : ∀ z∈U,fee z≤a) (off : ∀ z∈S,fee z≤b) :
      (∑ z∈S,fee z)≤b*(S.card-U.card)+a*U.card := by
    have mine := Finset.union_sdiff_of_subset sub
    have disjoint : Disjoint U (S\U) := Finset.disjoint_left.mpr (fun _ hu hS=>(Finset.mem_sdiff.mp hS).2 hu)
    have split : (∑ z∈S,fee z)=(∑ z∈U,fee z)+(∑ z∈S\U,fee z) := by
      rw [←Finset.sum_union disjoint,mine]
    rw [split]
    have left := Finset.sum_le_sum (s:=U) on
    have right := Finset.sum_le_sum (s:=S\U) (fun z hz=>off z (Finset.mem_sdiff.mp hz).1)
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm U.card] at left
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_sdiff_of_subset sub,Nat.mul_comm (S.card-U.card)] at right
    exact (Nat.add_le_add left right).trans_eq (Nat.add_comm _ _)
  have upperH := countFee D.cut.core.left_sub xFee hFee
  have upperL := countFee D.cut.core.right_sub yFee lFee
  change (∑ z∈H,fee z) ≤ _ at upperH
  change (∑ z∈L,fee z) ≤ _ at upperL
  have feeFinal : directed G W K+directed G W P ≤ markedFee T.a h c+lightFee T.a l v := by
    rw [fees,←cover,Finset.sum_union apart]
    unfold markedFee lightFee
    change (∑ z∈H,fee z)+(∑ z∈L,fee z)≤
      (clique T.a+3)*(h-d*c)+(clique T.a-1+(if T.a=1 then 2 else 0))*(d*c)+
      (6*(l-v)+(if T.a=1 then 1 else 0)*v)
    rw [←markedSize]
    exact Nat.add_le_add upperH upperL
  have split := (liveEdgeSplit%) G (K∪P) W outside
  have splitKP := (liveEdgeSplit%) G K P kp
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  rw [partition,all,splitKP,symmetric G K P,symmetric G (K∪P) W] at split
  have separate : directed G W (K∪P)=directed G W K+directed G W P := by
    simp only [symmetric G W,directed_rows,Finset.sum_union kp]
  rw [separate] at split
  have edgeK := C13CliqueNineShortBudget.edges_cap G K
  rw [kSize] at edgeK
  have edgeP := C13SmallCliqueTightChords.paid T q length
  have edgeKP := C13SmallCliqueShortContactCap.paid T avoid
  have actual : G.edgeCount ≤ scoreWith T.a q h l c v (G.edgeCountIn W.toList) := by
    unfold scoreWith
    rw [length]
    change G.edgeCount ≤ (RamseyC9.edgePairs (clique T.a)).length+T.route.length+C13SmallCliqueTightChords.cap T.a q+
      C13SmallCliqueShortContactCap.cap T.a T.route.length+G.edgeCountIn W.toList+markedFee T.a h c+lightFee T.a l v
    change G.edgeCountIn P.toList≤T.route.length+C13SmallCliqueTightChords.cap T.a q at edgeP
    change directed G P K ≤ C13SmallCliqueShortContactCap.cap T.a T.route.length at edgeKP
    clear * - split edgeK edgeP edgeKP feeFinal
    omega
  refine ⟨count,coreMarked,D.cut.enough,coreLight,D.cut.noParts,?_,actual⟩
  change G.edgeCount ≤ score T.a q h l c v
  unfold score
  simp only [scoreWith] at actual ⊢
  clear * - actual edgesW
  omega

#print axioms paid
end Erdos556External.C13SmallCliqueBudget
