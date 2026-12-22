module
public meta import Lean.PrivateName
import all C13SixRichCut

/-! Christian Hissibini, private. Count every complete component of the
actual peeled cut and keep their simultaneous light-edge bound. -/
namespace Erdos556External.C13SixCoreGroups

open RamseyC12 C13CliqueSevenBipartiteCore C13CliqueSevenCorePeel
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13SixThirtyFastArithmetic (fastCap fastCap_exact)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "coreOutsideDegree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixCoreLight
    `Erdos556External.C13CliqueSixCoreLight.outside_degree))
macro "coreInsideDegree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixCoreLight
    `Erdos556External.C13CliqueSixCoreLight.inside_degree))

variable {n : Nat} {G : Graph n} {H L X Y : Finset (Fin n)}

private theorem row_size (S : Finset (Fin n)) (x : Fin n) : (row G S x).card≤S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem outside {a : Fin n} (Q : CompleteComponent G X Y a) (apart : Disjoint H L)
    (xSub : X⊆H) (ySub : Y⊆L) (free : Free G H L) (T : Finset (Fin n))
    (sub : T⊆L\Q.right) : directed G T Q.right≤T.card := by
  rw [directed_rows]
  have per := Finset.sum_le_sum (s:=T) (fun z hz=>(coreOutsideDegree%) Q apart xSub ySub free (sub hz))
  simpa using per

private theorem interior {a : Fin n} (Q : CompleteComponent G X Y a) (apart : Disjoint H L)
    (xSub : X⊆H) (ySub : Y⊆L) (free : Free G H L) :
    directed G Q.right Q.right≤Q.right.card+3 := by
  by_cases three : Q.right.card=3
  · rw [diagonal]
    have edges := C13CliqueNineShortBudget.edges_cap G Q.right
    rw [three] at edges ⊢
    have numeric : (RamseyC9.edgePairs 3).length=3 := by decide +kernel
    omega
  have big := Q.right_size
  rw [directed_rows]
  have per := Finset.sum_le_sum (s:=Q.right) (fun _ hz=>(coreInsideDegree%) Q apart xSub ySub free (by omega) hz)
  exact (by simpa using per : ∑ x∈Q.right,(row G Q.right x).card≤Q.right.card).trans (by omega)

private theorem whole_light (apart : Disjoint H L)
    (xSub : X⊆H) (ySub : Y⊆L) (free : Free G H L) (avoid : ¬G.ContainsCycle 13) (room : L.card≤31)
    (P : Finset (Finset (Fin n))) (separate : (↑P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (covers : P.biUnion id=Y)
    (real : ∀ T∈P,∃ a,∃ Q : CompleteComponent G X Y a,Q.right=T) :
    G.edgeCountIn L.toList≤fastCap (L.card-Y.card)+P.card*(L.card-Y.card)+(P.card*Y.card+3*P.card)/2 := by
  classical
  let R := L\Y
  have size : R.card=L.card-Y.card := Finset.card_sdiff_of_subset ySub
  have edgeSum (A : Finset (Fin n)) : directed G A Y=∑ T∈P,directed G A T := by
    rw [symmetric G A Y,directed_rows,←covers,Finset.sum_biUnion separate]
    exact Finset.sum_congr rfl (fun T _=>by rw [symmetric G A T,directed_rows];rfl)
  have coast : directed G R Y≤P.card*R.card := by
    rw [edgeSum]
    have each (T : Finset (Fin n)) (hT : T∈P) : directed G R T≤R.card := by
      obtain ⟨a,Q,eq⟩ := real T hT
      have included : R⊆L\Q.right :=
        fun _ hr=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1,fun hh=>(Finset.mem_sdiff.mp hr).2 (Q.right_sub hh)⟩
      exact eq ▸ outside Q apart xSub ySub free R included
    simpa using Finset.sum_le_sum (s:=P) each
  have per (T : Finset (Fin n)) (hT : T∈P) : directed G Y T≤Y.card+3 := by
    obtain ⟨a,Q,rfl⟩ := real T hT
    let RY := Y\Q.right
    have sub : RY⊆L\Q.right := fun _ hz=>Finset.mem_sdiff.mpr ⟨ySub (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩
    have removed : Disjoint Q.right RY := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
    have covered : Q.right∪RY=Y := Finset.union_sdiff_of_subset Q.right_sub
    have cost := outside Q apart xSub ySub free RY sub
    have bill := interior Q apart xSub ySub free
    have fit := Finset.card_union_of_disjoint removed
    rw [covered] at fit
    have splitY : directed G Y Q.right=directed G Q.right Q.right+directed G RY Q.right := by
      unfold directed
      rw [←Finset.sum_union removed,covered]
    omega
  have inner : 2*G.edgeCountIn Y.toList≤P.card*Y.card+3*P.card := by
    rw [←diagonal,edgeSum]
    have bound := Finset.sum_le_sum (s:=P) per
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_add,Nat.mul_comm P.card 3] at bound
    exact bound
  have high := C13CliqueSixRemainder.paid G R ((Finset.card_le_card (Finset.sdiff_subset : R⊆L)).trans room) avoid
  have fEq := fastCap_exact ⟨R.card,by have := Finset.card_le_card (Finset.sdiff_subset : R⊆L);omega⟩
  change C13CliqueSixRemainder.cap R.card=fastCap R.card at fEq
  rw [fEq] at high
  have sep : Disjoint R Y := Finset.disjoint_left.mpr (fun _ hr hy=>(Finset.mem_sdiff.mp hr).2 hy)
  have cover : R∪Y=L := by rw [Finset.union_comm];exact Finset.union_sdiff_of_subset ySub
  have sum := (liveEdgeSplit%) G R Y sep
  rw [cover] at sum
  have cap : G.edgeCountIn Y.toList≤(P.card*Y.card+3*P.card)/2 := by omega
  rw [←size]
  omega

theorem paid (apart : Disjoint H L) (free : Free G H L) (xSub : X⊆H) (ySub : Y⊆L)
    (dl : ∀ x∈X,3≤(row G Y x).card) (dr : ∀ y∈Y,3≤(row G X y).card)
    (avoid : ¬G.ContainsCycle 13) (room : L.card≤31) :
    ∃ c : Nat,X.card=3*c ∧ 3*c≤Y.card ∧ directed G X Y=3*Y.card ∧
      G.edgeCountIn L.toList≤fastCap (L.card-Y.card)+c*(L.card-Y.card)+(c*Y.card+3*c)/2 ∧
      (∀ y∈Y,∃ a,∃ Q : CompleteComponent G X Y a,y∈Q.right) := by
  classical
  let P := X.image (row G Y)
  have xY := apart.mono xSub ySub
  have freeInner := free_mono free xSub ySub
  have real (T : Finset (Fin n)) (hT : T∈P) : ∃ a,∃ Q : CompleteComponent G X Y a,Q.right=T := by
    obtain ⟨a,h,eq⟩ := Finset.mem_image.mp hT
    obtain ⟨Q⟩ := component G X Y xY freeInner dl dr a h
    exact ⟨a,Q,(Q.left_rows _ Q.anchor).symm.trans eq⟩
  have cover (y : Fin n) (hy : y∈Y) : ∃ a,∃ Q : CompleteComponent G X Y a,y∈Q.right := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(row G X y).card by have := dr y hy;omega)
    obtain ⟨xX,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨Q⟩ := component G X Y xY freeInner dl dr x xX
    have mem : y∈row G Y x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans e⟩
    exact ⟨x,Q,Q.left_rows _ Q.anchor ▸ mem⟩
  have same (T : Finset (Fin n)) (hT : T∈P) : (X.filter (fun x=>row G Y x=T)).card=3 := by
    obtain ⟨a,Q,rfl⟩ := real T hT
    have eq : (X.filter (fun x=>row G Y x=Q.right))=Q.left := by
      ext x
      refine ⟨fun h=>?_,fun h=>Finset.mem_filter.mpr ⟨Q.left_sub h,Q.left_rows x h⟩⟩
      obtain ⟨xX,hr⟩ := Finset.mem_filter.mp h
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<Q.right.card by have := Q.right_size;omega)
      have atY : y∈row G Y x := hr.symm ▸ hy
      have atX : x∈row G X y := Finset.mem_filter.mpr ⟨xX,(G.symm _ _).trans (Finset.mem_filter.mp atY).2⟩
      exact Q.right_rows y hy ▸ atX
    rw [eq,Q.left_size]
  have partition : P.biUnion id=Y := by
    ext y
    refine ⟨fun h=>?_,fun hy=>?_⟩
    · obtain ⟨T,hT,dy⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_,Q,eq⟩ := real T hT
      exact Q.right_sub (eq.symm ▸ dy)
    obtain ⟨a,Q,mem⟩ := cover y hy
    exact Finset.mem_biUnion.mpr ⟨Q.right,Finset.mem_image.mpr ⟨a,Q.left_sub Q.anchor,Q.left_rows _ Q.anchor⟩,mem⟩
  have disj : (↑P : Set (Finset (Fin n))).PairwiseDisjoint id := by
    apply Finset.pairwiseDisjoint_iff.mpr
    intro T hT U hU meet
    obtain ⟨y,hy⟩ := meet
    obtain ⟨a,Q,eq⟩ := real T hT
    obtain ⟨b,C,eq'⟩ := real U hU
    have yt := eq.symm ▸ (Finset.mem_inter.mp hy).1
    have yu := eq'.symm ▸ (Finset.mem_inter.mp hy).2
    have leftEq : Q.left=C.left := (Q.right_rows y yt).symm.trans (C.right_rows y yu)
    exact eq.symm.trans ((Q.left_rows a Q.anchor).symm.trans ((C.left_rows a (leftEq ▸ Q.anchor)).trans eq'))
  have sx : X.card=3*P.card := by
    have fiber := Finset.sum_fiberwise_of_maps_to (s:=X) (t:=P) (g:=row G Y)
      (fun a h=>Finset.mem_image.mpr ⟨a,h,rfl⟩) (fun _=>(1:Nat))
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at fiber
    rw [Finset.sum_congr rfl same,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at fiber
    exact fiber.symm
  have sy : 3*P.card≤Y.card := by
    have blocks : Y.card=∑ T∈P,T.card := by
      have split := Finset.sum_biUnion (f:=fun _:Fin n=>(1:Nat)) disj
      simpa only [partition,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,id_eq] using split
    rw [blocks]
    have low := Finset.sum_le_sum (s:=P) (f:=fun _=>3) (g:=Finset.card) (fun T hT=>by
      obtain ⟨_,Q,rfl⟩ := real T hT
      exact Q.right_size)
    simpa [Nat.mul_comm] using low
  have cross : directed G X Y=3*Y.card := by
    rw [symmetric G X Y,directed_rows]
    have count (y : Fin n) (hy : y∈Y) : (row G X y).card=3 := by
      obtain ⟨a,Q,mem⟩ := cover y hy
      rw [Q.right_rows _ mem,Q.left_size]
    rw [Finset.sum_congr rfl count,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  exact ⟨P.card,sx,sy,cross,whole_light apart xSub ySub free avoid room P disj partition real,cover⟩

#print axioms paid
end Erdos556External.C13SixCoreGroups

