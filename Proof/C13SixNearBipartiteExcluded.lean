module
public meta import Lean.PrivateName
import all C13SixCutMarkBound

/-! Christian Hissibini, private. Exclude a nearly spanning
dense bipartite remainder from the actual six-clique branch. -/
namespace Erdos556External.C13SixNearBipartiteExcluded

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SixGoodCut C13SixGoodCutContacts C13BipartiteDefects
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open C13CliqueSixOffRows C13CliqueSixLongBudget C13SixThirtyFastArithmetic
open C13CliqueSixPathContacts (ends)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "markNoContact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixThirtyOneBipartite
    `Erdos556External.C13SixThirtyOneBipartite.chosen_mark_no_contact))

macro "markNoLive%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixThirtyOneBipartite
    `Erdos556External.C13SixThirtyOneBipartite.chosen_mark_no_live))

macro "markCliqueLoss%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixThirtyOneBipartite
    `Erdos556External.C13SixThirtyOneBipartite.cliqueLoss))

macro "nearBipSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

private def lowerGood (a b e : Nat) : Nat := a-(a*b-e)/((b-6)/2+1)

private theorem geometry : ∀ i : Fin 2,∀ a : Fin 32,∀ q : Fin 18,
    let b := 30+i.val-a.val
    let e := 209+q.val
    e≤a.val*b →
    max 6 ((a.val-6)/2+2)≤lowerGood a.val b e ∧
    max 6 ((b-6)/2+2)≤lowerGood b a.val e ∧
    6≤b-2*((b-6)/2) ∧ 6≤a.val-2*((a.val-6)/2) ∧
    1≤lowerGood a.val b e+lowerGood b a.val e := by decide +kernel

private def comparison (i : Fin 2) (a e h j : Nat) : Prop :=
  let b := 30+i.val-a
  let x := lowerGood a b e
  let y := lowerGood b a e
  let g := x+y
  let m := min x y
  let ew := if i=0 then 226 else e
  (h+g≤31→(h-(31-(30+i.val))-1)*(m-1)≤2*(a*b-e)→
      fixed 11 h j 5+ew+(128-g)<392 ∧
      fixed 11 h j 5+ew+(128-m-(if j=2 then 3 else 1)*(g-1))<392) ∧
    (h+g≤32→fixed 11 h j 5+ew+(4*(31-(g-1))+4)<392)

private instance (i : Fin 2) (a e h j : Nat) : Decidable (comparison i a e h j) := by
  unfold comparison
  infer_instance

private theorem finalTable : ∀ i : Fin 2,∀ a : Fin 32,∀ q : Fin 18,
    209+q.val≤a.val*(30+i.val-a.val)→
    ∀ h : Fin 32,∀ j : Fin 3,comparison i a.val (209+q.val) h.val j.val := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (W S A B : Finset (Fin n)) (size : W.card=31)
    (sub : S⊆W) (almost : S.card=30 ∨ S.card=31)
    (apart : Disjoint A B) (cover : A∪B=S)
    (quietA : ∀ x∈A,∀ y∈A,G.adj x y≠true) (quietB : ∀ x∈B,∀ y∈B,G.adj x y≠true)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (len : M.length=11)
    (dense : 209≤G.edgeCountIn S.toList) (capE : G.edgeCountIn W.toList≤226)
    (floor : 392≤fixed 11 (marked G f W).card (ends M) 5+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    False := by
  classical
  let sOut : ∀ x∈S,x∉Set.range f := fun x hx=>out x (sub hx)
  let sOff : ∀ x∈S,x∉Set.range M.route.path.vertex := fun x hx=>off x (sub hx)
  have edges := (denseThirtyCross%) G apart cover quietA quietB
  have width := Finset.card_union_of_disjoint apart
  rw [cover] at width
  have fit : S.card≤31 := by have := Finset.card_le_card sub;omega
  have lower : 30≤S.card := by rcases almost with h|h <;> omega
  let i : Fin 2 := ⟨S.card-30,by omega⟩
  have sExact : 30+i.val=S.card := by change 30+(S.card-30)=S.card;omega
  have eqB : B.card=S.card-A.card := by omega
  let t := (B.card-6)/2
  let s := (A.card-6)/2
  let e := G.edgeCountIn S.toList
  let eW := G.edgeCountIn W.toList
  have eLe : e≤eW := by
    have dis : Disjoint S (W\S) := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
    have eq := (nearBipSplit%) G S (W\S) dis
    rw [Finset.union_sdiff_of_subset sub] at eq
    change eW=e+_+_ at eq
    omega
  have eExact : 209+(e-209)=e := by change 209≤e at dense;omega
  have dLeft : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←edges]
  have dRight : totalDefect G B A=B.card*A.card-e := by
    unfold totalDefect
    rw [symmetric G B A,←edges]
  have aFit : A.card<32 := by omega
  have eCap : e≤A.card*B.card := by
    change G.edgeCountIn S.toList≤A.card*B.card
    rw [edges,C13CliqueTenRowLedger.directed_rows]
    exact (Finset.sum_le_sum (s:=A) (fun x (_ : x∈A)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) B))).trans_eq (by simp)
  have dLeftBound : lowerGood A.card B.card e≤(kept G A B t).card := by
    simpa only [lowerGood,dLeft,t] using C13SixGoodCut.size G A B t
  have dRightBound : lowerGood B.card A.card e≤(kept G B A s).card := by
    simpa only [lowerGood,dRight,s] using C13SixGoodCut.size G B A s
  obtain ⟨lRoom,rRoom,lNear,rNear,positive⟩ := geometry i ⟨A.card,aFit⟩ ⟨e-209,by omega⟩
    (by simpa only [eExact,sExact,←eqB] using eCap)
  change max 6 (s+2)≤lowerGood A.card (30+i.val-A.card) (209+(e-209)) at lRoom
  change max 6 ((30+i.val-A.card-6)/2+2)≤lowerGood (30+i.val-A.card) A.card (209+(e-209)) at rRoom
  change 6≤(30+i.val-A.card)-2*((30+i.val-A.card-6)/2) at lNear
  change 6≤A.card-2*s at rNear
  change 1≤lowerGood A.card (30+i.val-A.card) (209+(e-209))+
    lowerGood (30+i.val-A.card) A.card (209+(e-209)) at positive
  rw [sExact,←eqB,eExact] at lRoom rRoom positive
  rw [sExact,←eqB] at lNear
  let C : Cut G S := ⟨A,B,apart,cover,t,s,lRoom.trans dLeftBound,rRoom.trans dRightBound,lNear,rNear⟩
  let g := lowerGood A.card B.card e+lowerGood B.card A.card e
  let m := min (lowerGood A.card B.card e) (lowerGood B.card A.card e)
  let H := marked G f W
  let j := ends M
  let U := W.filter (fun x=>0<(attachments G f x).card)
  let rows (S : Finset (Fin n)) := ∑ x∈S,(slots M x).card
  let firsts (S : Finset (Fin n)) := (S.filter (fun x=>0<(attachments G f x).card)).card
  let cost := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
  have long : 11≤M.length := by omega
  have brief : M.length≤13 := by omega
  have uW : U⊆W := Finset.filter_subset _ _
  have hU : H⊆U := by
    intro x hx
    obtain ⟨xW,many⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨xW,by omega⟩
  have exactCost : cost=rows W+U.card := by
    simp only [cost,rows,U,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have gLower : g≤(good C).card := by
    unfold g good
    change _≤(kept G A B t∪kept G B A s).card
    have dis : Disjoint (kept G A B t) (kept G B A s) :=
      apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_union_of_disjoint dis]
    exact Nat.add_le_add dLeftBound dRightBound
  have gPositive : 1≤g := positive
  have hFit : H.card<32 := by
    have := Finset.card_le_card (hU.trans uW)
    omega
  have hSmall : ∀ dis : Disjoint (good C) H,H.card+g≤31 := by
    intro dis
    have sum := Finset.card_union_of_disjoint dis
    have fit := Finset.card_le_card (Finset.union_subset ((good_subset C).trans sub) (hU.trans uW))
    omega
  have hNum := finalTable i ⟨A.card,aFit⟩ ⟨e-209,by omega⟩
    (by simpa only [eExact,sExact,←eqB] using eCap) ⟨H.card,hFit⟩
    ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩
  have realBound : eW≤(if i=0 then 226 else e) := by
    by_cases eq : i=0
    · simpa [eq] using capE
    have equal : S.card=W.card := by
      have iVal : i.val=1 := by
        have lt := i.isLt
        have ne : i.val≠0 := fun h=>eq (Fin.ext h)
        omega
      omega
    have eqSet := Finset.eq_of_subset_of_card_le sub (by omega : W.card≤S.card)
    simp only [ite_eq_right eq, e, eW, eqSet, le_refl]
  change comparison i A.card (209+(e-209)) H.card j at hNum
  unfold comparison at hNum
  simp only [eExact,sExact,←eqB] at hNum
  have test : (H.card+g≤31→(H.card-(31-S.card)-1)*(m-1)≤2*(A.card*B.card-e)→
      fixed 11 H.card j 5+eW+(128-g)<392 ∧
      fixed 11 H.card j 5+eW+(128-m-(if j=2 then 3 else 1)*(g-1))<392) ∧
    (H.card+g≤32→fixed 11 H.card j 5+eW+(4*(31-(g-1))+4)<392) := by
    constructor
    · intro room debit
      obtain ⟨a,b⟩ := hNum.1 room debit
      exact ⟨(Nat.add_le_add_right (Nat.add_le_add_left realBound _) _).trans_lt a,
        (Nat.add_le_add_right (Nat.add_le_add_left realBound _) _).trans_lt b⟩
    intro room
    exact (Nat.add_le_add_right (Nat.add_le_add_left realBound _) _).trans_lt (hNum.2 room)
  change 392≤fixed 11 H.card j 5+cost+eW at floor
  by_cases hasMarked : ∃ y∈good C,y∈H
  · obtain ⟨y,yGood,yMarked⟩ := hasMarked
    let Z := (good C).erase y
    let R := W\Z
    have zW : Z⊆W := (Finset.erase_subset _ _).trans ((good_subset C).trans sub)
    have rW : R⊆W := Finset.sdiff_subset
    have apart : Disjoint Z R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
    have cover : Z∪R=W := Finset.union_sdiff_of_subset zW
    have zCount : Z.card+1=(good C).card := Finset.card_erase_add_one yGood
    have rCount := Finset.card_union_of_disjoint apart
    rw [cover,size] at rCount
    have lost (v : Fin n) (hv : v∈Z) :
        (slots M v).card=0 ∧ (attachments G f v).card=0 := by
      obtain ⟨ne,vGood⟩ := Finset.mem_erase.mp hv
      have many := (Finset.mem_filter.mp yMarked).2
      exact ⟨by rw [(markNoContact%) C M long brief sOut sOff vGood yGood ne many,Finset.card_empty],
        (markNoLive%) C M long sOut vGood yGood ne many⟩
    have noLive : Disjoint Z H := Finset.disjoint_left.mpr (fun v hz hm=>by
      have empty := (lost v hz).2
      have many := (Finset.mem_filter.mp hm).2
      omega)
    have jointly := Finset.card_union_of_disjoint noLive
    have fit := Finset.card_le_card (Finset.union_subset zW (hU.trans uW))
    have certificate := test.2 (by omega)
    let charge (x : Fin n) := (slots M x).card+(if 0<(attachments G f x).card then 1 else 0)
    have zero : (∑ x∈Z,charge x)=0 := by
      apply Finset.sum_eq_zero
      intro v hv
      unfold charge
      rw [(lost v hv).1,(lost v hv).2]
      decide
    have shift : cost=∑ x∈R,charge x := by
      change (∑ x∈W,charge x)=_
      rw [←cover,Finset.sum_union apart,zero,Nat.zero_add]
    have total := C13SixFourExcess.paid M long R (fun x hx=>out x (rW hx)) (fun x hx=>off x (rW hx))
    have feeCap : cost≤4*R.card+4 := by
      rw [shift]
      have le := Finset.card_le_card (Finset.filter_subset (fun x=>0<(attachments G f x).card) R)
      unfold charge
      simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
      omega
    omega
  have noMark : Disjoint (good C) H := Finset.disjoint_left.mpr (fun y yG yH=>hasMarked ⟨y,yG,yH⟩)
  have bound := C13SixCutMarkBound.paid C sub M long out noMark
    ((min_le_left _ _).trans dLeftBound) ((min_le_right _ _).trans dRightBound)
  rw [dLeft,size] at bound
  obtain ⟨allQuiet,singleLive⟩ := test.1 (hSmall noMark) bound
  by_cases absent : Disjoint (good C) U
  · have total := Finset.card_union_of_disjoint absent
    have fit := Finset.card_le_card (Finset.union_subset ((good_subset C).trans sub) uW)
    have rowBound := C13SixFourExcess.paid M long W out off
    change rows W≤3*W.card+4 at rowBound
    omega
  rw [Finset.disjoint_left] at absent
  push Not at absent
  obtain ⟨y,yGood,yU⟩ := absent
  obtain ⟨a,ay⟩ := Finset.card_pos.mp (Finset.mem_filter.mp yU).2
  let Z := (good C).erase y
  let R := W\Z
  have zW : Z⊆W := (Finset.erase_subset _ _).trans ((good_subset C).trans sub)
  have rW : R⊆W := Finset.sdiff_subset
  have apart : Disjoint Z R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : Z∪R=W := Finset.union_sdiff_of_subset zW
  have zCount : Z.card+1=(good C).card := Finset.card_erase_add_one yGood
  have rCount := Finset.card_union_of_disjoint apart
  rw [cover,size] at rCount
  have point : ∀ x∈Z,(slots M x).card≤(if j=2 then 0 else 2) := by
    intro x hx
    obtain ⟨ne,xG⟩ := Finset.mem_erase.mp hx
    exact C13SixGoodAnchorSlots.bound C M len clique sOut sOff avoid xG yGood ne (attached ay)
  have sum := Finset.sum_le_sum (s:=Z) point
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  change rows Z≤Z.card*(if j=2 then 0 else 2) at sum
  have rowLeft := C13SixFourExcess.paid M long R (fun x hx=>out x (rW hx)) (fun x hx=>off x (rW hx))
  change rows R≤3*R.card+4 at rowLeft
  have rowSplit : rows W=rows Z+rows R := by unfold rows;rw [←cover,Finset.sum_union apart]
  let U' := S.filter (fun x=>0<(attachments G f x).card)
  have firstBoundS := (markCliqueLoss%) C M long sOut avoid
  change U'.card+min (kept G A B t).card (kept G B A s).card≤S.card at firstBoundS
  have uSub : U'⊆U := Finset.filter_subset_filter _ sub
  have countU : (U\U').card=U.card-U'.card := Finset.card_sdiff_of_subset uSub
  have noExtras : U\U'⊆W\S := by
    intro x hx
    obtain ⟨inU,noU'⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨inW,live⟩ := Finset.mem_filter.mp inU
    exact Finset.mem_sdiff.mpr ⟨inW,fun inS=>noU' (Finset.mem_filter.mpr ⟨inS,live⟩)⟩
  have outside := Finset.card_le_card noExtras
  rw [countU,Finset.card_sdiff_of_subset sub,size] at outside
  have fitU := Finset.card_le_card uSub
  have firstBound : U.card+min (kept G A B t).card (kept G B A s).card≤W.card := by omega
  have minGood : m≤min (kept G A B t).card (kept G B A s).card := min_le_min dLeftBound dRightBound
  have paid : cost+m+(if j=2 then 3 else 1)*(g-1)≤128 := by
    by_cases double : j=2
    · simp [double] at sum ⊢
      omega
    simp [double] at sum ⊢
    omega
  omega

#print axioms excludes
end Erdos556External.C13SixNearBipartiteExcluded
