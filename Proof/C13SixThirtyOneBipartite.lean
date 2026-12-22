module
import all C13SixDenseThirtyBudget
import all C13SixGoodAnchorSlots
import all C13SixThirtyFastArithmetic

/-! Christian Hissibini, private. Exclude a thirty-one-vertex
exterior with at least 227 edges. Its actual bipartition supplies
enough prescribed paths to pay the clique and return contacts. -/
namespace Erdos556External.C13SixThirtyOneBipartite

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SixGoodCut C13SixGoodCutContacts C13BipartiteDefects
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixOffRows C13CliqueSixLongBudget C13SixThirtyFastArithmetic
open C13CliqueSixPathContacts (ends)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem chosen_mark_no_live {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6) (long : 11≤M.length)
    (fresh : ∀ x∈W,x∉Set.range f) {x y : Fin n} (hx : x∈good C) (hy : y∈good C) (ne : x≠y)
    (many : 2≤(attachments G f y).card) : (attachments G f x).card=0 := by
  by_contra! has
  obtain ⟨b,a,apart,last,first⟩ := distinct_labels many (show 0<(attachments G f x).card by omega)
  exact apart (common_anchor C M long fresh hx hy ne first last).symm

private theorem fresh_label {x : Fin n} (many : 2≤(attachments G f x).card) (a : Fin 6) :
    ∃ b,b≠a ∧ G.adj x (f b)=true := by
  obtain ⟨b,mem,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 6)).card<(attachments G f x).card by simp;omega)
  exact ⟨b,by simpa using out,attached mem⟩

private theorem chosen_mark_no_contact {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6)
    (long : 11≤M.length) (brief : M.length≤13)
    (fresh : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y : Fin n} (hx : x∈good C) (hy : y∈good C) (ne : x≠y)
    (many : 2≤(attachments G f y).card) : slots M x=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨i,val,edge⟩ := (witnessed M x j).mp hj
  let P := M.route.path
  have forbid {k b : Nat} {s : Fin n} {a : Fin 6}
      (on : On (relation G) b s (P.vertex i) (Set.range P.vertex))
      (ha : G.adj s (f a)=true)
      (next : On (relation G) k x y (↑W : Set (Fin n)))
      (lo : 6≤b+1+k) (hi : b+1+k<M.length) : False := by
    obtain ⟨c,diff,yc⟩ := fresh_label many a
    have dis : Disjoint (Set.range P.vertex) (↑W : Set (Fin n)) :=
      Set.disjoint_left.mpr (fun z hz hW=>off z hW hz)
    let whole := connect on next dis ((G.symm _ _).trans edge)
    have none (i : Fin (b+1+k+1)) : whole.path.vertex i∉Set.range f := by
      rcases whole.contained i with ⟨a,eq⟩|away
      · exact eq ▸ M.route.exterior a
      exact fresh _ away
    have tooShort := M.minimal (b+1+k) lo ⟨s,y,a,c,diff.symm,ha,yc,whole.path,none⟩
    omega
  have test {b : Nat} {s : Fin n} {a : Fin 6}
      (short : 2*b≤M.length)
      (on : On (relation G) b s (P.vertex i) (Set.range P.vertex))
      (ha : G.adj s (f a)=true) : False := by
    by_cases close : b≤2
    · rcases routes C hx hy ne (by decide : 1≤3) (by decide) with even|odd
      · obtain ⟨q⟩ := even
        exact forbid (k:=6) on ha q (by omega) (by omega)
      obtain ⟨q⟩ := odd
      exact forbid (k:=7) on ha q (by omega) (by omega)
    rcases routes C hx hy ne (by decide : 1≤1) (by decide) with even|odd
    · obtain ⟨q⟩ := even
      exact forbid (k:=2) on ha q (by omega) (by omega)
    obtain ⟨q⟩ := odd
    exact forbid (k:=3) on ha q (by omega) (by omega)
  by_cases near : 2*i.val≤M.length
  · let cut := segment P 0 i (Nat.zero_le _)
    let on : On (relation G) i.val M.route.x (P.vertex i) (Set.range P.vertex) :=
      ⟨cut.path.reframe P.first rfl,fun u=>by obtain ⟨k,_,_,eq⟩ := cut.contained u;exact ⟨k,eq⟩⟩
    exact test near on M.route.first
  let cut := segment P i (Fin.last M.length) (Nat.le_of_lt_succ i.isLt)
  let on : On (relation G) (M.length-i.val) M.route.y (P.vertex i) (Set.range P.vertex) :=
    ⟨cut.path.reverse.reframe P.last rfl,fun u=>by
      obtain ⟨k,_,_,eq⟩ := cut.contained u.rev
      exact ⟨k,eq⟩⟩
  exact test (by omega) on M.route.last

private def lowerGood (a b e : Nat) : Nat := a-(a*b-e)/((b-6)/2+1)

private theorem geometry : ∀ a : Fin 32,∀ e : Fin 241,227≤e.val→e.val≤a.val*(31-a.val)→
    let b := 31-a.val
    max 6 ((a.val-6)/2+2)≤lowerGood a.val b e.val ∧
    max 6 ((b-6)/2+2)≤lowerGood b a.val e.val ∧
    6≤b-2*((b-6)/2) ∧ 6≤a.val-2*((a.val-6)/2) ∧
    1≤lowerGood a.val b e.val+lowerGood b a.val e.val := by decide +kernel

private theorem finalTable : ∀ a : Fin 32,∀ e : Fin 241,227≤e.val→e.val≤a.val*(31-a.val)→
    let b := 31-a.val
    let x := lowerGood a.val b e.val
    let y := lowerGood b a.val e.val
    let g := x+y
    ∀ h : Fin 32,∀ j : Fin 3,
      (h.val+g≤31→
        fixed 11 h.val j.val 5+e.val+(128-g)<392 ∧
        fixed 11 h.val j.val 5+e.val+(128-min x y-(if j.val=2 then 3 else 1)*(g-1))<392) ∧
      (h.val+g≤32→fixed 11 h.val j.val 5+e.val+(4*(31-(g-1))+4)<392) := by decide +kernel

private theorem cliqueLoss {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6)
    (long : 11≤M.length) (fresh : ∀ x∈W,x∉Set.range f) (avoid : ¬G.ContainsCycle 13) :
    let U := W.filter (fun x=>0<(attachments G f x).card)
    U.card+min (kept G C.A C.B C.t).card (kept G C.B C.A C.s).card≤W.card := by
  classical
  intro U
  let A := kept G C.A C.B C.t
  let B := kept G C.B C.A C.s
  have aW : A⊆W := fun _ h=>good_subset C (Finset.mem_union_left B h)
  have bW : B⊆W := fun _ h=>good_subset C (Finset.mem_union_right A h)
  have uW : U⊆W := Finset.filter_subset _ _
  have apart : Disjoint A U ∨ Disjoint B U := by
    by_cases left : Disjoint A U
    · exact Or.inl left
    rw [Finset.disjoint_left] at left
    push Not at left
    obtain ⟨x,xA,xU⟩ := left
    right
    apply Finset.disjoint_left.mpr
    intro y yB yU
    exact opposite_live_impossible C M long fresh avoid xA yB
      (Finset.mem_filter.mp xU).2 (Finset.mem_filter.mp yU).2
  change U.card+min A.card B.card≤W.card
  rcases apart with a|b
  · have total := Finset.card_union_of_disjoint a
    have fit := Finset.card_le_card (Finset.union_subset aW uW)
    have := min_le_left A.card B.card
    omega
  have total := Finset.card_union_of_disjoint b
  have fit := Finset.card_le_card (Finset.union_subset bW uW)
  have := min_le_right A.card B.card
  omega

theorem excludes {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n)) (size : W.card=31)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (len : M.length=11)
    (dense : 227≤G.edgeCountIn W.toList) (capE : G.edgeCountIn W.toList≤240)
    (floor : 392≤fixed 11 (marked G f W).card (ends M) 5+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList) :
    False := by
  classical
  let tag : Fin W.card ↪ Fin n :=
    ⟨fun i=>(W.equivFin.symm i).val,fun _ _ eq=>W.equivFin.symm.injective (Subtype.ext eq)⟩
  have tagMem (i : Fin W.card) : tag i∈W := (W.equivFin.symm i).property
  have tagOnto (x : Fin n) (hx : x∈W) : ∃ i,tag i=x :=
    ⟨W.equivFin ⟨x,hx⟩,congrArg Subtype.val (W.equivFin.symm_apply_apply ⟨x,hx⟩)⟩
  let F := G.induced tag tag.injective
  have money : F.edgeCount=G.edgeCountIn W.toList := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced tag tag.injective]
    apply G.edgeCountIn_perm
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) W.nodup_toList).mpr
    simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
    exact fun x=>⟨fun ⟨i,eq⟩=>eq ▸ tagMem i,tagOnto x⟩
  have bip : (relation F).Bipartite := by
    by_contra notBip
    have avoidF : ¬F.ContainsCycle 13 := by
      rintro ⟨w,inj,edges⟩
      exact avoid ⟨tag∘w,tag.injective.comp inj,edges⟩
    have limit := C13CliqueSevenNonBipartite.paid F (by omega) (by omega) notBip avoidF
    rw [money,size] at limit
    have eq : C13CliqueSevenNonBipartite.cap 31=226 := by decide +kernel
    omega
  obtain ⟨p,proper⟩ := bip
  let A := (side p true).map tag
  let B := (side p false).map tag
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,eq'⟩ := Finset.mem_map.mp hy
    have ij := tag.injective (eq.trans eq'.symm)
    subst j
    have a := (member p true i).mp hi
    have b := (member p false i).mp hj
    simp [a] at b
  have cover : A∪B=W := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro (h|h)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact tagMem i
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact tagMem i
    intro hx
    obtain ⟨i,rfl⟩ := tagOnto x hx
    cases eq : p i
    · exact Or.inr (Finset.mem_map.mpr ⟨i,(member p false i).mpr eq,rfl⟩)
    exact Or.inl (Finset.mem_map.mpr ⟨i,(member p true i).mpr eq,rfl⟩)
  have quiet (c : Bool) : ∀ x∈(side p c).map tag,∀ y∈(side p c).map tag,G.adj x y≠true := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact independent (relation F) p proper c i hi j hj e
  have edges := (denseThirtyCross%) G apart cover (quiet true) (quiet false)
  have upper : directed G A B≤A.card*B.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=A) (fun x (_ : x∈A)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) B))).trans_eq (by simp)
  have width := Finset.card_union_of_disjoint apart
  rw [cover,size] at width
  have eqB : B.card=31-A.card := by omega
  let t := ((31-A.card)-6)/2
  let s := (A.card-6)/2
  let e := G.edgeCountIn W.toList
  have eqD : totalDefect G B A=totalDefect G A B := by
    unfold totalDefect
    rw [symmetric G B A,Nat.mul_comm B.card]
  have dLeft : totalDefect G A B=A.card*B.card-e := by unfold totalDefect;rw [←edges]
  have dRight : totalDefect G B A=B.card*A.card-e := by rw [Nat.mul_comm B.card,eqD,dLeft]
  have aFit : A.card<32 := by omega
  have eFit : e<241 := by change e≤240 at capE;omega
  have eCap : e≤A.card*(31-A.card) := by
    change G.edgeCountIn W.toList≤A.card*(31-A.card)
    rwa [edges,←eqB]
  have dLeftBound : lowerGood A.card B.card e≤(kept G A B t).card := by
    have pay := C13SixGoodCut.size G A B t
    rw [dLeft] at pay
    unfold lowerGood
    rw [←show t=(B.card-6)/2 by unfold t;rw [eqB]]
    exact pay
  have dRightBound : lowerGood B.card A.card e≤(kept G B A s).card := by
    simpa only [lowerGood,dRight,s] using C13SixGoodCut.size G B A s
  obtain ⟨lRoom,rRoom,lNear,rNear,positive⟩ := geometry ⟨A.card,aFit⟩ ⟨e,eFit⟩ dense eCap
  change max 6 (s+2)≤lowerGood A.card (31-A.card) e at lRoom
  change max 6 (t+2)≤lowerGood (31-A.card) A.card e at rRoom
  change 6≤(31-A.card)-2*t at lNear
  change 6≤A.card-2*s at rNear
  change 1≤lowerGood A.card (31-A.card) e+lowerGood (31-A.card) A.card e at positive
  rw [←eqB] at lRoom rRoom lNear positive
  let C : Cut G W := ⟨A,B,apart,cover,t,s,lRoom.trans dLeftBound,rRoom.trans dRightBound,lNear,rNear⟩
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
    have fit := Finset.card_le_card (Finset.union_subset (good_subset C) (hU.trans uW))
    omega
  have tested := finalTable ⟨A.card,aFit⟩ ⟨e,eFit⟩ dense eCap ⟨H.card,hFit⟩
    ⟨j,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩
  change
    (H.card+(lowerGood A.card (31-A.card) e+lowerGood (31-A.card) A.card e)≤31→
      fixed 11 H.card j 5+e+(128-(lowerGood A.card (31-A.card) e+lowerGood (31-A.card) A.card e))<392 ∧
      fixed 11 H.card j 5+e+(128-min (lowerGood A.card (31-A.card) e) (lowerGood (31-A.card) A.card e)-
          (if j=2 then 3 else 1)*(lowerGood A.card (31-A.card) e+lowerGood (31-A.card) A.card e-1))<392) ∧
    (H.card+(lowerGood A.card (31-A.card) e+lowerGood (31-A.card) A.card e)≤32→
      fixed 11 H.card j 5+e+(4*(31-(lowerGood A.card (31-A.card) e+lowerGood (31-A.card) A.card e-1))+4)<392) at tested
  rw [←eqB] at tested
  have test : (H.card+g≤31→fixed 11 H.card j 5+e+(128-g)<392 ∧
      fixed 11 H.card j 5+e+(128-m-(if j=2 then 3 else 1)*(g-1))<392) ∧
    (H.card+g≤32→fixed 11 H.card j 5+e+(4*(31-(g-1))+4)<392) := by
    constructor
    · intro fit
      obtain ⟨a,b⟩ := tested.1 (by change H.card+(_+_)≤31 at fit;omega)
      exact ⟨a,b⟩
    intro fit
    exact tested.2 (by change H.card+(_+_)≤32 at fit;omega)
  change 392≤fixed 11 H.card j 5+cost+e at floor
  by_cases hasMarked : ∃ y∈good C,y∈H
  · obtain ⟨y,yGood,yMarked⟩ := hasMarked
    let Z := (good C).erase y
    let R := W\Z
    have zW : Z⊆W := (Finset.erase_subset _ _).trans (good_subset C)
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
      exact ⟨by rw [chosen_mark_no_contact C M long brief out off vGood yGood ne many,Finset.card_empty],
        chosen_mark_no_live C M long out vGood yGood ne many⟩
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
  obtain ⟨allQuiet,singleLive⟩ := test.1 (hSmall noMark)
  by_cases absent : Disjoint (good C) U
  · have total := Finset.card_union_of_disjoint absent
    have fit := Finset.card_le_card (Finset.union_subset (good_subset C) uW)
    have rowBound := C13SixFourExcess.paid M long W out off
    change rows W≤3*W.card+4 at rowBound
    omega
  rw [Finset.disjoint_left] at absent
  push Not at absent
  obtain ⟨y,yGood,yU⟩ := absent
  obtain ⟨a,ay⟩ := Finset.card_pos.mp (Finset.mem_filter.mp yU).2
  let Z := (good C).erase y
  let R := W\Z
  have zW : Z⊆W := (Finset.erase_subset _ _).trans (good_subset C)
  have rW : R⊆W := Finset.sdiff_subset
  have apart : Disjoint Z R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : Z∪R=W := Finset.union_sdiff_of_subset zW
  have zCount : Z.card+1=(good C).card := Finset.card_erase_add_one yGood
  have rCount := Finset.card_union_of_disjoint apart
  rw [cover,size] at rCount
  have point : ∀ x∈Z,(slots M x).card≤(if j=2 then 0 else 2) := by
    intro x hx
    obtain ⟨ne,xG⟩ := Finset.mem_erase.mp hx
    exact C13SixGoodAnchorSlots.bound C M len clique out off avoid xG yGood ne (attached ay)
  have sum := Finset.sum_le_sum (s:=Z) point
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  change rows Z≤Z.card*(if j=2 then 0 else 2) at sum
  have rowLeft := C13SixFourExcess.paid M long R (fun x hx=>out x (rW hx)) (fun x hx=>off x (rW hx))
  change rows R≤3*R.card+4 at rowLeft
  have rowSplit : rows W=rows Z+rows R := by unfold rows;rw [←cover,Finset.sum_union apart]
  have firstBound := cliqueLoss C M long out avoid
  change U.card+min (kept G A B t).card (kept G B A s).card≤W.card at firstBound
  have minGood : m≤min (kept G A B t).card (kept G B A s).card := min_le_min dLeftBound dRightBound
  have paid : cost+m+(if j=2 then 3 else 1)*(g-1)≤128 := by
    by_cases double : j=2
    · simp [double] at sum ⊢
      omega
    simp [double] at sum ⊢
    omega
  omega

#print axioms excludes
end Erdos556External.C13SixThirtyOneBipartite
