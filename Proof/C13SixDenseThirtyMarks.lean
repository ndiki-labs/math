module
public meta import Lean.PrivateName
import all C13SixDenseThirtyBudget

/-! Christian Hissibini, private. On a dense thirty-vertex exterior,
few vertices are excluded when selecting prescribed paths. If a
marked vertex is selected, every other selected vertex loses its
first attachment to the clique. -/
namespace Erdos556External.C13SixDenseThirtyMarks

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13SixGoodCut C13SixGoodCutContacts C13BipartiteDefects
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixOffRows
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "denseThirtyRoom%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixDenseThirtyBudget
    `Erdos556External.C13SixDenseThirtyBudget.room_of_deficit))

def tierOf (e : Nat) : Fin 3 := if e≤215 then 0 else if e≤220 then 1 else 2

def tierCeiling (i : Fin 3) : Nat := ![215,220,225] i

def tierDebit (i : Fin 3) : Nat := ![25,27,29] i

theorem tier_bound {e : Nat} (edge : e≤225) : e≤tierCeiling (tierOf e) := by
  unfold tierOf
  split
  · assumption
  split
  · assumption
  exact edge

private def cutoff (i : Fin 3) : Nat := ![212,216,221] i

private def keptMinimum (i : Fin 3) : Nat := ![26,28,30] i

private theorem retained : ∀ i : Fin 3,∀ a : Fin 31,cutoff i≤a.val*(30-a.val) →
    let b := 30-a.val
    let t := (b-6)/2
    let s := (a.val-6)/2
    let d := a.val*b-cutoff i
    keptMinimum i≤(a.val-d/(t+1))+(b-d/(s+1)) := by decide +kernel

theorem paid {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}
    (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n)) (size : W.card=30)
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) (dense : 212≤G.edgeCountIn W.toList)
    (glued : 3≤(C13CliqueSixLongBudget.marked G f W).card) :
    ((C13CliqueSixLongBudget.marked G f W).card≤4 ∧ G.edgeCountIn W.toList≤215) ∨
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+tierDebit (tierOf (G.edgeCountIn W.toList))≤4*W.card+4 := by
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
    have eq : C13CliqueSevenNonBipartite.cap 30=211 := by decide +kernel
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
  have eqB : B.card=30-A.card := by omega
  let t := ((30-A.card)-6)/2
  let s := (A.card-6)/2
  let d := A.card*B.card-212
  have equal : totalDefect G B A=totalDefect G A B := by
    unfold totalDefect
    rw [symmetric G B A,Nat.mul_comm B.card]
  have fewer : totalDefect G A B≤d := by
    unfold totalDefect d
    exact Nat.sub_le_sub_left (edges ▸ dense) _
  have width212 : 212≤A.card*(30-A.card) := by rw [←eqB];omega
  have bound := (denseThirtyRoom%) ⟨A.card,by omega⟩ width212
  have left : A.card-d/(t+1)≤(kept G A B t).card := by
    have found := C13SixGoodCut.size G A B t
    exact (Nat.sub_le_sub_left (Nat.div_le_div_right fewer) _).trans found
  have right : B.card-d/(s+1)≤(kept G B A s).card := by
    have found := C13SixGoodCut.size G B A s
    rw [equal] at found
    exact (Nat.sub_le_sub_left (Nat.div_le_div_right fewer) _).trans found
  change max 6 (s+2)≤A.card-(A.card*(30-A.card)-212)/(t+1) ∧
    max 6 (t+2)≤(30-A.card)-(A.card*(30-A.card)-212)/(s+1) ∧
    6≤(30-A.card)-2*t ∧ 6≤A.card-2*s ∧
    12≤min (A.card-(A.card*(30-A.card)-212)/(t+1))
      ((30-A.card)-(A.card*(30-A.card)-212)/(s+1)) at bound
  rw [←eqB] at bound
  obtain ⟨lRoom,rRoom,lPair,rPair,big⟩ := bound
  let C : Cut G W := ⟨A,B,apart,cover,t,s,lRoom.trans left,rRoom.trans right,lPair,rPair⟩
  let H := C13CliqueSixLongBudget.marked G f W
  let e := G.edgeCountIn W.toList
  let U := W.filter (fun x=>0<(attachments G f x).card)
  have hW : H⊆W := Finset.filter_subset _ _
  have uW : U⊆W := Finset.filter_subset _ _
  have leftSub : kept G A B t⊆A := Finset.filter_subset _ _
  have rightSub : kept G B A s⊆B := Finset.filter_subset _ _
  have splitGood : (good C).card=(kept G A B t).card+(kept G B A s).card :=
    Finset.card_union_of_disjoint (apart.mono leftSub rightSub)
  have capGood (i : Fin 3) (can : cutoff i≤e) : keptMinimum i≤(good C).card := by
    have cBound : cutoff i≤A.card*(30-A.card) := by rw [←eqB];omega
    have stock := retained i ⟨A.card,by omega⟩ cBound
    let deficit := A.card*B.card-cutoff i
    have dLe : totalDefect G A B≤deficit := Nat.sub_le_sub_left (edges ▸ can) _
    have aGood : A.card-deficit/(t+1)≤(kept G A B t).card :=
      (Nat.sub_le_sub_left (Nat.div_le_div_right dLe) _).trans (C13SixGoodCut.size G A B t)
    have bGood : B.card-deficit/(s+1)≤(kept G B A s).card := by
      have lower := C13SixGoodCut.size G B A s
      rw [equal] at lower
      exact (Nat.sub_le_sub_left (Nat.div_le_div_right dLe) _).trans lower
    change keptMinimum i≤(A.card-(A.card*(30-A.card)-cutoff i)/(t+1))+
      ((30-A.card)-(A.card*(30-A.card)-cutoff i)/(s+1)) at stock
    rw [←eqB] at stock
    exact stock.trans (splitGood.symm ▸ Nat.add_le_add aGood bGood)
  have gSize : tierDebit (tierOf e)+1≤(good C).card := by
    by_cases low : e≤215
    · rw [show tierOf e=0 by simp [tierOf,low]]
      exact capGood 0 dense
    by_cases medium : e≤220
    · rw [show tierOf e=1 by simp [tierOf,low,medium]]
      exact capGood 1 (by change 216≤e;omega)
    rw [show tierOf e=2 by simp [tierOf,low,medium]]
    exact capGood 2 (by change 221≤e;omega)
  by_cases noMark : Disjoint (good C) H
  · have together := Finset.card_union_of_disjoint noMark
    have fit := Finset.card_le_card (Finset.union_subset (good_subset C) hW)
    change 3≤H.card at glued
    by_cases low : e≤215
    · have plenty : 26≤(good C).card := capGood 0 dense
      have h : H.card≤4 := by omega
      exact Or.inl ⟨h,low⟩
    have large : 28≤(good C).card := capGood 1 (by change 216≤e;omega)
    omega
  rw [Finset.disjoint_left] at noMark
  push Not at noMark
  obtain ⟨y,yGood,yMark⟩ := noMark
  let Z := (good C).erase y
  have zW : Z⊆W := (Finset.erase_subset _ _).trans (good_subset C)
  have zSize : Z.card+1=(good C).card := Finset.card_erase_add_one yGood
  have apartZU : Disjoint Z U := by
    apply Finset.disjoint_left.mpr
    intro x hx hLive
    obtain ⟨ne,xGood⟩ := Finset.mem_erase.mp hx
    have many := (Finset.mem_filter.mp yMark).2
    have live := (Finset.mem_filter.mp hLive).2
    obtain ⟨b,a,diff,ytouch,xtouch⟩ := distinct_labels many live
    exact diff (common_anchor C M long out xGood yGood ne xtouch ytouch).symm
  have together := Finset.card_union_of_disjoint apartZU
  have fit := Finset.card_le_card (Finset.union_subset zW uW)
  have rowBound := C13SixFourExcess.paid M long W out off
  right
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  change (∑ x∈W,(slots M x).card)+U.card+tierDebit (tierOf e)≤4*W.card+4
  omega

#print axioms paid
end Erdos556External.C13SixDenseThirtyMarks
