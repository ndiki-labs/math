module
import all C13CliqueSixCoupledOrders

/-! Christian Hissibini, private. Every light vertex of the nonempty
3-core ends three- and five-edge paths from a marked vertex. This
prevents all its contacts to the shortest exterior return. -/
namespace Erdos556External.C13SixActiveDebit

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13CliqueSevenBipartiteCore
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem three {V : Type*} [DecidableEq V] {S : Finset V} (h : 3≤S.card) :
    ∃ a∈S,∃ b∈S,∃ c∈S,a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨A,inc,count⟩ := Finset.exists_subset_card_eq h
  let e := (finCongr count.symm).trans A.equivFin.symm
  let w : Fin 3 ↪ V := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  have mem (i : Fin 3) : w i∈S := inc (e i).property
  refine ⟨w 0,mem 0,w 1,mem 1,w 2,mem 2,?_,?_,?_⟩
  · exact fun eq=>(by decide : (0:Fin 3)≠1) (w.injective eq)
  · exact fun eq=>(by decide : (0:Fin 3)≠2) (w.injective eq)
  exact fun eq=>(by decide : (1:Fin 3)≠2) (w.injective eq)

private theorem absent {W : Finset (Fin n)} (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤13)
    (outside : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    {x y : Fin n} (yMark : y∈marked G f W)
    (short : On (relation G) 3 x y (↑W : Set (Fin n)))
    (longer : On (relation G) 5 x y (↑W : Set (Fin n))) : slots M x=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨i,_,edge⟩ := (witnessed M x j).mp hj
  let P := M.route.path
  have mark := (Finset.mem_filter.mp yMark).2
  have dis : Disjoint (Set.range P.vertex) (↑W : Set (Fin n)) :=
    Set.disjoint_left.mpr (fun z hz hW=>off z hW hz)
  have forbid {k b : Nat} {s : Fin n} {a : Fin 6}
      (on : On (relation G) b s (P.vertex i) (Set.range P.vertex))
      (ha : G.adj s (f a)=true)
      (next : On (relation G) k x y (↑W : Set (Fin n)))
      (lo : 6≤b+1+k) (hi : b+1+k<M.length) : False := by
    obtain ⟨c,mem,other⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset (Fin 6)).card<(attachments G f y).card by simp;omega)
    have diff : c≠a := by simpa using other
    let whole := connect on next dis ((G.symm _ _).trans edge)
    have none (j : Fin (b+1+k+1)) : whole.path.vertex j∉Set.range f := by
      rcases whole.contained j with ⟨t,eq⟩|away
      · exact eq ▸ M.route.exterior t
      exact outside _ away
    have tooShort := M.minimal (b+1+k) lo ⟨s,y,a,c,diff.symm,ha,attached mem,whole.path,none⟩
    omega
  have test {b : Nat} {s : Fin n} {a : Fin 6}
      (half : 2*b≤M.length)
      (on : On (relation G) b s (P.vertex i) (Set.range P.vertex))
      (ha : G.adj s (f a)=true) : False := by
    by_cases close : b≤1
    · exact forbid on ha longer (by omega) (by omega)
    exact forbid on ha short (by omega) (by omega)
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

private theorem from_component {W X Y : Finset (Fin n)} (M : Shortest G f 6)
    (long : 11≤M.length) (brief : M.length≤13)
    (outside : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (xSub : X⊆marked G f W) (ySub : Y⊆W\marked G f W)
    {a : Fin n} (C : CompleteComponent G X Y a) {z : Fin n} (hz : z∈C.right) :
    slots M z=∅ := by
  classical
  obtain ⟨u,uC,v,vC,w,wC,uv,uw,vw⟩ := three (by rw [C.left_size] : 3≤C.left.card)
  obtain ⟨b,bC,bz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset (Fin n)).card<C.right.card by have := C.right_size;simp;omega)
  have bz' : b≠z := by simpa using bz
  obtain ⟨c,cC,cbz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b,z} : Finset (Fin n)).card<C.right.card by have := C.right_size;simp [bz'];omega)
  have cb : c≠b := fun eq=>cbz (by simp [eq])
  have cz : c≠z := fun eq=>cbz (by simp [eq])
  have hl (p : Fin n) (h : p∈C.left) : p∈marked G f W := xSub (C.left_sub h)
  have hr (p : Fin n) (h : p∈C.right) : p∈W\marked G f W := ySub (C.right_sub h)
  have edge {p q : Fin n} (h : p∈C.left) (k : q∈C.right) : G.adj p q=true := by
    have there : q∈row G Y p := (C.left_rows p h).symm ▸ k
    exact (Finset.mem_filter.mp there).2
  have diff {p q : Fin n} (h : p∈C.left) (k : q∈C.right) : p≠q :=
    fun eq=>(Finset.mem_sdiff.mp (hr q k)).2 (eq ▸ hl p h)
  let seq5 : Fin 6→Fin n := ![z,w,c,v,b,u]
  have one5 : Function.Injective seq5 := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp [seq5,uv,uv.symm,uw,uw.symm,vw,vw.symm,bz',bz'.symm,cb,cb.symm,cz,cz.symm,
        diff uC hz,(diff uC hz).symm,diff vC hz,(diff vC hz).symm,diff wC hz,(diff wC hz).symm,
        diff uC bC,(diff uC bC).symm,diff vC bC,(diff vC bC).symm,diff wC bC,(diff wC bC).symm,
        diff uC cC,(diff uC cC).symm,diff vC cC,(diff vC cC).symm,diff wC cC,(diff wC cC).symm] at eq ⊢
  have s5 : On (relation G) 5 z u (↑W : Set (Fin n)) := by
    refine ⟨⟨seq5,one5,rfl,rfl,?_⟩,?_⟩
    · intro vtx
      fin_cases vtx
      · exact (G.symm _ _).trans (edge wC hz)
      · exact edge wC cC
      · exact (G.symm _ _).trans (edge vC cC)
      · exact edge vC bC
      exact (G.symm _ _).trans (edge uC bC)
    intro i
    fin_cases i
    · exact (Finset.mem_sdiff.mp (hr z hz)).1
    · exact (Finset.mem_filter.mp (hl w wC)).1
    · exact (Finset.mem_sdiff.mp (hr c cC)).1
    · exact (Finset.mem_filter.mp (hl v vC)).1
    · exact (Finset.mem_sdiff.mp (hr b bC)).1
    exact (Finset.mem_filter.mp (hl u uC)).1
  let seq3 : Fin 4→Fin n := ![z,w,b,u]
  have one3 : Function.Injective seq3 := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp [seq3,uw,uw.symm,bz',bz'.symm,diff wC hz,(diff wC hz).symm,diff uC hz,
        (diff uC hz).symm,diff wC bC,(diff wC bC).symm,diff uC bC,(diff uC bC).symm] at eq ⊢
  have s3 : On (relation G) 3 z u (↑W : Set (Fin n)) := by
    refine ⟨⟨seq3,one3,rfl,rfl,?_⟩,?_⟩
    · intro vtx
      fin_cases vtx
      · exact (G.symm _ _).trans (edge wC hz)
      · exact edge wC bC
      exact (G.symm _ _).trans (edge uC bC)
    intro i
    fin_cases i
    · exact (Finset.mem_sdiff.mp (hr z hz)).1
    · exact (Finset.mem_filter.mp (hl w wC)).1
    · exact (Finset.mem_sdiff.mp (hr b bC)).1
    exact (Finset.mem_filter.mp (hl u uC)).1
  exact absent M long brief outside off (hl u uC) s3 s5

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤13)
    (W : Finset (Fin n)) (outside : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    let H := marked G f W
    let L := W\H
    let j := C13CliqueSixPathContacts.ends M
    let cost := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
    directed G H L≤C13CliqueSixActiveCut.emptyCap W.card ∨
      ∃ c,3≤c ∧ c≤L.card ∧ 3≤H.card ∧
        directed G H L≤2*W.card+c-6 ∧ cost+3*c≤4*W.card+C13CliqueSixOffContacts.bonus W.card j := by
  classical
  intro H L j cost
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have widths := Finset.card_union_of_disjoint apart
  rw [cover] at widths
  have free : Free G H L := by
    intro x hx y hy
    rw [cover]
    exact no_six M long outside hx hy
  rcases C13CliqueSixActiveCut.peel G H L with empty|⟨D,nonempty⟩
  · exact Or.inl (widths.symm ▸ empty)
  have sep := apart.mono D.left_sub D.right_sub
  have freeD := free_mono free D.left_sub D.right_sub
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨Q⟩ := component G D.left D.right sep freeD D.liveLeft D.liveRight a ha
  have lWidth : 3≤D.left.card := Q.left_size ▸ Finset.card_le_card Q.left_sub
  have rWidth : 3≤D.right.card := Q.right_size.trans (Finset.card_le_card Q.right_sub)
  have lSize := Finset.card_le_card D.left_sub
  have rSize := Finset.card_le_card D.right_sub
  have quiet (y : Fin n) (hy : y∈D.right) : (row G D.left y).card=3 ∧ slots M y=∅ := by
    have pos : 0<(row G D.left y).card := by have := D.liveRight y hy;omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    obtain ⟨xLeft,edge⟩ := Finset.mem_filter.mp hx
    obtain ⟨C⟩ := component G D.left D.right sep freeD D.liveLeft D.liveRight x xLeft
    have yMem : y∈row G D.right x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans edge⟩
    rw [C.left_rows x C.anchor] at yMem
    refine ⟨by rw [C.right_rows y yMem,C.left_size],?_⟩
    exact from_component M long brief outside off D.left_sub D.right_sub C yMem
  have cut : directed G D.left D.right=3*D.right.card := by
    rw [symmetric G D.left D.right,directed_rows,
      Finset.sum_congr rfl (fun y hy=>(quiet y hy).1),Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have bill := D.bill
  refine Or.inr ⟨D.right.card,rWidth,rSize,by omega,by omega,?_⟩
  let R := W\D.right
  have sr : D.right⊆W := D.right_sub.trans lW
  have includeR : R⊆W := Finset.sdiff_subset
  have dR : Disjoint D.right R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have everything : D.right∪R=W := Finset.union_sdiff_of_subset sr
  have cnt := Finset.card_union_of_disjoint dR
  rw [everything] at cnt
  let fee (x : Fin n) := (slots M x).card+(if 0<(attachments G f x).card then 1 else 0)
  have worth (y : Fin n) (hy : y∈D.right) : fee y≤1 := by
    unfold fee
    rw [(quiet y hy).2,Finset.card_empty]
    split <;> omega
  have few := Finset.sum_le_sum (s:=D.right) worth
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at few
  have pay := C13CliqueSixOffContacts.paid M long R (fun x hx=>outside x (includeR hx)) (fun x hx=>off x (includeR hx))
  have monotone : C13CliqueSixOffContacts.bonus R.card j≤C13CliqueSixOffContacts.bonus W.card j := by
    unfold C13CliqueSixOffContacts.bonus
    exact min_le_min (by omega) le_rfl
  change (∑ x∈R,fee x)≤4*R.card+C13CliqueSixOffContacts.bonus R.card j at pay
  change (∑ x∈W,fee x)+3*D.right.card≤_
  rw [show (∑ x∈W,fee x)=(∑ x∈D.right,fee x)+(∑ x∈R,fee x) by rw [←Finset.sum_union dR,everything]]
  omega

#print axioms paid
end Erdos556External.C13SixActiveDebit
