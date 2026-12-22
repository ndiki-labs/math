module
import all Erdos556External.CommonNeighborExtension
import all Erdos556External.CombSweep
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-! Private candidate, Christian Hissibini. BFG4.7, both domains retained.
The short outside-path branch is built first and will be consumed by the
long branch. Actual vertex sets, degrees, common neighbours and paths must
be recruited. Helpers do not count as additional scientific roots. -/
namespace Erdos556External.TwoPathExtension
open Erdos556.OddWindows
open Erdos556External.PathExtension
open PathDoubleSweep (contacts)
open scoped Classical
universe u
set_option autoImplicit false

private theorem filter_card {V:Type u} [Fintype V] (pred:V → Prop) :
    Fintype.card {v // pred v}=(Finset.univ.filter pred).card := by
  classical
  let S:=Finset.univ.filter pred
  let e:{v // pred v}≃{v // v∈S}:={
    toFun:=fun v=>⟨v.val,by simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using v.property⟩
    invFun:=fun v=>⟨v.val,by simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using v.property⟩
    left_inv:=by intro v;rfl
    right_inv:=by intro v;rfl }
  simpa using Fintype.card_congr e

private theorem intersection_union_bound {V:Type u} [DecidableEq V] (A B C:Finset V) :
    ((A∪B)∩C).card ≤ (A∩C).card+(B∩C).card := by
  have subset:(A∪B)∩C⊆(A∩C)∪(B∩C) := by
    intro v member
    obtain ⟨left,right⟩:=Finset.mem_inter.mp member
    rcases Finset.mem_union.mp left with ha|hb
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨ha,right⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hb,right⟩))
  exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)

/-- A four-set Bonferroni bound, retaining all six real intersections. -/
private theorem four_sets_bound {V:Type u} [DecidableEq V] (A B C D:Finset V) :
    A.card+B.card+C.card+D.card ≤ (((A∪B)∪C)∪D).card+
      (A∩B).card+(A∩C).card+(A∩D).card+(B∩C).card+(B∩D).card+(C∩D).card := by
  have ab:=Finset.card_union_add_card_inter A B
  have abc:=Finset.card_union_add_card_inter (A∪B) C
  have abcd:=Finset.card_union_add_card_inter ((A∪B)∪C) D
  have acbc:=intersection_union_bound A B C
  have abcD:=intersection_union_bound (A∪B) C D
  have aDbD:=intersection_union_bound A B D
  omega

/-- More than |R|+6 real incidences from four rows recruit two rows with
TWO distinct common neighbours. No pair or common neighbour is supplied. -/
theorem two_common_neighbours {V:Type u} [Fintype V]
    (row:Fin 4 → V → Prop)
    (dense:Fintype.card V+6 < 
      Fintype.card {v // row 0 v}+Fintype.card {v // row 1 v}+
      Fintype.card {v // row 2 v}+Fintype.card {v // row 3 v}) :
    ∃i j:Fin 4,i.val < j.val ∧ ∃b c:V,b≠c ∧ row i b ∧ row j b ∧ row i c ∧ row j c := by
  classical
  by_contra absent
  let S:Fin 4 → Finset V:=fun i=>Finset.univ.filter (row i)
  have cap (i j:Fin 4) (ordered:i.val < j.val):(S i∩S j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    by_contra different
    have rb:row i b ∧ row j b := by simpa only [S,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] using hb
    have rc:row i c ∧ row j c := by simpa only [S,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] using hc
    exact absent ⟨i,j,ordered,b,c,different,rb.1,rb.2,rc.1,rc.2⟩
  have c01:=cap 0 1 (by decide)
  have c02:=cap 0 2 (by decide)
  have c03:=cap 0 3 (by decide)
  have c12:=cap 1 2 (by decide)
  have c13:=cap 1 3 (by decide)
  have c23:=cap 2 3 (by decide)
  have count:=four_sets_bound (S 0) (S 1) (S 2) (S 3)
  have unionBound:(((S 0∪S 1)∪S 2)∪S 3).card ≤ Fintype.card V := by
    exact Finset.card_le_univ _
  have c0:=filter_card (row 0)
  have c1:=filter_card (row 1)
  have c2:=filter_card (row 2)
  have c3:=filter_card (row 3)
  change Fintype.card {v // row 0 v}=(S 0).card at c0
  change Fintype.card {v // row 1 v}=(S 1).card at c1
  change Fintype.card {v // row 2 v}=(S 2).card at c2
  change Fintype.card {v // row 3 v}=(S 3).card at c3
  omega

/-- A real incidence surplus gives one pair of rows and a common vertex. -/
theorem one_common_neighbour {V:Type u} [Fintype V]
    (row:Fin 4 → V → Prop)
    (dense:Fintype.card V < 
      Fintype.card {v // row 0 v}+Fintype.card {v // row 1 v}+
      Fintype.card {v // row 2 v}+Fintype.card {v // row 3 v}) :
    ∃i j:Fin 4,i.val < j.val ∧ ∃b:V,row i b ∧ row j b := by
  classical
  by_contra absent
  let S:Fin 4 → Finset V:=fun i=>Finset.univ.filter (row i)
  have cap (i j:Fin 4) (ordered:i.val < j.val):(S i∩S j).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    have edges:row i b ∧ row j b := by simpa only [S,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] using hb
    exact absent ⟨i,j,ordered,b,edges.1,edges.2⟩
  have c01:=cap 0 1 (by decide)
  have c02:=cap 0 2 (by decide)
  have c03:=cap 0 3 (by decide)
  have c12:=cap 1 2 (by decide)
  have c13:=cap 1 3 (by decide)
  have c23:=cap 2 3 (by decide)
  have count:=four_sets_bound (S 0) (S 1) (S 2) (S 3)
  have unionBound:(((S 0∪S 1)∪S 2)∪S 3).card ≤ Fintype.card V := by exact Finset.card_le_univ _
  have c0:=filter_card (row 0)
  have c1:=filter_card (row 1)
  have c2:=filter_card (row 2)
  have c3:=filter_card (row 3)
  change Fintype.card {v // row 0 v}=(S 0).card at c0
  change Fintype.card {v // row 1 v}=(S 1).card at c1
  change Fintype.card {v // row 2 v}=(S 2).card at c2
  change Fintype.card {v // row 3 v}=(S 3).card at c3
  omega

def fourSum (f:Fin 4 → Nat):Nat:=f 0+f 1+f 2+f 3

noncomputable def degree {V:Type u} [Fintype V] (edge:V → V → Prop) (v:V):Nat:=
  Fintype.card {w // edge v w}

/-- The actual complement, not a witness view. -/
abbrev Outside {V:Type u} {edge:V → V → Prop} {p:Nat} (P:Path edge (p+1)):=
  {v:V // ∀j,P.vertex j≠v}

def outsideEdge {V:Type u} {edge:V → V → Prop} {p:Nat} (P:Path edge (p+1))
    (v w:Outside P):Prop:=edge v.val w.val

noncomputable def outsideContacts {V:Type u} [Fintype V] {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (v:V):Nat:=Fintype.card {w:Outside P // edge v w.val}

private theorem outsideContacts_eq {V:Type u} [Fintype V] {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (v:V):
    outsideContacts P v=Fintype.card {w:V // (∀j,P.vertex j≠w) ∧ edge v w} := by
  classical
  let e:{w:Outside P // edge v w.val}≃{w:V // (∀j,P.vertex j≠w) ∧ edge v w}:={
    toFun:=fun w=>⟨w.val.val,⟨w.val.property,w.property⟩⟩
    invFun:=fun w=>⟨⟨w.val,w.property.1⟩,w.property.2⟩
    left_inv:=by intro w;rfl
    right_inv:=by intro w;rfl }
  exact Fintype.card_congr e

theorem degree_split {V:Type u} [Fintype V] {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (v:V):degree edge v=contacts P v+outsideContacts P v := by
  have split:=PathExtension.path_complement_card P (edge v)
  rw [outsideContacts_eq]
  exact split

theorem card_outside {V:Type u} [Fintype V] {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)):Fintype.card V=p+1+Fintype.card (Outside P) := by
  have split:=PathExtension.path_complement_card P (fun _=>True)
  simpa only [Fintype.card_subtype_true,Fintype.card_fin,and_true] using split

theorem contacts_bound {V:Type u} {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (v:V):contacts P v ≤ p+1 := by
  classical
  have bound:=Fintype.card_le_of_injective (fun a:{i:Fin (p+1)//edge v (P.vertex i)}=>a.val) Subtype.val_injective
  simpa only [Fintype.card_fin,contacts] using bound

/-- A lifted path retains its true vertices in the real induced complement. -/
def liftOutside {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j):
    Path (outsideEdge P) (q+1) where
  vertex j:=⟨Q.vertex j,fun i=>apart i j⟩
  injective:=by intro i j same;exact Q.injective (congrArg Subtype.val same)
  step:=by intro j;exact Q.step j

/-- Four actual global degree lower bounds, together with an ACTUALLY
proved contact budget, transfer to the real induced complement. -/
theorem outside_degree_budget {V:Type u} [Fintype V] {edge:V → V → Prop} {p δ c:Nat}
    (P:Path edge (p+1)) (minimum:∀v,δ ≤ degree edge v)
    (dense:Fintype.card V+32 ≤ 4*δ) (W:Fin 4 → Outside P)
    (budget:fourSum (fun r=>contacts P (W r).val) ≤ p+c):
    Fintype.card (Outside P)+33 ≤ c+fourSum (fun r=>degree (outsideEdge P) (W r)) := by
  have d0:=minimum (W 0).val
  have d1:=minimum (W 1).val
  have d2:=minimum (W 2).val
  have d3:=minimum (W 3).val
  have s0:=degree_split P (W 0).val
  have s1:=degree_split P (W 1).val
  have s2:=degree_split P (W 2).val
  have s3:=degree_split P (W 3).val
  change degree edge (W 0).val=contacts P (W 0).val+degree (outsideEdge P) (W 0) at s0
  change degree edge (W 1).val=contacts P (W 1).val+degree (outsideEdge P) (W 1) at s1
  change degree edge (W 2).val=contacts P (W 2).val+degree (outsideEdge P) (W 2) at s2
  change degree edge (W 3).val=contacts P (W 3).val+degree (outsideEdge P) (W 3) at s3
  have order:=card_outside P
  dsimp only [fourSum] at budget ⊢
  omega

/-- Initial surplus recruits two DISTINCT common vertices outside Q. -/
theorem dense_initial_fan {V:Type u} [Fintype V] {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (small:q ≤ 6) (W:Fin 4 → V)
    (dense:Fintype.card V+29 ≤ fourSum (fun r=>degree edge (W r))):
    ∃i j:Fin 4,i.val < j.val ∧ ∃b c:Outside Q,b≠c ∧
      edge (W i) b.val ∧ edge (W j) b.val ∧ edge (W i) c.val ∧ edge (W j) c.val := by
  classical
  have s0:=degree_split Q (W 0)
  have s1:=degree_split Q (W 1)
  have s2:=degree_split Q (W 2)
  have s3:=degree_split Q (W 3)
  have c0:=contacts_bound Q (W 0)
  have c1:=contacts_bound Q (W 1)
  have c2:=contacts_bound Q (W 2)
  have c3:=contacts_bound Q (W 3)
  have order:=card_outside Q
  apply two_common_neighbours (V:=Outside Q) (fun r (b:Outside Q)=>edge (W r) b.val)
  change Fintype.card (Outside Q)+6 < outsideContacts Q (W 0)+outsideContacts Q (W 1)+outsideContacts Q (W 2)+outsideContacts Q (W 3)
  dsimp only [fourSum] at dense
  omega

/-- The second surplus recruits one actual exterior common neighbour. -/
theorem dense_second_fan {V:Type u} [Fintype V] {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (small:q ≤ 6) (W:Fin 4 → V)
    (dense:Fintype.card V+27 ≤ fourSum (fun r=>degree edge (W r))):
    ∃i j:Fin 4,i.val < j.val ∧ ∃b:Outside Q,edge (W i) b.val ∧ edge (W j) b.val := by
  classical
  have s0:=degree_split Q (W 0)
  have s1:=degree_split Q (W 1)
  have s2:=degree_split Q (W 2)
  have s3:=degree_split Q (W 3)
  have c0:=contacts_bound Q (W 0)
  have c1:=contacts_bound Q (W 1)
  have c2:=contacts_bound Q (W 2)
  have c3:=contacts_bound Q (W 3)
  have order:=card_outside Q
  apply one_common_neighbour (V:=Outside Q) (fun r (b:Outside Q)=>edge (W r) b.val)
  change Fintype.card (Outside Q) < outsideContacts Q (W 0)+outsideContacts Q (W 1)+outsideContacts Q (W 2)+outsideContacts Q (W 3)
  dsimp only [fourSum] at dense
  omega

/-- A real outside edge gives a fresh detour of three edges. -/
theorem two_fresh_link {V:Type u} {edge:V → V → Prop} {p:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (Q:Path edge (p+1)) (x y:V) (freshX:∀k,Q.vertex k≠x) (freshY:∀k,Q.vertex k≠y)
    (xy:edge x y) (i j:Fin (p+1)) (lower:i.val+1 ≤ j.val) (upper:j.val ≤ i.val+2)
    (first:edge x (Q.vertex i)) (last:edge y (Q.vertex j)):Extends Q := by
  have different:x≠y:=fun eq=>loopless y (by simpa only [eq] using xy)
  have actual:Q.vertex i≠Q.vertex j:=fun same=>by have eq:=congrArg Fin.val (Q.injective same);omega
  have xout:∀k,x≠Q.vertex k:=fun k=>Ne.symm (freshX k)
  have yout:∀k,y≠Q.vertex k:=fun k=>Ne.symm (freshY k)
  let D:Path edge 4:=Erdos556.IndexedPaths.ofList [Q.vertex i,x,y,Q.vertex j]
    ⟨by simp [List.nodup_cons,freshX,freshY,xout,yout,different,actual],
      .cons (symm _ _ first) (.cons xy (.cons last (.single _)))⟩ rfl
  apply PathExtension.from_detour Q D i j (by omega) (by omega) (by omega) rfl rfl
  intro t positive below k
  have cases:t.val=1 ∨ t.val=2:=by have:=t.isLt;omega
  rcases cases with h|h
  · simpa [D,Erdos556.IndexedPaths.ofList,h] using freshX k
  · simpa [D,Erdos556.IndexedPaths.ofList,h] using freshY k

def gapRows {V:Type u} {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (k:Nat) (room:k+2 ≤ q) (b c:V) (r:Fin 4):V:=
  if r.val=0 then b else if r.val=1 then c else if r.val=2 then Q.vertex ⟨k+1,by omega⟩
  else Q.vertex ⟨k+2,by omega⟩

private theorem gap_two_ordered {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (Q:Path edge (q+1)) (k:Nat) (room:k+2 ≤ q) (b c:V) (different:b≠c)
    (freshB:∀t,Q.vertex t≠b) (freshC:∀t,Q.vertex t≠c)
    (b0:edge b (Q.vertex ⟨k,by omega⟩))
    (c0:edge c (Q.vertex ⟨k,by omega⟩)) (c2:edge c (Q.vertex ⟨k+2,by omega⟩))
    (a d:Fin 4) (ordered:a.val < d.val) (w:V) (freshW:∀t,Q.vertex t≠w)
    (first:edge (gapRows Q k room b c a) w) (last:edge (gapRows Q k room b c d) w):Extends Q := by
  fin_cases a <;> fin_cases d
  all_goals try { norm_num at ordered }
  all_goals norm_num [gapRows] at first last
  · exact CommonNeighborExtension.via_common symm loopless Q b c w different freshB freshC freshW first (symm _ _ last)
      ⟨k,by omega⟩ ⟨k+2,by omega⟩ (by change k+2 ≤ k+2;omega) (by change k+2 ≤ k+3;omega) b0 c2
  · exact two_fresh_link symm loopless Q b w freshB freshW first
      ⟨k,by omega⟩ ⟨k+1,by omega⟩ (by change k+1 ≤ k+1;omega) (by change k+1 ≤ k+2;omega) b0 (symm _ _ last)
  · exact two_fresh_link symm loopless Q b w freshB freshW first
      ⟨k,by omega⟩ ⟨k+2,by omega⟩ (by change k+1 ≤ k+2;omega) (by change k+2 ≤ k+2;omega) b0 (symm _ _ last)
  · exact two_fresh_link symm loopless Q c w freshC freshW first
      ⟨k,by omega⟩ ⟨k+1,by omega⟩ (by change k+1 ≤ k+1;omega) (by change k+1 ≤ k+2;omega) c0 (symm _ _ last)
  · exact two_fresh_link symm loopless Q c w freshC freshW first
      ⟨k,by omega⟩ ⟨k+2,by omega⟩ (by change k+1 ≤ k+2;omega) (by change k+2 ≤ k+2;omega) c0 (symm _ _ last)
  · exact CommonNeighborExtension.consecutive symm Q w freshW
      ⟨k+1,by omega⟩ ⟨k+2,by omega⟩ (by change k+1+1=k+2;omega) (symm _ _ first) (symm _ _ last)

private theorem gap_two_any {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (Q:Path edge (q+1)) (k:Nat) (room:k+2 ≤ q) (b c:V) (different:b≠c)
    (freshB:∀t,Q.vertex t≠b) (freshC:∀t,Q.vertex t≠c)
    (b0:edge b (Q.vertex ⟨k,by omega⟩))
    (c0:edge c (Q.vertex ⟨k,by omega⟩)) (c2:edge c (Q.vertex ⟨k+2,by omega⟩))
    (a d:Fin 4) (neq:a≠d) (w:V) (freshW:∀t,Q.vertex t≠w)
    (first:edge (gapRows Q k room b c a) w) (last:edge (gapRows Q k room b c d) w):Extends Q := by
  have ne:a.val≠d.val:=fun eq=>neq (Fin.ext eq)
  by_cases ordered:a.val < d.val
  · exact gap_two_ordered symm loopless Q k room b c different freshB freshC b0 c0 c2 a d ordered w freshW first last
  · exact gap_two_ordered symm loopless Q k room b c different freshB freshC b0 c0 c2 d a (by omega) w freshW last first

private theorem common_three_any {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (Q:Path edge (q+1)) (h:Nat) (room:h+3 ≤ q) (b c:V) (different:b≠c)
    (freshB:∀t,Q.vertex t≠b) (freshC:∀t,Q.vertex t≠c)
    (b0:edge b (Q.vertex ⟨h,by omega⟩)) (c3:edge c (Q.vertex ⟨h+3,by omega⟩))
    (a d:Fin 4) (neq:a≠d) (w:V) (freshW:∀t,Q.vertex t≠w)
    (first:edge (PathExtension.beacon Q h room b c a) w)
    (last:edge (PathExtension.beacon Q h room b c d) w):Extends Q := by
  have ne:a.val≠d.val:=fun eq=>neq (Fin.ext eq)
  by_cases ordered:a.val < d.val
  · exact PathExtension.from_common_neighbor symm loopless Q h room b c different freshB freshC (symm _ _ b0) c3 a d ordered w freshW first last
  · exact PathExtension.from_common_neighbor symm loopless Q h room b c different freshB freshC (symm _ _ b0) c3 d a (by omega) w freshW last first

def firstRows {V:Type u} {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (h:Nat) (room:h+3 ≤ q) (r:Fin 4):V:=Q.vertex ⟨h+r.val,by have:=r.isLt;omega⟩

/-- All second common-neighbor configurations close the WHOLE path Q.
The four-vertex window can start anywhere, including the long branch. -/
theorem close_fans {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (Q:Path edge (q+1)) (h:Nat) (room:h+3 ≤ q) (b c:V) (different:b≠c)
    (freshB:∀t,Q.vertex t≠b) (freshC:∀t,Q.vertex t≠c)
    (i j:Fin 4) (ordered:i.val < j.val)
    (bi:edge b (firstRows Q h room i)) (bj:edge b (firstRows Q h room j))
    (ci:edge c (firstRows Q h room i)) (cj:edge c (firstRows Q h room j))
    (a d:Fin 4) (separate:a.val < d.val) (w:V) (freshW:∀t,Q.vertex t≠w)
    (first:edge (gapRows Q h (by omega) b c a) w)
    (last:edge (gapRows Q h (by omega) b c d) w):Extends Q := by
  have ad:a≠d:=fun eq=>by have:=congrArg Fin.val eq;omega
  fin_cases i <;> fin_cases j
  all_goals try { norm_num at ordered }
  all_goals norm_num [firstRows] at bi bj ci cj
  · exact CommonNeighborExtension.consecutive symm Q b freshB ⟨h,by omega⟩ ⟨h+1,by omega⟩ (by change h+1=h+1;rfl) bi bj
  · exact gap_two_any symm loopless Q h (by omega) b c different freshB freshC bi ci cj a d ad w freshW first last
  · let perm:Fin 4 → Fin 4:=fun r=>if r.val=0 then 0 else if r.val=1 then 3 else if r.val=2 then 1 else 2
    have inj:Function.Injective perm:=by intro r s;fin_cases r <;> fin_cases s <;> decide
    have same (r:Fin 4):PathExtension.beacon Q h room b c (perm r)=gapRows Q h (by omega) b c r:=by
      fin_cases r <;> rfl
    apply common_three_any symm loopless Q h room b c different freshB freshC bi cj (perm a) (perm d)
      (fun eq=>ad (inj eq)) w freshW
    · simpa only [same] using first
    · simpa only [same] using last
  · exact CommonNeighborExtension.consecutive symm Q b freshB ⟨h+1,by omega⟩ ⟨h+2,by omega⟩ (by change h+1+1=h+2;omega) bi bj
  · let T:=PathExtension.reversed symm Q
    let k:=q-(h+3)
    have kroom:k+2 ≤ q:=by dsimp [k];omega
    have idx0:q-k=h+3:=by dsimp [k];omega
    have idx1:q-(k+1)=h+2:=by dsimp [k];omega
    have idx2:q-(k+2)=h+1:=by dsimp [k];omega
    have b0:edge b (T.vertex ⟨k,by omega⟩):=by simpa only [T,PathExtension.reversed,idx0] using bj
    have c0:edge c (T.vertex ⟨k,by omega⟩):=by simpa only [T,PathExtension.reversed,idx0] using cj
    have c2:edge c (T.vertex ⟨k+2,by omega⟩):=by simpa only [T,PathExtension.reversed,idx2] using ci
    let perm:Fin 4 → Fin 4:=fun r=>if r.val=0 then 0 else if r.val=1 then 1 else if r.val=2 then 3 else 2
    have inj:Function.Injective perm:=by intro r s;fin_cases r <;> fin_cases s <;> decide
    have same (r:Fin 4):gapRows T k kroom b c (perm r)=gapRows Q h (by omega) b c r:=by
      fin_cases r <;> simp [perm,gapRows,T,PathExtension.reversed,idx1,idx2]
    apply PathExtension.extends_reversed symm Q
    apply gap_two_any symm loopless T k kroom b c different (fun _=>freshB _) (fun _=>freshC _) b0 c0 c2
      (perm a) (perm d) (fun eq=>ad (inj eq)) w (fun _=>freshW _)
    · simpa only [same] using first
    · simpa only [same] using last
  · exact CommonNeighborExtension.consecutive symm Q b freshB ⟨h+2,by omega⟩ ⟨h+3,by omega⟩ (by change h+2+1=h+3;omega) bi bj

/-- A genuine short path contains all four actual beacons at distinct
indices. This is a physical embedding for the later Comb Sweep budget. -/
def ShortCarrier {V:Type u} {edge:V → V → Prop} {q:Nat}
    (Q:Path edge (q+1)) (h:Nat) (room:h+3 ≤ q) (b c:V):Prop:=
  ∃s:Nat,s ≤ 5 ∧ ∃S:Path edge (s+1),∃embed:Fin 4 → Fin (s+1),
    Function.Injective embed ∧ ∀r,S.vertex (embed r)=gapRows Q h (by omega) b c r

/-- The first two-neighbor fan either already extends Q, or constructs
the actual short carrier of the second set of four beacons. -/
theorem carrier_or_extension {V:Type u} {edge:V → V → Prop} {q:Nat}
    (symm:∀x y,edge x y → edge y x) (Q:Path edge (q+1))
    (h:Nat) (room:h+3 ≤ q) (b c:V) (different:b≠c)
    (freshB:∀t,Q.vertex t≠b) (freshC:∀t,Q.vertex t≠c)
    (i j:Fin 4) (ordered:i.val < j.val)
    (bi:edge b (firstRows Q h room i)) (bj:edge b (firstRows Q h room j))
    (ci:edge c (firstRows Q h room i)) (cj:edge c (firstRows Q h room j)):
    Extends Q ∨ ShortCarrier Q h room b c := by
  have bout:∀t,b≠Q.vertex t:=fun t=>Ne.symm (freshB t)
  have cout:∀t,c≠Q.vertex t:=fun t=>Ne.symm (freshC t)
  have actual (a d:Fin (q+1)) (unequal:a.val≠d.val):Q.vertex a≠Q.vertex d:=
    fun same=>unequal (congrArg Fin.val (Q.injective same))
  have d01:=actual ⟨h,by omega⟩ ⟨h+1,by omega⟩ (by change h≠h+1;omega)
  have d02:=actual ⟨h,by omega⟩ ⟨h+2,by omega⟩ (by change h≠h+2;omega)
  have d03:=actual ⟨h,by omega⟩ ⟨h+3,by omega⟩ (by change h≠h+3;omega)
  have d12:=actual ⟨h+1,by omega⟩ ⟨h+2,by omega⟩ (by change h+1≠h+2;omega)
  have d13:=actual ⟨h+1,by omega⟩ ⟨h+3,by omega⟩ (by change h+1≠h+3;omega)
  have d23:=actual ⟨h+2,by omega⟩ ⟨h+3,by omega⟩ (by change h+2≠h+3;omega)
  have e12:edge (Q.vertex ⟨h+1,by omega⟩) (Q.vertex ⟨h+2,by omega⟩):=by
    have eq:h+1+1=h+2:=by omega
    simpa only [eq] using Q.step ⟨h+1,by omega⟩
  have e23:edge (Q.vertex ⟨h+2,by omega⟩) (Q.vertex ⟨h+3,by omega⟩):=by
    have eq:h+2+1=h+3:=by omega
    simpa only [eq] using Q.step ⟨h+2,by omega⟩
  fin_cases i <;> fin_cases j
  all_goals try { norm_num at ordered }
  all_goals norm_num [firstRows] at bi bj ci cj
  · exact Or.inl (CommonNeighborExtension.consecutive symm Q b freshB ⟨h,by omega⟩ ⟨h+1,by omega⟩ (by change h+1=h+1;rfl) bi bj)
  · let S:Path edge 5:=Erdos556.IndexedPaths.ofList [b,Q.vertex ⟨h,by omega⟩,c,Q.vertex ⟨h+2,by omega⟩,Q.vertex ⟨h+1,by omega⟩]
      ⟨by simp [List.nodup_cons,freshC,bout,cout,different,d01,d02,Ne.symm d12],
        .cons bi (.cons (symm _ _ ci) (.cons cj (.cons (symm _ _ e12) (.single _))))⟩ rfl
    let embed:Fin 4 → Fin 5:=fun r=>if r.val=0 then 0 else if r.val=1 then 2 else if r.val=2 then 4 else 3
    refine Or.inr ⟨4,by omega,S,embed,?_,?_⟩
    · intro r t;fin_cases r <;> fin_cases t <;> decide
    · intro r;fin_cases r <;> rfl
  · let S:Path edge 6:=Erdos556.IndexedPaths.ofList [b,Q.vertex ⟨h,by omega⟩,c,Q.vertex ⟨h+3,by omega⟩,Q.vertex ⟨h+2,by omega⟩,Q.vertex ⟨h+1,by omega⟩]
      ⟨by simp [List.nodup_cons,freshC,bout,cout,different,d01,d02,d03,Ne.symm d12,Ne.symm d13,Ne.symm d23],
        .cons bi (.cons (symm _ _ ci) (.cons cj (.cons (symm _ _ e23) (.cons (symm _ _ e12) (.single _)))))⟩ rfl
    let embed:Fin 4 → Fin 6:=fun r=>if r.val=0 then 0 else if r.val=1 then 2 else if r.val=2 then 5 else 4
    refine Or.inr ⟨5,by omega,S,embed,?_,?_⟩
    · intro r t;fin_cases r <;> fin_cases t <;> decide
    · intro r;fin_cases r <;> rfl
  · exact Or.inl (CommonNeighborExtension.consecutive symm Q b freshB ⟨h+1,by omega⟩ ⟨h+2,by omega⟩ (by change h+1+1=h+2;omega) bi bj)
  · let S:Path edge 5:=Erdos556.IndexedPaths.ofList [b,Q.vertex ⟨h+3,by omega⟩,c,Q.vertex ⟨h+1,by omega⟩,Q.vertex ⟨h+2,by omega⟩]
      ⟨by simp [List.nodup_cons,freshC,bout,cout,different,Ne.symm d13,Ne.symm d23,d12],
        .cons bj (.cons (symm _ _ cj) (.cons ci (.cons e12 (.single _))))⟩ rfl
    let embed:Fin 4 → Fin 5:=fun r=>if r.val=0 then 0 else if r.val=1 then 2 else if r.val=2 then 3 else 4
    refine Or.inr ⟨4,by omega,S,embed,?_,?_⟩
    · intro r t;fin_cases r <;> fin_cases t <;> decide
    · intro r;fin_cases r <;> rfl
  · exact Or.inl (CommonNeighborExtension.consecutive symm Q b freshB ⟨h+2,by omega⟩ ⟨h+3,by omega⟩ (by change h+2+1=h+3;omega) bi bj)

open scoped BigOperators

noncomputable def familyContacts {V:Type u} {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (W:Fin 4 → V):Nat:=
  Fintype.card {ri:Fin 4×Fin (p+1)//edge (W ri.1) (P.vertex ri.2)}

private theorem familyContacts_eq {V:Type u} {edge:V → V → Prop} {p:Nat}
    (P:Path edge (p+1)) (W:Fin 4 → V):familyContacts P W=fourSum (fun r=>contacts P (W r)) := by
  classical
  let e:{ri:Fin 4×Fin (p+1)//edge (W ri.1) (P.vertex ri.2)}≃
      (Σr:Fin 4,{i:Fin (p+1)//edge (W r) (P.vertex i)}):={
    toFun:=fun a=>⟨a.val.1,⟨a.val.2,a.property⟩⟩
    invFun:=fun a=>⟨(a.1,a.2.val),a.2.property⟩
    left_inv:=by intro a;rcases a with ⟨⟨r,i⟩,h⟩;rfl
    right_inv:=by intro a;rcases a with ⟨r,⟨i,h⟩⟩;rfl }
  have count:=Fintype.card_congr e
  have four:(Finset.univ:Finset (Fin 4))={0,1,2,3}:=by decide
  simpa [familyContacts,Fintype.card_sigma,four,contacts,fourSum,Nat.add_assoc] using count

/-- The contact budget is proved from actual edges and an actual carrier,
not given to the graph-extension theorem as a numerical premise. -/
private theorem family_budget {V:Type u} {edge:V → V → Prop} {p s:Nat}
    (symm:∀x y,edge x y → edge y x) (P:Path edge (p+1)) (S:Path edge (s+1))
    (apart:∀i j,P.vertex i≠S.vertex j) (absent:¬Extends P)
    (W:Fin 4 → V) (embed:Fin 4 → Fin (s+1)) (injective:Function.Injective embed)
    (family:∀r,S.vertex (embed r)=W r):fourSum (fun r=>contacts P (W r)) ≤ p+s+1 := by
  classical
  let code:{ri:Fin 4×Fin (p+1)//edge (W ri.1) (P.vertex ri.2)} → 
      {ij:Fin (p+1)×Fin (s+1)//edge (P.vertex ij.1) (S.vertex ij.2)}:=fun a=>
    ⟨(a.val.2,embed a.val.1),by
      have physical:edge (S.vertex (embed a.val.1)) (P.vertex a.val.2):=by rw [family];exact a.property
      exact symm _ _ physical⟩
  have inj:Function.Injective code := by
    intro a b same
    have values:=congrArg Subtype.val same
    have left:=congrArg Prod.fst values
    have right:=congrArg Prod.snd values
    exact Subtype.ext (Prod.ext (injective right) left)
  have count:=Fintype.card_le_of_injective code inj
  change familyContacts P W ≤ CombSweep.contactCount P S at count
  rw [familyContacts_eq] at count
  have upper:CombSweep.contactCount P S ≤ p+s+1 := by
    by_contra many
    obtain ⟨R,first,last,_⟩:=CombSweep.extend_two (fun {_ _} e=>symm _ _ e) P S apart (by omega)
    exact absent ⟨2,by omega,by omega,R,first,last⟩
  exact count.trans upper

def forgetOutside {V:Type u} {edge:V → V → Prop} {p n:Nat}
    (P:Path edge (p+1)) (R:Path (outsideEdge P) n):Path edge n where
  vertex i:=(R.vertex i).val
  injective:=by intro i j same;exact R.injective (Subtype.ext same)
  step:=by intro j;exact R.step j

/-- A genuinely exterior simple path, with the prescribed old endpoints. -/
def OutsideExtension {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1)):Prop:=
  ∃d:Nat,1 ≤ d ∧ d ≤ 2 ∧ ∃R:Path edge (q+d+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨q+d,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀i j,P.vertex i≠R.vertex j

private theorem from_lifted_extension {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (extended:Extends (liftOutside P Q apart)):OutsideExtension P Q := by
  obtain ⟨d,lower,upper,R,first,last⟩:=extended
  refine ⟨d,lower,upper,forgetOutside P R,?_,?_,?_⟩
  · exact congrArg Subtype.val first
  · exact congrArg Subtype.val last
  · intro i j;exact (R.vertex j).property i

/-- BFG4.7, short outside-path branch. The degree margin recruits both
fans and all joining paths. Q is extended in the REAL induced complement
of all P; the conclusion includes the transported physical disjointness.
The large branch q>=7 is a separate required consumer, not claimed here. -/
theorem small_outside_extension {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (long:3 ≤ q) (small:q ≤ 6):Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases extended:Extends P
  · exact Or.inl extended
  · apply Or.inr
    apply from_lifted_extension P Q apart
    let T:=liftOutside P Q apart
    let W0:=firstRows T 0 long
    let S0:=T.window (D:=3) ⟨0,by omega⟩
    have budget0:fourSum (fun r=>contacts P (W0 r).val) ≤ p+4 := by
      have count:=family_budget symm P (forgetOutside P S0)
        (fun i j=>(S0.vertex j).property i) extended (fun r=>(W0 r).val) (fun r=>r)
        (fun _ _ same=>same) (fun _=>rfl)
      exact count
    have lower0:=outside_degree_budget P minimum dense W0 budget0
    have dense0:Fintype.card (Outside P)+29 ≤ fourSum (fun r=>degree (outsideEdge P) (W0 r)):=by omega
    obtain ⟨i,j,ordered,b,c,different,bi,bj,ci,cj⟩:=dense_initial_fan T small W0 dense0
    have actualDifferent:b.val≠c.val:=fun same=>different (Subtype.ext same)
    have symmA:∀u v:Outside P,outsideEdge P u v  →  outsideEdge P v u:=fun u v e=>symm u.val v.val e
    have looplessA:∀u:Outside P,¬outsideEdge P u u:=fun u e=>loopless u.val e
    have bFirst:outsideEdge P b.val (firstRows T 0 long i):=symmA _ _ bi
    have bLast:outsideEdge P b.val (firstRows T 0 long j):=symmA _ _ bj
    have cFirst:outsideEdge P c.val (firstRows T 0 long i):=symmA _ _ ci
    have cLast:outsideEdge P c.val (firstRows T 0 long j):=symmA _ _ cj
    rcases carrier_or_extension symmA T 0 long b.val c.val actualDifferent b.property c.property i j ordered bFirst bLast cFirst cLast with ready|carrier
    · exact ready
    · obtain ⟨s,short,S,embed,injective,family⟩:=carrier
      let W1:=gapRows T 0 (by omega) b.val c.val
      have budget1:fourSum (fun r=>contacts P (W1 r).val) ≤ p+6 := by
        have count:=family_budget symm P (forgetOutside P S)
          (fun i j=>(S.vertex j).property i) extended (fun r=>(W1 r).val) embed injective
          (fun r=>congrArg Subtype.val (family r))
        omega
      have lower1:=outside_degree_budget P minimum dense W1 budget1
      have dense1:Fintype.card (Outside P)+27 ≤ fourSum (fun r=>degree (outsideEdge P) (W1 r)):=by omega
      obtain ⟨a,d,separate,w,first,last⟩:=dense_second_fan T small W1 dense1
      exact close_fans symmA looplessA T 0 long b.val c.val actualDifferent b.property c.property
        i j ordered bFirst bLast cFirst cLast a d separate w.val w.property first last

/-- A path vertex has no self-neighbour, so its actual contacts to the
path exclude one real index. Works also for paths of zero or one edge. -/
theorem contacts_at_vertex_bound {V:Type u} {edge:V → V → Prop} {q:Nat}
    (loopless:∀x,¬edge x x) (Q:Path edge (q+1)) (i:Fin (q+1)):
    contacts Q (Q.vertex i) ≤ q := by
  classical
  let A:={j:Fin (q+1)//edge (Q.vertex i) (Q.vertex j)}
  have ne (a:A):a.val.val≠i.val := by
    intro same
    have index:a.val=i:=Fin.ext same
    exact loopless (Q.vertex i) (by simpa only [index] using a.property)
  let code:A → Fin q:=fun a=>if h:a.val.val < i.val then ⟨a.val.val,by have:=i.isLt;omega⟩
    else ⟨a.val.val-1,by have:=a.val.isLt;have:=ne a;omega⟩
  have inj:Function.Injective code := by
    intro a b same
    dsimp only [code] at same
    split at same <;> split at same
    all_goals apply Subtype.ext
    all_goals apply Fin.ext
    all_goals have values:=congrArg Fin.val same
    all_goals dsimp only [Fin.val_mk] at values
    all_goals have:=ne a
    all_goals have:=ne b
    all_goals change a.val.val=b.val.val
    all_goals omega
  have count:=Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_fin,contacts,A] using count

private def cappedVertex {V:Type u} {edge:V → V → Prop} {p r:Nat}
    (P:Path edge (p+1)) (Q:Path edge (r+1)) (i j:Fin (p+1)) (t:Fin (r+3)):V:=
  if first:t.val=0 then P.vertex i
  else if middle:t.val < r+2 then Q.vertex ⟨t.val-1,by omega⟩
  else P.vertex j

private def cappedPath {V:Type u} {edge:V → V → Prop} {p r:Nat}
    (P:Path edge (p+1)) (Q:Path edge (r+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (ordered:i.val < j.val)
    (enter:edge (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:edge (Q.vertex ⟨r,by omega⟩) (P.vertex j)):Path edge (r+3) where
  vertex:=cappedVertex P Q i j
  injective:=by
    intro a b same
    have aa:=a.isLt
    have bb:=b.isLt
    unfold cappedVertex at same
    by_cases a0:a.val=0 <;> by_cases b0:b.val=0
    · exact Fin.ext (by omega)
    · simp only [dite_eq_left a0,dite_eq_right b0] at same
      by_cases bm:b.val < r+2
      · simp only [dite_eq_left bm] at same
        exact False.elim (apart _ _ same)
      · simp only [dite_eq_right bm] at same
        have indices:=congrArg Fin.val (P.injective same)
        omega
    · simp only [dite_eq_right a0,dite_eq_left b0] at same
      by_cases am:a.val < r+2
      · simp only [dite_eq_left am] at same
        exact False.elim (apart _ _ same.symm)
      · simp only [dite_eq_right am] at same
        have indices:=congrArg Fin.val (P.injective same)
        omega
    · simp only [dite_eq_right a0,dite_eq_right b0] at same
      by_cases am:a.val < r+2 <;> by_cases bm:b.val < r+2
      · simp only [dite_eq_left am,dite_eq_left bm] at same
        have values:=congrArg Fin.val (Q.injective same)
        change a.val-1=b.val-1 at values
        exact Fin.ext (by omega)
      · simp only [dite_eq_left am,dite_eq_right bm] at same
        exact False.elim (apart _ _ same.symm)
      · simp only [dite_eq_right am,dite_eq_left bm] at same
        exact False.elim (apart _ _ same)
      · exact Fin.ext (by omega)
  step:=by
    intro t
    have ht:=t.isLt
    by_cases first:t.val=0
    · have next:¬t.val+1=0:=by omega
      have middle:t.val+1 < r+2:=by omega
      have index:t.val+1-1=0:=by omega
      simpa only [cappedVertex,dite_eq_left first,dite_eq_right next,dite_eq_left middle,index] using enter
    · by_cases inside:t.val < r+1
      · have here:t.val < r+2:=by omega
        have next:¬t.val+1=0:=by omega
        have middle:t.val+1 < r+2:=by omega
        have index:t.val+1-1=(t.val-1)+1:=by omega
        simpa only [cappedVertex,dite_eq_right first,dite_eq_left here,dite_eq_right next,dite_eq_left middle,index] using Q.step ⟨t.val-1,by omega⟩
      · have here:t.val < r+2:=by omega
        have next:¬t.val+1=0:=by omega
        have middle:¬t.val+1 < r+2:=by omega
        have index:t.val-1=r:=by omega
        simpa only [cappedVertex,dite_eq_right first,dite_eq_left here,dite_eq_right next,dite_eq_right middle,index] using leave

/-- Actual outside path plus its two physical attachments gives the
precise one/two-edge extension for a compatible gap. -/
theorem bridge_detour {V:Type u} {edge:V → V → Prop} {p r:Nat}
    (P:Path edge (p+1)) (Q:Path edge (r+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (ordered:i.val < j.val) (lower:i.val+r ≤ j.val) (upper:j.val ≤ i.val+r+1)
    (enter:edge (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:edge (Q.vertex ⟨r,by omega⟩) (P.vertex j)):Extends P := by
  let D:=cappedPath P Q apart i j ordered enter leave
  have first:D.vertex ⟨0,by omega⟩=P.vertex i:=by simp [D,cappedPath,cappedVertex]
  have last:D.vertex ⟨r+2,by omega⟩=P.vertex j:=by simp [D,cappedPath,cappedVertex]
  apply PathExtension.from_detour P D i j ordered (by omega) (by omega) first last
  intro t positive below k
  change P.vertex k≠cappedVertex P Q i j t
  simpa only [cappedVertex,dite_eq_right (show ¬t.val=0 by omega),dite_eq_left below] using
    apart k ⟨t.val-1,by omega⟩

/-- Algebra used by both long-branch budgets. Its inputs are recruited
contacts; the final graph theorem will not take these budgets as premises. -/
private theorem ratio_budget (p q h f t a:Nat) (long:5 ≤ h) (order:h+2=q)
    (length:6*h ≤ p) (base:5 ≤ a) (flank:2*f ≤ p+a) (middle:h*t ≤ 2*(p+q+1)):
    f+t+3*q ≤ p+a+18 := by
  by_contra tooLarge
  have total:p+a+19 ≤ f+t+3*q:=by omega
  have fm:=Nat.mul_le_mul_left h flank
  have tm:=Nat.mul_le_mul_left 2 middle
  have all:=Nat.mul_le_mul_left (2*h) total
  have mono:=Nat.mul_le_mul_left (h-4) length
  have restore:h-4+4=h:=by omega
  have lhs:(h-4)*(6*h)+24*h=6*h*h:=by
    calc
      _ = 6*h*((h-4)+4):=by ring
      _ = _:=by rw [restore]
  have rhs:(h-4)*p+4*p=h*p:=by rw [←Nat.add_mul,restore]
  have model:6*h*h+4*p ≤ h*p+24*h:=by omega
  have scale:5*h ≤ a*h:=Nat.mul_le_mul_right h base
  simp only [←order] at tm all
  ring_nf at fm tm all model scale
  omega

/-- Exact partitions in the two real complements transfer the global
minimum degree to the four real rows, with no witness-view restriction. -/
private theorem outside_four_surplus {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ K L:Nat}
    (P:Path edge (p+1)) (T:Path (outsideEdge P) (q+1))
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ) (W:Fin 4 → Outside P)
    (budgetP:fourSum (fun r=>contacts P (W r).val)+3*q ≤ p+K)
    (budgetQ:fourSum (fun r=>contacts T (W r)) ≤ 4*q+L):
    Fintype.card (Outside T)+34 ≤ K+L+fourSum (fun r=>outsideContacts T (W r)) := by
  have d0:=minimum (W 0).val
  have d1:=minimum (W 1).val
  have d2:=minimum (W 2).val
  have d3:=minimum (W 3).val
  have p0:=degree_split P (W 0).val
  have p1:=degree_split P (W 1).val
  have p2:=degree_split P (W 2).val
  have p3:=degree_split P (W 3).val
  have q0:=degree_split T (W 0)
  have q1:=degree_split T (W 1)
  have q2:=degree_split T (W 2)
  have q3:=degree_split T (W 3)
  change degree edge (W 0).val=contacts P (W 0).val+degree (outsideEdge P) (W 0) at p0
  change degree edge (W 1).val=contacts P (W 1).val+degree (outsideEdge P) (W 1) at p1
  change degree edge (W 2).val=contacts P (W 2).val+degree (outsideEdge P) (W 2) at p2
  change degree edge (W 3).val=contacts P (W 3).val+degree (outsideEdge P) (W 3) at p3
  have first:=card_outside P
  have second:=card_outside T
  dsimp only [fourSum] at budgetP budgetQ ⊢
  simp only [Fintype.card_eq_nat_card] at first second dense ⊢
  omega

/-- Disjoint interior pairs are counted in the actual Q-to-P incidence
relation. The recruited pair has the successor needed by its four-window,
including when q is even. -/
theorem recruit_interior_pair {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (symm:∀x y,edge x y → edge y x) (P:Path edge (p+1)) (Q:Path edge (q+1))
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P) (long:7 ≤ q):
    ∃k:Nat,∃room:k+3 ≤ q,
      (q-2)*(contacts P (Q.vertex ⟨k+1,by omega⟩)+contacts P (Q.vertex ⟨k+2,by omega⟩)) ≤ 2*(p+q+1) := by
  classical
  let L:Nat:=(q-1)/2
  have div:=Nat.mod_add_div (q-1) 2
  have rem:=Nat.mod_lt (q-1) (by omega : 0 < 2)
  have positive:0 < L:=by dsimp [L];omega
  have lower:q-2 ≤ 2*L:=by dsimp [L];omega
  have upper:2*L ≤ q-1:=by dsimp [L];omega
  let pair:Fin L → Fin 2 → Fin (q+1):=fun j b=>⟨2*j.val+b.val+1,by have:=j.isLt;have:=b.isLt;omega⟩
  have pairInj:Function.Injective (fun jb:Fin L×Fin 2=>pair jb.1 jb.2) := by
    intro a b same
    have values:=congrArg Fin.val same
    change 2*a.1.val+a.2.val+1=2*b.1.val+b.2.val+1 at values
    have:=a.2.isLt
    have:=b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let value:Fin L → Nat:=fun j=>contacts P (Q.vertex (pair j 0))+contacts P (Q.vertex (pair j 1))
  have total:(∑j:Fin L,value j) ≤ p+q+1 := by
    let code:{a:(Fin L×Fin 2)×Fin (p+1)//edge (Q.vertex (pair a.1.1 a.1.2)) (P.vertex a.2)} → 
        {ij:Fin (p+1)×Fin (q+1)//edge (P.vertex ij.1) (Q.vertex ij.2)}:=fun a=>
      ⟨(a.val.2,pair a.val.1.1 a.val.1.2),symm _ _ a.property⟩
    have inj:Function.Injective code := by
      intro a b same
      have values:=congrArg Subtype.val same
      have left:=congrArg Prod.fst values
      have right:=pairInj (congrArg Prod.snd values)
      exact Subtype.ext (Prod.ext right left)
    have bound:=Fintype.card_le_of_injective code inj
    have eqsum:Fintype.card {a:(Fin L×Fin 2)×Fin (p+1)//edge (Q.vertex (pair a.1.1 a.1.2)) (P.vertex a.2)}=
        ∑j:Fin L,value j := by
      let e:{a:(Fin L×Fin 2)×Fin (p+1)//edge (Q.vertex (pair a.1.1 a.1.2)) (P.vertex a.2)}≃
        (Σj:Fin L,Σb:Fin 2,{i:Fin (p+1)//edge (Q.vertex (pair j b)) (P.vertex i)}):={
          toFun:=fun a=>⟨a.val.1.1,a.val.1.2,⟨a.val.2,a.property⟩⟩
          invFun:=fun a=>⟨((a.1,a.2.1),a.2.2.val),a.2.2.property⟩
          left_inv:=by intro a;rcases a with ⟨⟨⟨j,b⟩,i⟩,h⟩;rfl
          right_inv:=by intro a;rcases a with ⟨j,b,⟨i,h⟩⟩;rfl }
      have two:(Finset.univ:Finset (Fin 2))={0,1}:=by decide
      simpa [Fintype.card_sigma,two,value,contacts] using Fintype.card_congr e
    rw [eqsum] at bound
    have upperContacts:CombSweep.contactCount P Q ≤ p+q+1 := by
      by_contra tooMany
      obtain ⟨R,first,last,_⟩:=CombSweep.extend_two (fun {_ _} e=>symm _ _ e) P Q apart (by omega)
      exact absent ⟨2,by omega,by omega,R,first,last⟩
    exact bound.trans upperContacts
  have existsValue:∃v:Nat,∃j:Fin L,value j=v:=⟨value ⟨0,positive⟩,⟨0,positive⟩,rfl⟩
  obtain ⟨j,eqmin⟩:=Nat.find_spec existsValue
  have minimal (i:Fin L):value j ≤ value i := by
    rw [eqmin]
    exact Nat.find_min' existsValue ⟨i,rfl⟩
  have minSum:L*value j ≤ ∑i:Fin L,value i := by
    have b:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin L)))=>minimal i)
    simpa using b
  have scaled: (q-2)*value j ≤ 2*(p+q+1) := by
    have first:=Nat.mul_le_mul_right (value j) lower
    have second:=Nat.mul_le_mul_left 2 (minSum.trans total)
    have rearrange:2*L*value j=2*(L*value j):=by ring
    rw [rearrange] at first
    exact first.trans second
  refine ⟨2*j.val,by have:=j.isLt;omega,?_⟩
  exact scaled

/-- The high-flank branch uses epsilon=3 with its STRICT threshold.
At distance five the already built short branch supplies an actual exterior
replacement with the old endpoints, rather than a numerical length alone. -/
private theorem dense_flanks_extension {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (k:Nat) (room:k+3 ≤ q)
    (flanks:p+6 < 2*(contacts P (Q.vertex ⟨k,by omega⟩)+contacts P (Q.vertex ⟨k+3,by omega⟩))):
    Extends P := by
  by_contra absent
  have nc (v:Fin (q+1)) (i j:Fin (p+1)) (adj:i.val+1=j.val):
      ¬(edge (Q.vertex v) (P.vertex i) ∧ edge (Q.vertex v) (P.vertex j)) := by
    rintro ⟨first,last⟩
    exact absent (CommonNeighborExtension.consecutive symm P (Q.vertex v) (fun i=>apart i v) i j adj first last)
  obtain ⟨i,j,lower,upper,first,last⟩:=PathDoubleSweep.single_path (epsilon:=3) (by omega) P
    (Q.vertex ⟨k,by omega⟩) (Q.vertex ⟨k+3,by omega⟩) (nc _) (nc _) flanks
  let S:=Q.window (D:=3) ⟨k,by omega⟩
  have separate:∀a b,P.vertex a≠S.vertex b:=fun a b=>apart a ⟨k+b.val,by have:=b.isLt;omega⟩
  have enter:edge (P.vertex i) (S.vertex ⟨0,by omega⟩):=by
    simpa only [S,Path.window,Nat.add_zero] using symm _ _ first
  have leave:edge (S.vertex ⟨3,by omega⟩) (P.vertex j):=last
  by_cases near:j.val ≤ i.val+4
  · exact absent (bridge_detour P S separate i j (by omega) lower near enter leave)
  · have gap:j.val=i.val+5:=by omega
    rcases small_outside_extension symm loopless minimum dense P S separate (by omega) (by omega) with ready|outside
    · exact absent ready
    · obtain ⟨d,dl,du,R,rf,rl,rapart⟩:=outside
      have actualEnter:edge (P.vertex i) (R.vertex ⟨0,by omega⟩):=by rw [rf];exact enter
      have actualLeave:edge (R.vertex ⟨3+d,by omega⟩) (P.vertex j):=by rw [rl];exact leave
      exact absent (bridge_detour P R rapart i j (by omega) (by omega) (by omega) actualEnter actualLeave)

/-- BFG4.7, the long outside-path branch. All low-contact windows,
common neighbours and exterior routes are recruited in the actual graph. -/
theorem large_outside_extension {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (long:7 ≤ q) (length:6*(q-2) ≤ p):Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases extended:Extends P
  · exact Or.inl extended
  · apply Or.inr
    apply from_lifted_extension P Q apart
    obtain ⟨k,room,middle⟩:=recruit_interior_pair symm P Q apart extended long
    have flank:2*(contacts P (Q.vertex ⟨k,by omega⟩)+contacts P (Q.vertex ⟨k+3,by omega⟩)) ≤ p+6 := by
      by_contra many
      exact extended (dense_flanks_extension symm loopless minimum dense P Q apart k room (by omega))
    let T:=liftOutside P Q apart
    let W0:=firstRows T k room
    have symmA:∀u v:Outside P,outsideEdge P u v  →  outsideEdge P v u:=fun u v e=>symm u.val v.val e
    have looplessA:∀u:Outside P,¬outsideEdge P u u:=fun u e=>loopless u.val e
    have budgetP0:fourSum (fun r=>contacts P (W0 r).val)+3*q ≤ p+24 := by
      have b:=ratio_budget p q (q-2)
        (contacts P (Q.vertex ⟨k,by omega⟩)+contacts P (Q.vertex ⟨k+3,by omega⟩))
        (contacts P (Q.vertex ⟨k+1,by omega⟩)+contacts P (Q.vertex ⟨k+2,by omega⟩))
        6 (by omega) (by omega) length (by omega) flank middle
      change contacts P (Q.vertex ⟨k+0,by omega⟩)+contacts P (Q.vertex ⟨k+1,by omega⟩)+
        contacts P (Q.vertex ⟨k+2,by omega⟩)+contacts P (Q.vertex ⟨k+3,by omega⟩)+3*q ≤ p+24
      simpa only [Nat.add_zero] using (by omega :
        contacts P (Q.vertex ⟨k,by omega⟩)+contacts P (Q.vertex ⟨k+1,by omega⟩)+
        contacts P (Q.vertex ⟨k+2,by omega⟩)+contacts P (Q.vertex ⟨k+3,by omega⟩)+3*q ≤ p+24)
    have budgetQ0:fourSum (fun r=>contacts T (W0 r)) ≤ 4*q+0 := by
      have bound (r:Fin 4):contacts T (W0 r) ≤ q:=contacts_at_vertex_bound looplessA T ⟨k+r.val,by have:=r.isLt;omega⟩
      have b0:=bound 0
      have b1:=bound 1
      have b2:=bound 2
      have b3:=bound 3
      dsimp only [fourSum]
      omega
    have surplus0:=outside_four_surplus P T minimum dense W0 budgetP0 budgetQ0
    have dense0:Fintype.card (Outside T)+6 < fourSum (fun r=>outsideContacts T (W0 r)):=by omega
    obtain ⟨i,j,ordered,b,c,different,bi,bj,ci,cj⟩:=two_common_neighbours (V:=Outside T)
      (fun r (b:Outside T)=>outsideEdge P (W0 r) b.val) (by
        simpa only [fourSum,outsideContacts,Fintype.card_eq_nat_card] using dense0)
    have actualDifferent:b.val≠c.val:=fun same=>different (Subtype.ext same)
    have physicalDifferent:b.val.val≠c.val.val:=fun same=>actualDifferent (Subtype.ext same)
    have bFirst:outsideEdge P b.val (firstRows T k room i):=symmA _ _ bi
    have bLast:outsideEdge P b.val (firstRows T k room j):=symmA _ _ bj
    have cFirst:outsideEdge P c.val (firstRows T k room i):=symmA _ _ ci
    have cLast:outsideEdge P c.val (firstRows T k room j):=symmA _ _ cj
    have flank1:2*(contacts P b.val.val+contacts P c.val.val) ≤ p+5 := by
      by_contra many
      apply extended
      exact CommonNeighborExtension.extend_through_common symm loopless P b.val.val c.val.val (W0 i).val
        physicalDifferent b.val.property c.val.property (W0 i).property
        (symm _ _ bi) ci (by omega)
    let W1:=gapRows T k (by omega) b.val c.val
    have budgetP1:fourSum (fun r=>contacts P (W1 r).val)+3*q ≤ p+23 := by
      have bound:=ratio_budget p q (q-2) (contacts P b.val.val+contacts P c.val.val)
        (contacts P (Q.vertex ⟨k+1,by omega⟩)+contacts P (Q.vertex ⟨k+2,by omega⟩))
        5 (by omega) (by omega) length (by omega) flank1 middle
      change contacts P b.val.val+contacts P c.val.val+
        contacts P (Q.vertex ⟨k+1,by omega⟩)+contacts P (Q.vertex ⟨k+2,by omega⟩)+3*q ≤ p+23
      omega
    have budgetQ1:fourSum (fun r=>contacts T (W1 r)) ≤ 4*q+4 := by
      have b0:=contacts_bound T (W1 0)
      have b1:=contacts_bound T (W1 1)
      have b2:=contacts_bound T (W1 2)
      have b3:=contacts_bound T (W1 3)
      dsimp only [fourSum]
      omega
    have surplus1:=outside_four_surplus P T minimum dense W1 budgetP1 budgetQ1
    have dense1:Fintype.card (Outside T) < fourSum (fun r=>outsideContacts T (W1 r)):=by omega
    obtain ⟨a,d,separate,w,first,last⟩:=one_common_neighbour (V:=Outside T)
      (fun r (w:Outside T)=>outsideEdge P (W1 r) w.val) (by
        simpa only [fourSum,outsideContacts,Fintype.card_eq_nat_card] using dense1)
    exact close_fans symmA looplessA T k room b.val c.val actualDifferent b.property c.property
      i j ordered bFirst bLast cFirst cLast a d separate w.val w.property first last

/-- BFG4.7 with its full graph domain and its original global margin.
Both branches construct a simple extension of one or two edges with the
prescribed endpoints; the Q alternative stays outside EVERY vertex of P. -/
theorem extend_two_paths {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (long:3 ≤ q) (length:6*(q-2) ≤ p):Extends P ∨ OutsideExtension P Q := by
  by_cases small:q ≤ 6
  · exact small_outside_extension symm loopless minimum dense P Q apart long small
  · exact large_outside_extension symm loopless minimum dense P Q apart (by omega) length

#check extend_two_paths
#print axioms extend_two_paths
#check recruit_interior_pair
#print axioms recruit_interior_pair
#check bridge_detour
#print axioms bridge_detour
#check two_common_neighbours
#print axioms two_common_neighbours
#check one_common_neighbour
#print axioms one_common_neighbour
#check outside_degree_budget
#print axioms outside_degree_budget
#check dense_initial_fan
#print axioms dense_initial_fan
#check dense_second_fan
#print axioms dense_second_fan
#check close_fans
#print axioms close_fans
#check carrier_or_extension
#print axioms carrier_or_extension
#check small_outside_extension
#print axioms small_outside_extension
end Erdos556External.TwoPathExtension
