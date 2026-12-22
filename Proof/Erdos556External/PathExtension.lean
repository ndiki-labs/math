module
import all Erdos556External.TwoPathJoin
import all Erdos556External.PathSegmentSplice
import all Erdos556.IndexedPaths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! Private proof candidate, Christian Hissibini. Selected source BFG4.5:
Weakly Pancyclic Graphs, §4.2. Construct an actual one/two-edge extension
from the four real degrees. The physical outside vertices, short attachments
and endpoint preservation are retained. No recruitment premise is to be
substituted for the four-degree inequality at the final root. -/
namespace Erdos556External.PathExtension
open Erdos556.OddWindows
open PathDoubleSweep (contacts)
open scoped Classical
universe u
set_option autoImplicit false

/-- An actual simple path, one or two edges longer, with unchanged ends. -/
def Extends {V : Type u} {edge : V → V → Prop} {p : Nat}
    (P : Path edge (p+1)) : Prop :=
  ∃d:Nat,1≤d ∧ d≤2 ∧ ∃R:Path edge (p+d+1),
    R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨p+d,by omega⟩=P.vertex ⟨p,by omega⟩

/-- Transport actual contacts along a covering pair of paths. The cover
must be supplied by a real vertex construction; no degree hypothesis occurs. -/
theorem contacts_le_of_cover {V : Type u} {edge : V → V → Prop} {p a b : Nat}
    (P : Path edge (p+1)) (A : Path edge (a+1)) (B : Path edge (b+1))
    (cover : ∀i,(∃j,A.vertex j=P.vertex i) ∨ (∃j,B.vertex j=P.vertex i)) (v : V) :
    contacts P v ≤ contacts A v+contacts B v := by
  classical
  have choice (i:Fin (p+1)) : ∃s:Sum (Fin (a+1)) (Fin (b+1)),
      Sum.elim A.vertex B.vertex s=P.vertex i := by
    rcases cover i with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨Sum.inl j,hj⟩
    · exact ⟨Sum.inr j,hj⟩
  let rep := fun i => Classical.choose (choice i)
  have repr (i) : Sum.elim A.vertex B.vertex (rep i)=P.vertex i := Classical.choose_spec (choice i)
  let old := {i:Fin (p+1) // edge v (P.vertex i)}
  let left := {j:Fin (a+1) // edge v (A.vertex j)}
  let right := {j:Fin (b+1) // edge v (B.vertex j)}
  let f : old → Sum left right := fun i => match h:rep i.val with
    | Sum.inl j => Sum.inl ⟨j,by have eq:=repr i.val;rw [h] at eq;change A.vertex j=P.vertex i.val at eq;simpa only [eq] using i.property⟩
    | Sum.inr j => Sum.inr ⟨j,by have eq:=repr i.val;rw [h] at eq;change B.vertex j=P.vertex i.val at eq;simpa only [eq] using i.property⟩
  let value : Sum left right → V := Sum.elim (fun j=>A.vertex j.val) (fun j=>B.vertex j.val)
  have physical (i:old) : value (f i)=P.vertex i.val := by
    dsimp only [f]
    split <;> rename_i j h <;> have eq:=repr i.val <;> rw [h] at eq <;> exact eq
  have injective : Function.Injective f := by
    intro i j same
    have vertices : P.vertex i.val=P.vertex j.val := by rw [←physical i,←physical j,same]
    exact Subtype.ext (P.injective vertices)
  have count := Fintype.card_le_of_injective f injective
  simpa only [Fintype.card_sum,contacts,old,left,right] using count

private theorem transport_ends {V : Type u} {edge : V → V → Prop} {p n t : Nat}
    (equal:n=t) (P:Path edge (p+1)) (R:Path edge (n+1))
    (first:R.vertex ⟨0,Nat.zero_lt_succ n⟩=P.vertex ⟨0,Nat.zero_lt_succ p⟩)
    (last:R.vertex ⟨n,Nat.lt_succ_self n⟩=P.vertex ⟨p,Nat.lt_succ_self p⟩) :
    ∃R:Path edge (t+1),R.vertex ⟨0,Nat.zero_lt_succ t⟩=P.vertex ⟨0,Nat.zero_lt_succ p⟩ ∧
      R.vertex ⟨t,Nat.lt_succ_self t⟩=P.vertex ⟨p,Nat.lt_succ_self p⟩ := by
  subst t
  exact ⟨R,first,last⟩

/-- A real fresh vertex next to the prefix, together with the contact
budget on the original path, recruits the complete joining path. -/
theorem insert_one {V : Type u} {edge : V → V → Prop} {p : Nat}
    (symm : ∀x y,edge x y → edge y x) (loopless : ∀x,¬edge x x)
    (P : Path edge (p+1)) (k : Nat) (before : k<p) (x : V)
    (fresh : ∀j,P.vertex j≠x)
    (attach : edge (P.vertex ⟨k,by omega⟩) x)
    (dense : p+3≤contacts P x+contacts P (P.vertex ⟨k+1,by omega⟩)) : Extends P := by
  classical
  let A : Path edge (k+2) := {
    vertex t := if h:t.val<k+1 then P.vertex ⟨t.val,by omega⟩ else x
    injective := by
      intro s t same
      dsimp only at same
      split at same <;> split at same
      · have eq:=congrArg (fun j:Fin (p+1)=>j.val) (P.injective same)
        exact Fin.ext eq
      · exact False.elim (fresh _ same)
      · exact False.elim (fresh _ same.symm)
      · exact Fin.ext (by have := s.isLt;have := t.isLt;omega)
    step := by
      intro t
      have ht:=t.isLt
      by_cases inside:t.val<k
      · simpa only [dite_eq_left (show t.val<k+1 by omega),dite_eq_left (show t.val+1<k+1 by omega)] using P.step ⟨t.val,by omega⟩
      · have atEnd:t.val=k := by omega
        simpa only [atEnd,dite_eq_left (show k<k+1 by omega),dite_eq_right (show ¬k+1<k+1 by omega)] using attach }
  let B : Path edge ((p-k-1)+1) := {
    vertex t := P.vertex ⟨p-t.val,by have := t.isLt;omega⟩
    injective := by
      intro s t same
      have eq:=congrArg Fin.val (P.injective same)
      change p-s.val=p-t.val at eq
      have := s.isLt;have := t.isLt
      exact Fin.ext (by omega)
    step := by
      intro t
      have ht:=t.isLt
      have step := symm _ _ (P.step ⟨p-t.val-1,by omega⟩)
      have eq:p-t.val-1+1=p-t.val := by omega
      have next:p-(t.val+1)=p-t.val-1 := by omega
      simpa only [eq,next] using step }
  have apart : ∀s t,A.vertex s≠B.vertex t := by
    intro s t same
    dsimp only [A] at same
    split at same
    · have eq:=congrArg Fin.val (P.injective same)
      change s.val=p-t.val at eq
      have := t.isLt
      omega
    · exact fresh _ same.symm
  have cover : ∀j,(∃s,A.vertex s=P.vertex j) ∨ (∃t,B.vertex t=P.vertex j) := by
    intro j
    by_cases left:j.val≤k
    · refine Or.inl ⟨⟨j.val,by omega⟩,?_⟩
      simp only [A,dite_eq_left (show j.val<k+1 by omega)]
    · refine Or.inr ⟨⟨p-j.val,by have := j.isLt;omega⟩,?_⟩
      have eq:p-(p-j.val)=j.val := by have := j.isLt;omega
      simp only [B,eq]
  have degreeX:=contacts_le_of_cover P A B cover x
  have degreeA:=contacts_le_of_cover P A B cover (P.vertex ⟨k+1,by omega⟩)
  have lastA : A.vertex ⟨k+1,by omega⟩=x := by simp [A]
  have lastB : B.vertex ⟨p-k-1,by omega⟩=P.vertex ⟨k+1,by omega⟩ := by
    have eq:p-(p-k-1)=k+1 := by omega
    simp only [B,eq]
  have budget : (k+1)+(p-k-1)+3≤
      contacts A (A.vertex ⟨k+1,by omega⟩)+contacts B (A.vertex ⟨k+1,by omega⟩)+
      contacts A (B.vertex ⟨p-k-1,by omega⟩)+contacts B (B.vertex ⟨p-k-1,by omega⟩) := by
    rw [lastA,lastB]
    omega
  obtain ⟨T,start,finish,support⟩ := TwoPathJoin.join_of_contact_budget symm loopless A B apart budget
  have ends : ∃T:Path edge ((k+1)+(p-k-1)+2),
      T.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      T.vertex ⟨(k+1)+(p-k-1)+1,by omega⟩=P.vertex ⟨p,by omega⟩ := by
    refine ⟨T,?_,?_⟩
    · simpa [A] using start
    · simpa [B] using finish
  have order:(k+1)+(p-k-1)=p := by omega
  obtain ⟨U,startU,endU⟩ := transport_ends (show (k+1)+(p-k-1)+1=p+1 by omega) P T (by simpa [A] using start) (by simpa [B] using finish)
  exact ⟨1,by omega,by omega,U,startU,endU⟩

/-- Consume a true fresh detour, deriving the precise one/two-edge gain. -/
theorem from_detour {V : Type u} {edge : V → V → Prop} {p s : Nat}
    (P : Path edge (p+1)) (D : Path edge (s+1))
    (i j:Fin (p+1)) (ordered:i.val<j.val)
    (longer:j.val<i.val+s) (bounded:i.val+s≤j.val+2)
    (first:D.vertex ⟨0,by omega⟩=P.vertex i)
    (last:D.vertex ⟨s,by omega⟩=P.vertex j)
    (fresh:∀t:Fin (s+1),0<t.val → t.val<s → ∀k,P.vertex k≠D.vertex t) : Extends P := by
  have ji:=j.isLt
  obtain ⟨R,start,finish,_⟩:=PathSegmentSplice.replace_segment P D (by omega) i j ordered first last fresh
  let d:=i.val+s-j.val
  have gain:1≤d ∧ d≤2 := by dsimp [d];omega
  have len:p-j.val+i.val+s=p+d := by dsimp [d];omega
  have result:∃R:Path edge (p-j.val+i.val+s+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p-j.val+i.val+s,by omega⟩=P.vertex ⟨p,by omega⟩ := ⟨R,start,finish⟩
  exact ⟨d,gain.1,gain.2,transport_ends len P R start finish⟩


/-- Reverse the actual order, retaining every vertex. -/
def reversed {V : Type u} {edge : V → V → Prop} {p : Nat}
    (symm : ∀x y,edge x y → edge y x) (P : Path edge (p+1)) : Path edge (p+1) where
  vertex i := P.vertex ⟨p-i.val,by have:=i.isLt;omega⟩
  injective := by
    intro i j same
    have eq:=congrArg Fin.val (P.injective same)
    change p-i.val=p-j.val at eq
    have:=i.isLt;have:=j.isLt
    exact Fin.ext (by omega)
  step := by
    intro i
    have hi:=i.isLt
    have step:=symm _ _ (P.step ⟨p-i.val-1,by omega⟩)
    have eq:p-i.val-1+1=p-i.val := by omega
    have next:p-(i.val+1)=p-i.val-1 := by omega
    simpa only [eq,next] using step

theorem contacts_reversed {V : Type u} {edge : V → V → Prop} {p : Nat}
    (symm : ∀x y,edge x y → edge y x) (P : Path edge (p+1)) (v:V) :
    contacts (reversed symm P) v=contacts P v := by
  classical
  let A:={i:Fin (p+1) // edge v (P.vertex i)}
  let B:={i:Fin (p+1) // edge v ((reversed symm P).vertex i)}
  let f:A→B:=fun i=>⟨⟨p-i.val.val,by have:=i.val.isLt;omega⟩,by
    change edge v (P.vertex ⟨p-(p-i.val.val),_⟩)
    have eq:p-(p-i.val.val)=i.val.val := by have:=i.val.isLt;omega
    simpa only [eq] using i.property⟩
  have inj:Function.Injective f := by
    intro i j same
    have eq:=congrArg (fun x:B=>x.val.val) same
    change p-i.val.val=p-j.val.val at eq
    exact Subtype.ext (Fin.ext (by have:=i.val.isLt;have:=j.val.isLt;omega))
  have onto:Function.Surjective f := by
    intro j
    refine ⟨⟨⟨p-j.val.val,by have:=j.val.isLt;omega⟩,j.property⟩,?_⟩
    apply Subtype.ext
    apply Fin.ext
    change p-(p-j.val.val)=j.val.val
    have:=j.val.isLt
    omega
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

theorem extends_reversed {V : Type u} {edge : V → V → Prop} {p : Nat}
    (symm : ∀x y,edge x y → edge y x) (P : Path edge (p+1))
    (back:Extends (reversed symm P)) : Extends P := by
  obtain ⟨d,lower,upper,R,first,last⟩:=back
  refine ⟨d,lower,upper,reversed symm R,?_,?_⟩
  · simpa [reversed] using last
  · simpa [reversed] using first

/-- The second orientation of the real one-vertex insertion. -/
theorem insert_one_right {V : Type u} {edge : V → V → Prop} {p : Nat}
    (symm : ∀x y,edge x y → edge y x) (loopless : ∀x,¬edge x x)
    (P : Path edge (p+1)) (k : Nat) (before:k<p) (x:V)
    (fresh:∀j,P.vertex j≠x) (attach:edge (P.vertex ⟨k+1,by omega⟩) x)
    (dense:p+3≤contacts P x+contacts P (P.vertex ⟨k,by omega⟩)) : Extends P := by
  let Q:=reversed symm P
  have eq:p-(p-k-1)=k+1 := by omega
  have next:p-(p-k-1+1)=k := by omega
  have enter:edge (Q.vertex ⟨p-k-1,by omega⟩) x := by simpa only [Q,reversed,eq] using attach
  have budget:p+3≤contacts Q x+contacts Q (Q.vertex ⟨p-k-1+1,by omega⟩) := by
    dsimp only [Q]
    rw [contacts_reversed,contacts_reversed]
    simpa only [reversed,next] using dense
  exact extends_reversed symm P (insert_one symm loopless Q (p-k-1) (by omega) x (fun _=>fresh _) enter budget)

private theorem from_list {V : Type u} {edge : V → V → Prop} {p s : Nat}
    (P:Path edge (p+1)) (i j:Fin (p+1)) (xs:List V)
    (ordered:i.val<j.val) (longer:j.val<i.val+s) (bounded:i.val+s≤j.val+2)
    (simple:Erdos556Splices.Simple edge xs) (len:xs.length=s+1)
    (first:xs.head?=some (P.vertex i)) (last:xs.getLast?=some (P.vertex j))
    (fresh:∀v∈xs,v≠P.vertex i → v≠P.vertex j → ∀k,P.vertex k≠v) : Extends P := by
  let D:=Erdos556.IndexedPaths.ofList xs simple len
  have firstD:D.vertex ⟨0,by omega⟩=P.vertex i := Erdos556.IndexedPaths.ofList_first xs simple len (by omega) _ first
  have lastD:D.vertex ⟨s,by omega⟩=P.vertex j := by
    simpa using Erdos556.IndexedPaths.ofList_last xs simple len (by omega) _ last
  apply from_detour P D i j ordered longer bounded firstD lastD
  intro t positive upper k
  have notFirst:D.vertex t≠P.vertex i := by
    intro same
    have index:=congrArg Fin.val (D.injective (same.trans firstD.symm))
    change t.val=0 at index
    omega
  have notLast:D.vertex t≠P.vertex j := by
    intro same
    have index:=congrArg Fin.val (D.injective (same.trans lastD.symm))
    change t.val=s at index
    omega
  exact fresh (D.vertex t) (List.getElem_mem _) notFirst notLast k

def beacon {V : Type u} {edge : V → V → Prop} {p : Nat}
    (P:Path edge (p+1)) (i:Nat) (room:i+3≤p) (x y:V) (r:Fin 4) : V :=
  if r.val=0 then x else if r.val=1 then P.vertex ⟨i+1,by omega⟩
  else if r.val=2 then P.vertex ⟨i+2,by omega⟩ else y

/-- Every one of the six actual common-neighbor configurations produces
an extension. The neighbor is outside all of P, including both endpoints. -/
theorem from_common_neighbor {V : Type u} {edge : V → V → Prop} {p : Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (i:Nat) (room:i+3≤p) (x y:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y)
    (enter:edge (P.vertex ⟨i,by omega⟩) x)
    (leave:edge y (P.vertex ⟨i+3,by omega⟩))
    (a b:Fin 4) (ordered:a.val<b.val) (z:V) (freshZ:∀k,P.vertex k≠z)
    (first:edge (beacon P i room x y a) z)
    (second:edge (beacon P i room x y b) z) : Extends P := by
  have xout:∀k,x≠P.vertex k:=fun k=>Ne.symm (freshX k)
  have yout:∀k,y≠P.vertex k:=fun k=>Ne.symm (freshY k)
  have zout:∀k,z≠P.vertex k:=fun k=>Ne.symm (freshZ k)
  have actual (r s:Fin (p+1)) (h:r.val≠s.val):P.vertex r≠P.vertex s :=
    fun same=>h (congrArg Fin.val (P.injective same))
  have d01:=actual ⟨i,by omega⟩ ⟨i+1,by omega⟩ (by simp)
  have d02:=actual ⟨i,by omega⟩ ⟨i+2,by omega⟩ (by change i≠i+2;omega)
  have d03:=actual ⟨i,by omega⟩ ⟨i+3,by omega⟩ (by change i≠i+3;omega)
  have d12:=actual ⟨i+1,by omega⟩ ⟨i+2,by omega⟩ (by change i+1≠i+2;omega)
  have d13:=actual ⟨i+1,by omega⟩ ⟨i+3,by omega⟩ (by change i+1≠i+3;omega)
  have d23:=actual ⟨i+2,by omega⟩ ⟨i+3,by omega⟩ (by change i+2≠i+3;omega)
  fin_cases a <;> fin_cases b
  all_goals try { norm_num at ordered }
  all_goals simp [beacon] at first second
  · have xz:x≠z:=fun eq=>loopless z (by simpa only [eq] using first)
    refine from_list P ⟨i,by omega⟩ ⟨i+1,by omega⟩ [P.vertex ⟨i,by omega⟩,x,z,P.vertex ⟨i+1,by omega⟩]
      (s:=3) (by change i<i+1;omega) (by change i+1<i+3;omega) (by change i+3≤i+1+2;omega) ⟨?_,?_⟩ rfl rfl rfl ?_
    · simp [List.nodup_cons,freshX,freshZ,xout,zout,xz,d01]
    · exact .cons enter (.cons first (.cons (symm _ _ second) (.single _)))
    · intro v mem left right k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact False.elim (left rfl)
      · exact freshX k
      · exact freshZ k
      · exact False.elim (right rfl)
  · have xz:x≠z:=fun eq=>loopless z (by simpa only [eq] using first)
    refine from_list P ⟨i,by omega⟩ ⟨i+2,by omega⟩ [P.vertex ⟨i,by omega⟩,x,z,P.vertex ⟨i+2,by omega⟩]
      (s:=3) (by change i<i+2;omega) (by change i+2<i+3;omega) (by change i+3≤i+2+2;omega) ⟨?_,?_⟩ rfl rfl rfl ?_
    · simp [List.nodup_cons,freshX,freshZ,xout,zout,xz,d02]
    · exact .cons enter (.cons first (.cons (symm _ _ second) (.single _)))
    · intro v mem left right k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact False.elim (left rfl)
      · exact freshX k
      · exact freshZ k
      · exact False.elim (right rfl)
  · have xz:x≠z:=fun eq=>loopless z (by simpa only [eq] using first)
    have yz:y≠z:=fun eq=>loopless z (by simpa only [eq] using second)
    refine from_list P ⟨i,by omega⟩ ⟨i+3,by omega⟩ [P.vertex ⟨i,by omega⟩,x,z,y,P.vertex ⟨i+3,by omega⟩]
      (s:=4) (by change i<i+3;omega) (by change i+3<i+4;omega) (by change i+4≤i+3+2;omega) ⟨?_,?_⟩ rfl rfl rfl ?_
    · simp [List.nodup_cons,freshX,freshY,freshZ,xout,yout,zout,xz,Ne.symm yz,different,d03]
    · exact .cons enter (.cons first (.cons (symm _ _ second) (.cons leave (.single _))))
    · intro v mem left right k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact False.elim (left rfl)
      · exact freshX k
      · exact freshZ k
      · exact freshY k
      · exact False.elim (right rfl)
  · refine from_list P ⟨i+1,by omega⟩ ⟨i+2,by omega⟩ [P.vertex ⟨i+1,by omega⟩,z,P.vertex ⟨i+2,by omega⟩]
      (s:=2) (by change i+1<i+2;omega) (by change i+2<i+1+2;omega) (by change i+1+2≤i+2+2;omega) ⟨?_,?_⟩ rfl rfl rfl ?_
    · simp [List.nodup_cons,freshZ,zout,d12]
    · exact .cons first (.cons (symm _ _ second) (.single _))
    · intro v mem left right k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact False.elim (left rfl)
      · exact freshZ k
      · exact False.elim (right rfl)
  · have yz:y≠z:=fun eq=>loopless z (by simpa only [eq] using second)
    refine from_list P ⟨i+1,by omega⟩ ⟨i+3,by omega⟩ [P.vertex ⟨i+1,by omega⟩,z,y,P.vertex ⟨i+3,by omega⟩]
      (s:=3) (by change i+1<i+3;omega) (by change i+3<i+1+3;omega) (by change i+1+3≤i+3+2;omega) ⟨?_,?_⟩ rfl rfl rfl ?_
    · simp [List.nodup_cons,freshY,freshZ,yout,zout,Ne.symm yz,d13]
    · exact .cons first (.cons (symm _ _ second) (.cons leave (.single _)))
    · intro v mem left right k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact False.elim (left rfl)
      · exact freshZ k
      · exact freshY k
      · exact False.elim (right rfl)
  · have yz:y≠z:=fun eq=>loopless z (by simpa only [eq] using second)
    refine from_list P ⟨i+2,by omega⟩ ⟨i+3,by omega⟩ [P.vertex ⟨i+2,by omega⟩,z,y,P.vertex ⟨i+3,by omega⟩]
      (s:=3) (by change i+2<i+3;omega) (by change i+3<i+2+3;omega) (by change i+2+3≤i+3+2;omega) ⟨?_,?_⟩ rfl rfl rfl ?_
    · simp [List.nodup_cons,freshY,freshZ,yout,zout,Ne.symm yz,d23]
    · exact .cons first (.cons (symm _ _ second) (.cons leave (.single _)))
    · intro v mem left right k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact False.elim (left rfl)
      · exact freshZ k
      · exact freshY k
      · exact False.elim (right rfl)

open scoped BigOperators

/-- Count real vertices satisfying a predicate, partitioning into the path
and its actual complement. No vertex outside the path is dropped. -/
theorem path_complement_card {V : Type u} [Fintype V] {edge : V → V → Prop} {p : Nat}
    (P:Path edge (p+1)) (pred:V→Prop) :
    Fintype.card {v // pred v}=Fintype.card {j:Fin (p+1) // pred (P.vertex j)}+
      Fintype.card {v // (∀j,P.vertex j≠v) ∧ pred v} := by
  classical
  let A:={j:Fin (p+1) // pred (P.vertex j)}
  let B:={v // (∀j,P.vertex j≠v) ∧ pred v}
  let f:Sum A B→{v // pred v}:=Sum.elim
    (fun j=>⟨P.vertex j.val,j.property⟩) (fun v=>⟨v.val,v.property.2⟩)
  have inj:Function.Injective f := by
    intro a b same
    have values:=congrArg Subtype.val same
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (P.injective values))
      | inr b => exact False.elim (b.property.1 a.val values)
    | inr a =>
      cases b with
      | inl b => exact False.elim (a.property.1 b.val values.symm)
      | inr b => exact congrArg Sum.inr (Subtype.ext values)
  have onto:Function.Surjective f := by
    intro v
    by_cases inside:∃j,P.vertex j=v.val
    · obtain ⟨j,hj⟩:=inside
      exact ⟨Sum.inl ⟨j,by simpa only [hj] using v.property⟩,Subtype.ext hj⟩
    · exact ⟨Sum.inr ⟨v.val,⟨fun j same=>inside ⟨j,same⟩,v.property⟩⟩,rfl⟩
  have count:=Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  simpa only [Fintype.card_sum] using count.symm

noncomputable def exteriorContacts {V : Type u} [Fintype V] {edge : V → V → Prop} {p : Nat}
    (P:Path edge (p+1)) (v:V) : Nat :=
  Fintype.card {w // (∀j,P.vertex j≠w) ∧ edge v w}

/-- In the absence of an extension, every actual exterior vertex is
adjacent to at most one of the four beacons. This is proved by the six
constructed paths, rather than assumed as a degree-counting premise. -/
private theorem exterior_degree_bound {V : Type u} [Fintype V] {edge : V → V → Prop} {p : Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (i:Nat) (room:i+3≤p) (x y:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y)
    (enter:edge (P.vertex ⟨i,by omega⟩) x)
    (leave:edge y (P.vertex ⟨i+3,by omega⟩)) (absent:¬Extends P) :
    exteriorContacts P x+exteriorContacts P (P.vertex ⟨i+1,by omega⟩)+
      exteriorContacts P (P.vertex ⟨i+2,by omega⟩)+exteriorContacts P y ≤
      Fintype.card {v:V // ∀j,P.vertex j≠v} := by
  classical
  let I:=Σr:Fin 4,{v:V // (∀j,P.vertex j≠v) ∧ edge (beacon P i room x y r) v}
  let drop:I→{v:V // ∀j,P.vertex j≠v}:=fun a=>⟨a.2.val,a.2.property.1⟩
  have inj:Function.Injective drop := by
    rintro ⟨r,v⟩ ⟨s,w⟩ same
    have eq:v.val=w.val:=congrArg Subtype.val same
    have indices:r=s := by
      by_contra differentIndices
      have ne:r.val≠s.val:=fun eq=>differentIndices (Fin.ext eq)
      by_cases ordered:r.val<s.val
      · exact absent (from_common_neighbor symm loopless P i room x y different freshX freshY enter leave r s ordered v.val v.property.1 v.property.2 (by simpa only [eq] using w.property.2))
      · exact absent (from_common_neighbor symm loopless P i room x y different freshX freshY enter leave s r (by omega) v.val v.property.1 (by simpa only [eq] using w.property.2) v.property.2)
    subst s
    have equal:v=w:=Subtype.ext eq
    subst w
    rfl
  have count:=Fintype.card_le_of_injective drop inj
  change Fintype.card (Σr:Fin 4,{v:V // (∀j,P.vertex j≠v) ∧ edge (beacon P i room x y r) v})≤_ at count
  simp only [Fintype.card_sigma] at count
  change (∑r:Fin 4,exteriorContacts P (beacon P i room x y r))≤_ at count
  have four:(Finset.univ:Finset (Fin 4))={0,1,2,3}:=by decide
  simpa [four,beacon,Nat.add_assoc] using count

/-- BFG4.5 at its stated degree threshold. All three alternatives are
recruited from the four real degrees: an outside common neighbor or one
of the two physical spanning joins. The output is a simple path of p+1
or p+2 edges with exactly the original endpoints. -/
theorem extend_from_four_degrees {V : Type u} [Fintype V] {edge : V → V → Prop} {p : Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (i:Nat) (room:i+3≤p) (x y:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y)
    (enter:edge (P.vertex ⟨i,by omega⟩) x)
    (leave:edge y (P.vertex ⟨i+3,by omega⟩))
    (dense:Fintype.card V+p+5≤Fintype.card {v // edge x v}+
      Fintype.card {v // edge (P.vertex ⟨i+1,by omega⟩) v}+
      Fintype.card {v // edge (P.vertex ⟨i+2,by omega⟩) v}+Fintype.card {v // edge y v}) : Extends P := by
  classical
  by_contra absent
  have firstBound:contacts P x+contacts P (P.vertex ⟨i+1,by omega⟩)≤p+2 := by
    by_contra tooMany
    exact absent (insert_one symm loopless P i (by omega) x freshX enter (by omega))
  have secondBound:contacts P y+contacts P (P.vertex ⟨i+2,by omega⟩)≤p+2 := by
    by_contra tooMany
    exact absent (insert_one_right symm loopless P (i+2) (by omega) y freshY (symm _ _ leave) (by omega))
  have outer:=exterior_degree_bound symm loopless P i room x y different freshX freshY enter leave absent
  have splitX:=path_complement_card P (edge x)
  have splitA:=path_complement_card P (edge (P.vertex ⟨i+1,by omega⟩))
  have splitB:=path_complement_card P (edge (P.vertex ⟨i+2,by omega⟩))
  have splitY:=path_complement_card P (edge y)
  change Fintype.card {v // edge x v}=contacts P x+exteriorContacts P x at splitX
  change Fintype.card {v // edge (P.vertex ⟨i+1,by omega⟩) v}=
    contacts P (P.vertex ⟨i+1,by omega⟩)+exteriorContacts P (P.vertex ⟨i+1,by omega⟩) at splitA
  change Fintype.card {v // edge (P.vertex ⟨i+2,by omega⟩) v}=
    contacts P (P.vertex ⟨i+2,by omega⟩)+exteriorContacts P (P.vertex ⟨i+2,by omega⟩) at splitB
  change Fintype.card {v // edge y v}=contacts P y+exteriorContacts P y at splitY
  have order:=path_complement_card P (fun _=>True)
  simp only [Fintype.card_subtype_true,Fintype.card_fin,and_true] at order
  omega

#check insert_one
#print axioms insert_one
#check from_detour
#print axioms from_detour
#check insert_one_right
#print axioms insert_one_right
#check from_common_neighbor
#print axioms from_common_neighbor
#check extend_from_four_degrees
#print axioms extend_from_four_degrees
end Erdos556External.PathExtension
