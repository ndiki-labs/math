module
import all Erdos556External.PathExtension
import Mathlib.Data.Fintype.Option

/-! Private candidate under Christian Hissibini, BFG4.6c at its exact
contact threshold. The equality case is handled by one-collision packing,
not a stronger assumed degree bound. Selected consumer: BFG4.7 and D3.
No module in the previously accepted source snapshots is modified. -/
namespace Erdos556External.CommonNeighborExtension
open Erdos556.OddWindows
open Erdos556External.PathExtension
open PathDoubleSweep (contacts)
open scoped Classical
universe u
set_option autoImplicit false

/-- Two injections with only one potentially colliding left input can
be packed into one extra slot. This is the exact-boundary counting step. -/
private theorem one_collision_bound {A B C:Type u} [Fintype A] [Fintype B] [Fintype C]
    (f:A→C) (g:B→C) (injF:Function.Injective f) (injG:Function.Injective g)
    (special:A) (only:∀a b,f a=g b → a=special) :
    Fintype.card A+Fintype.card B≤Fintype.card C+1 := by
  classical
  let code:Sum A B→Option C:=Sum.elim (fun a=>if a=special then none else some (f a)) (fun b=>some (g b))
  have inj:Function.Injective code := by
    intro a b same
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        by_cases ha:a=special
        · have hb:b=special := by
            by_contra hb
            simp only [code,Sum.elim_inl,ite_eq_left ha,ite_eq_right hb,reduceCtorEq] at same
          exact congrArg Sum.inl (ha.trans hb.symm)
        · have hb:b≠special := by
            intro hb
            simp only [code,Sum.elim_inl,ite_eq_right ha,ite_eq_left hb,reduceCtorEq] at same
          have values:f a=f b:=Option.some.inj (by simpa only [code,Sum.elim_inl,ite_eq_right ha,ite_eq_right hb] using same)
          exact congrArg Sum.inl (injF values)
      | inr b =>
        by_cases ha:a=special
        · simp only [code,Sum.elim_inl,Sum.elim_inr,ite_eq_left ha,reduceCtorEq] at same
        · have values:f a=g b:=Option.some.inj (by simpa only [code,Sum.elim_inl,Sum.elim_inr,ite_eq_right ha] using same)
          exact False.elim (ha (only a b values))
    | inr a =>
      cases b with
      | inl b =>
        by_cases hb:b=special
        · simp only [code,Sum.elim_inl,Sum.elim_inr,ite_eq_left hb,reduceCtorEq] at same
        · have values:f b=g a:=Option.some.inj (by simpa only [code,Sum.elim_inl,Sum.elim_inr,ite_eq_right hb] using same.symm)
          exact False.elim (hb (only b a values))
      | inr b =>
        exact congrArg Sum.inr (injG (Option.some.inj same))
  have bound:=Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_sum,Fintype.card_option] using bound

/-- A single fresh vertex between two consecutive neighbors constructs
an actual one-edge extension, rather than a numerical obstruction. -/
theorem consecutive {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (P:Path edge (p+1)) (x:V)
    (fresh:∀k,P.vertex k≠x) (i j:Fin (p+1)) (adjacent:i.val+1=j.val)
    (first:edge x (P.vertex i)) (last:edge x (P.vertex j)) : Extends P := by
  have distinct:P.vertex i≠P.vertex j:=fun same=>by
    have eq:=congrArg Fin.val (P.injective same)
    omega
  have outside:∀k,x≠P.vertex k:=fun k=>Ne.symm (fresh k)
  let D:Path edge 3:=Erdos556.IndexedPaths.ofList [P.vertex i,x,P.vertex j]
    ⟨by simp [List.nodup_cons,fresh,outside,distinct],.cons (symm _ _ first) (.cons last (.single _))⟩ rfl
  apply PathExtension.from_detour P D i j (by omega) (by omega) (by omega) rfl rfl
  intro t positive upper k
  have middle:t.val=1 := by have:=t.isLt;omega
  simpa [D,Erdos556.IndexedPaths.ofList,middle] using fresh k

/-- The real outside two-edge link produces extensions at distances2/3. -/
theorem via_common {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (x y z:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y) (freshZ:∀k,P.vertex k≠z)
    (xz:edge x z) (zy:edge z y) (i j:Fin (p+1))
    (lower:i.val+2≤j.val) (upper:j.val≤i.val+3)
    (first:edge x (P.vertex i)) (last:edge y (P.vertex j)) : Extends P := by
  have distinct:P.vertex i≠P.vertex j:=fun same=>by
    have eq:=congrArg Fin.val (P.injective same)
    omega
  have xzNe:x≠z:=fun eq=>loopless z (by simpa only [eq] using xz)
  have zyNe:z≠y:=fun eq=>loopless y (by simpa only [eq] using zy)
  have xout:∀k,x≠P.vertex k:=fun k=>Ne.symm (freshX k)
  have yout:∀k,y≠P.vertex k:=fun k=>Ne.symm (freshY k)
  have zout:∀k,z≠P.vertex k:=fun k=>Ne.symm (freshZ k)
  let D:Path edge 5:=Erdos556.IndexedPaths.ofList [P.vertex i,x,z,y,P.vertex j]
    ⟨by simp [List.nodup_cons,freshX,freshY,freshZ,xout,yout,zout,different,xzNe,zyNe,distinct],
     .cons (symm _ _ first) (.cons xz (.cons zy (.cons last (.single _))))⟩ rfl
  apply PathExtension.from_detour P D i j (by omega) (by omega) (by omega) rfl rfl
  intro t positive below k
  have cases:t.val=1 ∨ t.val=2 ∨ t.val=3 := by have:=t.isLt;omega
  rcases cases with h|h|h
  · simpa [D,Erdos556.IndexedPaths.ofList,h] using freshX k
  · simpa [D,Erdos556.IndexedPaths.ofList,h] using freshZ k
  · simpa [D,Erdos556.IndexedPaths.ofList,h] using freshY k

private def rotationTag {p:Nat} (i j:Fin (p+1)) (separated:i.val+1<j.val)
    (endRoom:j.val<p) (t:Fin (p+3)) : Sum (Fin (p+1)) (Sum Unit Unit) :=
  if headPart:t.val≤i.val then .inl ⟨t.val,by have:=i.isLt;omega⟩
  else if first:t.val=i.val+1 then .inr (.inl ())
  else if middle:t.val≤j.val+1 then .inl ⟨i.val+j.val+2-t.val,by omega⟩
  else if second:t.val=j.val+2 then .inr (.inr ())
  else .inl ⟨t.val-2,by have:=t.isLt;omega⟩

private theorem rotationTag_injective {p:Nat} (i j:Fin (p+1)) (separated:i.val+1<j.val)
    (endRoom:j.val<p) : Function.Injective (rotationTag i j separated endRoom) := by
  intro s t same
  unfold rotationTag at same
  repeat' first | split at same
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.mk.injEq,reduceCtorEq] at same
  all_goals apply Fin.ext
  all_goals have:=s.isLt
  all_goals have:=t.isLt
  all_goals omega

private def decode {V:Type u} {edge:V→V→Prop} {p:Nat}
    (P:Path edge (p+1)) (x y:V) : Sum (Fin (p+1)) (Sum Unit Unit)→V :=
  Sum.elim P.vertex (Sum.elim (fun _=>x) (fun _=>y))

private theorem decode_injective {V:Type u} {edge:V→V→Prop} {p:Nat}
    (P:Path edge (p+1)) (x y:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y) : Function.Injective (decode P x y) := by
  intro a b same
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (P.injective same)
    | inr b => cases b with
      | inl b => exact False.elim (freshX a same)
      | inr b => exact False.elim (freshY a same)
  | inr a =>
    cases b with
    | inl b => cases a with
      | inl a => exact False.elim (freshX b same.symm)
      | inr a => exact False.elim (freshY b same.symm)
    | inr b =>
      cases a with
      | inl a => cases b with
        | inl b => cases a;cases b;rfl
        | inr b => exact False.elim (different same)
      | inr a => cases b with
        | inl b => exact False.elim (different same.symm)
        | inr b => cases a;cases b;rfl

/-- Rotation of two separated real adjacent pairs. All p+1 original
vertices and the two fresh vertices occupy distinct places. -/
theorem rotate_pairs {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (P:Path edge (p+1)) (x y:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y)
    (i j:Fin (p+1)) (separated:i.val+1<j.val) (endRoom:j.val<p)
    (xi:edge x (P.vertex i)) (xj:edge x (P.vertex j))
    (yi:edge y (P.vertex ⟨i.val+1,by omega⟩))
    (yj:edge y (P.vertex ⟨j.val+1,by omega⟩)) : Extends P := by
  let R:Path edge (p+3):={
    vertex t:=decode P x y (rotationTag i j separated endRoom t)
    injective:=(decode_injective P x y different freshX freshY).comp (rotationTag_injective i j separated endRoom)
    step:=by
      intro t
      have ht:=t.isLt
      by_cases headPart:t.val<i.val
      · have a:t.val≤i.val:=by omega
        have b:t.val+1≤i.val:=by omega
        simpa only [rotationTag,dite_eq_left a,dite_eq_left b,decode,Sum.elim_inl] using P.step ⟨t.val,by omega⟩
      · by_cases start:t.val=i.val
        · have next:¬t.val+1≤i.val:=by omega
          have right:t.val+1=i.val+1:=by omega
          have here:t.val≤i.val:=by omega
          have leftIndex:(⟨t.val,by have:=i.isLt;omega⟩:Fin (p+1))=i:=Fin.ext start
          have actual:edge (P.vertex ⟨t.val,by have:=i.isLt;omega⟩) x:=by
            rw [leftIndex]
            exact symm _ _ xi
          simpa only [rotationTag,dite_eq_left here,dite_eq_right next,dite_eq_left right,decode,Sum.elim_inl,Sum.elim_inr] using actual
        · by_cases atX:t.val=i.val+1
          · have before:¬t.val≤i.val:=by omega
            have after:¬t.val+1≤i.val:=by omega
            have notX:¬t.val+1=i.val+1:=by omega
            have middle:t.val+1≤j.val+1:=by omega
            have index:i.val+j.val+2-(t.val+1)=j.val:=by omega
            simpa only [rotationTag,dite_eq_right before,dite_eq_left atX,dite_eq_right after,dite_eq_right notX,dite_eq_left middle,decode,Sum.elim_inl,Sum.elim_inr,index] using xj
          · have afterX:i.val+1<t.val:=by omega
            by_cases middle:t.val<j.val+1
            · have before:¬t.val≤i.val:=by omega
              have noX:¬t.val=i.val+1:=by omega
              have beforeNext:¬t.val+1≤i.val:=by omega
              have noNextX:¬t.val+1=i.val+1:=by omega
              have here:t.val≤j.val+1:=by omega
              have next:t.val+1≤j.val+1:=by omega
              have index:i.val+j.val+2-t.val-1+1=i.val+j.val+2-t.val:=by omega
              have nextIndex:i.val+j.val+2-(t.val+1)=i.val+j.val+2-t.val-1:=by omega
              have step:=symm _ _ (P.step ⟨i.val+j.val+2-t.val-1,by omega⟩)
              simpa only [rotationTag,dite_eq_right before,dite_eq_right noX,dite_eq_right beforeNext,dite_eq_right noNextX,dite_eq_left here,dite_eq_left next,decode,Sum.elim_inl,index,nextIndex] using step
            · by_cases atMiddleEnd:t.val=j.val+1
              · have before:¬t.val≤i.val:=by omega
                have noX:¬t.val=i.val+1:=by omega
                have here:t.val≤j.val+1:=by omega
                have beforeNext:¬t.val+1≤i.val:=by omega
                have noNextX:¬t.val+1=i.val+1:=by omega
                have after:¬t.val+1≤j.val+1:=by omega
                have atY:t.val+1=j.val+2:=by omega
                have index:i.val+j.val+2-t.val=i.val+1:=by omega
                simpa only [rotationTag,dite_eq_right before,dite_eq_right noX,dite_eq_left here,dite_eq_right beforeNext,dite_eq_right noNextX,dite_eq_right after,dite_eq_left atY,decode,Sum.elim_inl,Sum.elim_inr,index] using symm _ _ yi
              · by_cases atY:t.val=j.val+2
                · have before:¬t.val≤i.val:=by omega
                  have noX:¬t.val=i.val+1:=by omega
                  have here:¬t.val≤j.val+1:=by omega
                  have beforeNext:¬t.val+1≤i.val:=by omega
                  have noNextX:¬t.val+1=i.val+1:=by omega
                  have after:¬t.val+1≤j.val+1:=by omega
                  have nextY:¬t.val+1=j.val+2:=by omega
                  have index:t.val+1-2=j.val+1:=by omega
                  simpa only [rotationTag,dite_eq_right before,dite_eq_right noX,dite_eq_right here,dite_eq_left atY,dite_eq_right beforeNext,dite_eq_right noNextX,dite_eq_right after,dite_eq_right nextY,decode,Sum.elim_inl,Sum.elim_inr,index] using yj
                · have before:¬t.val≤i.val:=by omega
                  have noX:¬t.val=i.val+1:=by omega
                  have here:¬t.val≤j.val+1:=by omega
                  have beforeNext:¬t.val+1≤i.val:=by omega
                  have noNextX:¬t.val+1=i.val+1:=by omega
                  have after:¬t.val+1≤j.val+1:=by omega
                  have nextY:¬t.val+1=j.val+2:=by omega
                  have index:t.val+1-2=t.val-2+1:=by omega
                  simpa only [rotationTag,dite_eq_right before,dite_eq_right noX,dite_eq_right here,dite_eq_right atY,dite_eq_right beforeNext,dite_eq_right noNextX,dite_eq_right after,dite_eq_right nextY,decode,Sum.elim_inl,index] using P.step ⟨t.val-2,by omega⟩ }
  refine ⟨2,by omega,by omega,R,?_,?_⟩
  · simp [R,rotationTag,decode]
  · have a:¬p+2≤i.val:=by have:=i.isLt;omega
    have b:¬p+2=i.val+1:=by have:=i.isLt;omega
    have c:¬p+2≤j.val+1:=by omega
    have d:¬p+2=j.val+2:=by omega
    simp only [R,rotationTag,dite_eq_right a,dite_eq_right b,dite_eq_right c,dite_eq_right d,decode,Sum.elim_inl,Nat.add_sub_cancel]

/-- A pair consists of actual edges at consecutive physical path indices. -/
structure AdjacentPair {V:Type u} {edge:V→V→Prop} {p:Nat}
    (P:Path edge (p+1)) (x y:V) where
  left:Fin (p+1)
  right:Fin (p+1)
  consecutive:left.val+1=right.val
  enter:edge x (P.vertex left)
  leave:edge y (P.vertex right)

private theorem doubled_code_injective {V:Type u} {edge:V→V→Prop} {p:Nat}
    (P:Path edge (p+1)) (v:V)
    (noConsecutive:∀i j:Fin (p+1),i.val+1=j.val→¬(edge v (P.vertex i) ∧ edge v (P.vertex j)))
    (offset:Nat) : Function.Injective (fun s:Fin 2×{i:Fin (p+1)//edge v (P.vertex i)}=>
      s.2.val.val+offset+s.1.val) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ same
  change i.val.val+offset+s.val=j.val.val+offset+t.val at same
  have si:=s.isLt
  have ti:=t.isLt
  have indices:i.val.val=j.val.val := by
    by_contra different
    by_cases ordered:i.val.val<j.val.val
    · exact noConsecutive i.val j.val (by omega) ⟨i.property,j.property⟩
    · exact noConsecutive j.val i.val (by omega) ⟨j.property,i.property⟩
  apply Prod.ext
  · apply Fin.ext
    change s.val=t.val
    omega
  · exact Subtype.ext (Fin.ext indices)

/-- Recruit two separated pairs at the original, non-strict degree bound.
The absence premise is solely a reductio interface for the final consumer. -/
theorem recruit_two_pairs {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (x y z:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y) (freshZ:∀k,P.vertex k≠z)
    (xz:edge x z) (zy:edge z y)
    (dense:p+6≤2*(contacts P x+contacts P y)) (absent:¬Extends P) :
    ∃a b:AdjacentPair P x y,a.left.val+1<b.left.val := by
  classical
  have noX:∀i j:Fin (p+1),i.val+1=j.val→¬(edge x (P.vertex i) ∧ edge x (P.vertex j)) := by
    intro i j adjacent both
    exact absent (consecutive symm P x freshX i j adjacent both.1 both.2)
  have noY:∀i j:Fin (p+1),i.val+1=j.val→¬(edge y (P.vertex i) ∧ edge y (P.vertex j)) := by
    intro i j adjacent both
    exact absent (consecutive symm P y freshY i j adjacent both.1 both.2)
  obtain ⟨i,j,lower,upper,first,last⟩ := PathDoubleSweep.single_path (epsilon:=1) (by omega) P x y noX noY (by omega)
  have adjacent:i.val+1=j.val := by
    by_contra differentIndices
    exact absent (via_common symm loopless P x y z different freshX freshY freshZ xz zy i j (by omega) upper first last)
  let a0:AdjacentPair P x y:=⟨i,j,adjacent,first,last⟩
  by_contra noTwo
  have unique (pair:AdjacentPair P x y):pair.left=a0.left := by
    by_contra differentIndices
    have ne:pair.left.val≠a0.left.val:=fun eq=>differentIndices (Fin.ext eq)
    by_cases ordered:a0.left.val<pair.left.val
    · have gap:a0.left.val+1<pair.left.val := by
        by_contra noGap
        exact noX a0.left pair.left (by omega) ⟨a0.enter,pair.enter⟩
      exact noTwo ⟨a0,pair,gap⟩
    · have gap:pair.left.val+1<a0.left.val := by
        by_contra noGap
        exact noX pair.left a0.left (by omega) ⟨pair.enter,a0.enter⟩
      exact noTwo ⟨pair,a0,gap⟩
  let A:={i:Fin (p+1)//edge x (P.vertex i)}
  let B:={j:Fin (p+1)//edge y (P.vertex j)}
  let f:Fin 2×A→Fin (p+4):=fun a=>⟨a.2.val.val+2+a.1.val,by have:=a.2.val.isLt;have:=a.1.isLt;omega⟩
  let g:Fin 2×B→Fin (p+4):=fun b=>⟨b.2.val.val+b.1.val,by have:=b.2.val.isLt;have:=b.1.isLt;omega⟩
  have injF:Function.Injective f := by
    intro a b same
    exact doubled_code_injective P x noX 2 (congrArg Fin.val same)
  have injG:Function.Injective g := by
    intro a b same
    exact doubled_code_injective P y noY 0 (congrArg Fin.val same)
  let special:Fin 2×A:=(⟨0,by decide⟩,⟨a0.left,a0.enter⟩)
  have only:∀a b,f a=g b→a=special := by
    intro a b same
    have values:=congrArg Fin.val same
    change a.2.val.val+2+a.1.val=b.2.val.val+b.1.val at values
    have ai:=a.1.isLt
    have bi:=b.1.isLt
    have adjacent:a.2.val.val+1=b.2.val.val := by
      by_contra far
      exact absent (via_common symm loopless P x y z different freshX freshY freshZ xz zy a.2.val b.2.val (by omega) (by omega) a.2.property b.2.property)
    let pair:AdjacentPair P x y:=⟨a.2.val,b.2.val,adjacent,a.2.property,b.2.property⟩
    have indices:a.2.val=a0.left:=unique pair
    have zero:a.1.val=0:=by omega
    apply Prod.ext
    · exact Fin.ext zero
    · exact Subtype.ext indices
  have count:=one_collision_bound f g injF injG special only
  simp only [Fintype.card_prod,Fintype.card_fin] at count
  change 2*contacts P x+2*contacts P y≤p+4+1 at count
  omega

/-- BFG4.6c with the stated threshold, including the even equality case.
The two pairs and the rotation are recruited inside the proof. -/
theorem extend_through_common {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (x y z:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y) (freshZ:∀k,P.vertex k≠z)
    (xz:edge x z) (zy:edge z y)
    (dense:p+6≤2*(contacts P x+contacts P y)) : Extends P := by
  classical
  by_contra absent
  obtain ⟨a,b,separated⟩:=recruit_two_pairs symm loopless P x y z different freshX freshY freshZ xz zy dense absent
  have endRoom:b.left.val<p:=by have:=b.right.isLt;have:=b.consecutive;omega
  have indexA:(⟨a.left.val+1,by omega⟩:Fin (p+1))=a.right:=Fin.ext a.consecutive
  have indexB:(⟨b.left.val+1,by omega⟩:Fin (p+1))=b.right:=Fin.ext b.consecutive
  have first:edge y (P.vertex ⟨a.left.val+1,by omega⟩):=by rw [indexA];exact a.leave
  have last:edge y (P.vertex ⟨b.left.val+1,by omega⟩):=by rw [indexB];exact b.leave
  exact absent (rotate_pairs symm P x y different freshX freshY a.left b.left separated endRoom a.enter b.enter first last)

#check consecutive
#print axioms consecutive
#check via_common
#print axioms via_common
#check rotate_pairs
#print axioms rotate_pairs
#check recruit_two_pairs
#print axioms recruit_two_pairs
#check extend_through_common
#print axioms extend_through_common
end Erdos556External.CommonNeighborExtension
