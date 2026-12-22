module
public meta import Lean.PrivateName
import all Erdos556External.CommonNeighborExtension

namespace Erdos556External.C38CommonNeighborParity
open Erdos556.OddWindows CommonNeighborExtension PathExtension
open PathDoubleSweep (contacts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "c38CommonFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CommonNeighborExtension name.getId))

private theorem hits {A B C:Type u} [Fintype A] [Fintype B] [Fintype C]
    (f:A→C) (g:B→C) (injF:Function.Injective f) (injG:Function.Injective g)
    (special:A) (only:∀a b,f a=g b → a=special)
    (large : Fintype.card C+1≤Fintype.card A+Fintype.card B) :
    ∀ x : C,(∃ a,f a=x) ∨ (∃ b,g b=x) := by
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
  have full : Function.Surjective code :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by
      simp only [Fintype.card_sum,Fintype.card_option] at bound ⊢
      omega⟩).2
  intro x
  obtain ⟨a|b,same⟩ := full (some x)
  · have h : a≠special := by intro h; simp [code,h] at same
    exact Or.inl ⟨a,Option.some.inj (by simpa [code,h] using same)⟩
  exact Or.inr ⟨b,Option.some.inj same⟩

private theorem diagram {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (x y z:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y) (freshZ:∀k,P.vertex k≠z)
    (xz:edge x z) (zy:edge z y)
    (dense:p+5≤2*(contacts P x+contacts P y)) (absent:¬Extends P) :
    ∀ k : Fin (p+4),
      (∃ i : Fin (p+1),edge x (P.vertex i) ∧ (k.val=i.val+2 ∨ k.val=i.val+3)) ∨
      (∃ i : Fin (p+1),edge y (P.vertex i) ∧ (k.val=i.val ∨ k.val=i.val+1)) := by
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
  have noTwo (a b : AdjacentPair P x y) (separated : a.left.val+1<b.left.val) : False := by
    have endRoom : b.left.val<p := by have := b.right.isLt;have := b.consecutive;omega
    have indexA : (⟨a.left.val+1,by omega⟩ : Fin (p+1))=a.right := Fin.ext a.consecutive
    have indexB : (⟨b.left.val+1,by omega⟩ : Fin (p+1))=b.right := Fin.ext b.consecutive
    exact absent (rotate_pairs symm P x y different freshX freshY a.left b.left separated endRoom
      a.enter b.enter (indexA.symm ▸ a.leave) (indexB.symm ▸ b.leave))
  have unique (pair:AdjacentPair P x y):pair.left=a0.left := by
    by_contra differentIndices
    have ne:pair.left.val≠a0.left.val:=fun eq=>differentIndices (Fin.ext eq)
    by_cases ordered:a0.left.val<pair.left.val
    · have gap:a0.left.val+1<pair.left.val := by
        by_contra noGap
        exact noX a0.left pair.left (by omega) ⟨a0.enter,pair.enter⟩
      exact noTwo a0 pair gap
    · have gap:pair.left.val+1<a0.left.val := by
        by_contra noGap
        exact noX pair.left a0.left (by omega) ⟨pair.enter,a0.enter⟩
      exact noTwo pair a0 gap
  let A:={i:Fin (p+1)//edge x (P.vertex i)}
  let B:={j:Fin (p+1)//edge y (P.vertex j)}
  let f:Fin 2×A→Fin (p+4):=fun a=>⟨a.2.val.val+2+a.1.val,by have:=a.2.val.isLt;have:=a.1.isLt;omega⟩
  let g:Fin 2×B→Fin (p+4):=fun b=>⟨b.2.val.val+b.1.val,by have:=b.2.val.isLt;have:=b.1.isLt;omega⟩
  have injF:Function.Injective f := by
    intro a b same
    exact (c38CommonFact% Erdos556External.CommonNeighborExtension.doubled_code_injective) P x noX 2 (congrArg Fin.val same)
  have injG:Function.Injective g := by
    intro a b same
    exact (c38CommonFact% Erdos556External.CommonNeighborExtension.doubled_code_injective) P y noY 0 (congrArg Fin.val same)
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
  have large : Fintype.card (Fin (p+4))+1 ≤ Fintype.card (Fin 2×A)+Fintype.card (Fin 2×B) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    change p+4+1≤2*contacts P x+2*contacts P y
    omega
  intro k
  rcases hits f g injF injG special only large k with ⟨a,same⟩|⟨b,same⟩
  · have val := congrArg Fin.val same
    change a.2.val.val+2+a.1.val=k.val at val
    exact Or.inl ⟨a.2.val,a.2.property,by have := a.1.isLt;omega⟩
  have val := congrArg Fin.val same
  change b.2.val.val+b.1.val=k.val at val
  exact Or.inr ⟨b.2.val,b.2.property,by have := b.1.isLt;omega⟩

theorem extend {V : Type u} {edge : V→V→Prop} {p : Nat}
    (symm : ∀ x y,edge x y→edge y x) (loopless : ∀ x,¬edge x x)
    (P : Path edge (p+1)) (x y z : V) (different : x≠y)
    (freshX : ∀ k,P.vertex k≠x) (freshY : ∀ k,P.vertex k≠y) (freshZ : ∀ k,P.vertex k≠z)
    (xz : edge x z) (zy : edge z y)
    (parity : p%4=3) (dense : p+5≤2*(contacts P x+contacts P y)) : Extends P := by
  classical
  by_contra absent
  have one := diagram symm loopless P x y z different freshX freshY freshZ xz zy dense absent
  have two := diagram symm loopless P y x z different.symm freshY freshX freshZ
    (symm _ _ zy) (symm _ _ xz) (by omega) absent
  have ends (u v : V)
      (covers : ∀ k : Fin (p+4),
        (∃ i : Fin (p+1),edge u (P.vertex i) ∧ (k.val=i.val+2 ∨ k.val=i.val+3)) ∨
        (∃ i : Fin (p+1),edge v (P.vertex i) ∧ (k.val=i.val ∨ k.val=i.val+1))) :
      edge v (P.vertex ⟨0,by omega⟩) ∧ edge u (P.vertex ⟨p,by omega⟩) := by
    constructor
    · rcases covers ⟨0,by omega⟩ with ⟨i,h,gap⟩|⟨i,h,gap⟩
      · exfalso
        change 0=i.val+2 ∨ 0=i.val+3 at gap
        omega
      change 0=i.val ∨ 0=i.val+1 at gap
      have pos : i=(⟨0,by omega⟩ : Fin (p+1)) := Fin.ext (by change i.val=0; omega)
      rwa [pos] at h
    rcases covers ⟨p+3,by omega⟩ with ⟨i,h,gap⟩|⟨i,h,gap⟩
    · change p+3=i.val+2 ∨ p+3=i.val+3 at gap
      have pos : i=(⟨p,by omega⟩ : Fin (p+1)) := Fin.ext (by have := i.isLt;change i.val=p;omega)
      rwa [pos] at h
    exfalso
    change p+3=i.val ∨ p+3=i.val+1 at gap
    have := i.isLt
    omega
  have xy := ends x y one
  have yx := ends y x two
  have advance (u v : V) (uv : u≠v) (freshU : ∀ k,P.vertex k≠u) (freshV : ∀ k,P.vertex k≠v)
      (uz : edge u z) (zv : edge z v)
      (covers : ∀ k : Fin (p+4),
        (∃ i : Fin (p+1),edge u (P.vertex i) ∧ (k.val=i.val+2 ∨ k.val=i.val+3)) ∨
        (∃ i : Fin (p+1),edge v (P.vertex i) ∧ (k.val=i.val ∨ k.val=i.val+1)))
      (i : Nat) (room : i+4≤p) (uBefore : edge u (P.vertex ⟨i,by omega⟩))
      (vBefore : edge v (P.vertex ⟨i,by omega⟩)) : edge v (P.vertex ⟨i+4,by omega⟩) := by
    rcases covers ⟨i+4,by omega⟩ with ⟨j,hit,gap⟩|⟨j,hit,gap⟩
    · change i+4=j.val+2 ∨ i+4=j.val+3 at gap
      rcases gap with gap|gap
      · exact (absent (via_common symm loopless P v u z uv.symm freshV freshU freshZ
          (symm _ _ zv) (symm _ _ uz) ⟨i,by omega⟩ j (by change i+2≤j.val;omega)
          (by change j.val≤i+3;omega) vBefore hit)).elim
      exact (absent (consecutive symm P u freshU ⟨i,by omega⟩ j
        (by change i+1=j.val;omega) uBefore hit)).elim
    change i+4=j.val ∨ i+4=j.val+1 at gap
    rcases gap with gap|gap
    · have eq : j=(⟨i+4,by omega⟩ : Fin (p+1)) := Fin.ext gap.symm
      rwa [eq] at hit
    exact (absent (via_common symm loopless P u v z uv freshU freshV freshZ uz zv ⟨i,by omega⟩ j
      (by change i+2≤j.val;omega) (by change j.val≤i+3;omega) uBefore hit)).elim
  have both (k : Nat) (room : 4*k≤p) :
      edge x (P.vertex ⟨4*k,by omega⟩) ∧ edge y (P.vertex ⟨4*k,by omega⟩) := by
    induction k with
    | zero => exact ⟨yx.1,xy.1⟩
    | succ k ih =>
      have before := ih (by omega)
      have next := advance x y different freshX freshY xz zy one (4*k) (by omega) before.1 before.2
      have other := advance y x different.symm freshY freshX (symm _ _ zy) (symm _ _ xz)
        two (4*k) (by omega) before.2 before.1
      exact ⟨by simpa only [Nat.mul_succ] using other,by simpa only [Nat.mul_succ] using next⟩
  have hit := (both (p/4) (by omega)).1
  exact absent (via_common symm loopless P x y z different freshX freshY freshZ xz zy
    ⟨4*(p/4),by omega⟩ ⟨p,by omega⟩ (by change 4*(p/4)+2≤p;omega)
    (by change p≤4*(p/4)+3;omega) hit yx.2)

#print axioms extend
end Erdos556External.C38CommonNeighborParity
