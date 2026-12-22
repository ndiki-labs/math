module
import all Erdos556External.GraphPathComponents
import all Erdos556External.RootedWalkJoin

namespace Erdos556External.C30EarCounting

open SimpleGraph PathExtension TwoPathExtension
open scoped Classical BigOperators
set_option autoImplicit false
universe u

/-- The interior of the walk lies off the original support. -/
def IsEar {V : Type u} (H : SimpleGraph V) (B : Finset V) {a b : V}
    (w : H.Walk a b) : Prop :=
  w.IsPath ∧ 2≤w.length ∧ ∀ v∈w.support, v∈B → v=a ∨ v=b

theorem exists_ear {V : Type u} [Fintype V] (H : SimpleGraph V)
    (B : Finset V) {stock : Nat}
    (minimum : ∀ v,stock≤degree H.Adj v)
    (leaves : ∀ v∈B, ∃ z, z∉B ∧ H.Adj v z)
    (budget : Fintype.card V<B.card+B.card*stock) :
    ∃ a ∈ B, ∃ b ∈ B, a≠b ∧ ∃ w : H.Walk a b, IsEar H B w := by
  classical
  let Outside := (Finset.univ : Finset V) \ B
  let K := H.induce (Outside : Set V)
  have away (z : ↥Outside) : z.val∉B := (Finset.mem_sdiff.mp z.property).2
  by_contra none
  have separated (a b : ↥B) (different : a≠b) (x y : ↥Outside)
      (ax : H.Adj a.val x.val) (by' : H.Adj b.val y.val) : ¬K.Reachable x y := by
    intro reached
    obtain ⟨p,simple⟩ := reached.exists_isPath
    let forget : K →g H := ⟨Subtype.val,fun h=>h⟩
    let middle : H.Walk x.val y.val := p.map forget
    have simpleMiddle : middle.IsPath :=
      (Walk.isPath_map_iff_of_injective (f:=forget) Subtype.val_injective).2 simple
    have offMiddle (v : V) (seen : v∈middle.support) : v∉B := by
      rw [show middle.support=p.support.map Subtype.val from Walk.support_map forget p] at seen
      obtain ⟨z,_,eq⟩ := List.mem_map.mp seen
      exact eq ▸ away z
    let pre := Walk.cons ax middle
    have preSimple : pre.IsPath :=
      (Walk.cons_isPath_iff ax middle).2 ⟨simpleMiddle,fun h=>offMiddle _ h a.property⟩
    have newEnd : b.val∉pre.support := by
      intro h
      change b.val∈a.val::middle.support at h
      rcases List.mem_cons.mp h with eq|hit
      · exact different (Subtype.ext eq.symm)
      exact offMiddle _ hit b.property
    let E := pre.concat by'.symm
    apply none
    refine ⟨a.val,a.property,b.val,b.property,fun eq=>different (Subtype.ext eq),E,?_⟩
    refine ⟨(Walk.isPath_concat (p:=pre) by'.symm).2 ⟨preSimple,newEnd⟩,?_,?_⟩
    · simp [E,pre,Walk.length_concat,Walk.length_cons]
    intro v h hv
    have support : E.support=a.val::(middle.support++[b.val]) := by
      simp [E,pre,Walk.support_concat,Walk.support_cons]
    rw [support] at h
    rcases List.mem_cons.mp h with first|rest
    · exact Or.inl first
    rcases List.mem_append.mp rest with inner|last
    · exact False.elim (offMiddle v inner hv)
    exact Or.inr (by simpa using last)
  have unique (z : ↥Outside) (a b : ↥B)
      (az : H.Adj a.val z.val) (bz : H.Adj b.val z.val) : a=b := by
    by_contra different
    exact separated a b different z z az bz (show K.Reachable z z from ⟨Walk.nil⟩)
  have pick (a : ↥B) : ∃ z : ↥Outside,H.Adj a.val z.val := by
    obtain ⟨z,fresh,edge⟩ := leaves a.val a.property
    exact ⟨⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fresh⟩⟩,edge⟩
  choose lead lead_edge using pick
  let C (a : ↥B) := {z : ↥Outside // K.Reachable (lead a) z}
  have cardC (a : ↥B) : stock≤Fintype.card (C a) := by
    let root : C a := ⟨lead a,⟨Walk.nil⟩⟩
    let N := {v : V // H.Adj (lead a).val v}
    let map (v : N) : C a :=
      if free : v.val∈Outside then
        let w : ↥Outside := ⟨v.val,free⟩
        ⟨w,⟨Walk.cons (show K.Adj (lead a) w from v.property) Walk.nil⟩⟩
      else root
    have inCore (v : N) (h : v.val∉Outside) : v.val∈B := by
      by_contra outside
      exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩)
    have value (v : N) (hv : v.val∈Outside) : (map v).val.val=v.val := by simp [map,hv]
    have lost (v : N) (hv : v.val∉Outside) : (map v).val.val=(lead a).val := by simp [map,hv,root]
    have once : Function.Injective map := by
      intro x y eq
      have eqV := congrArg (fun v : C a=>v.val.val) eq
      by_cases hx : x.val∈Outside <;> by_cases hy : y.val∈Outside
      · exact Subtype.ext ((value x hx).symm.trans (eqV.trans (value y hy)))
      · exact (H.irrefl ((value x hx).symm.trans (eqV.trans (lost y hy)) ▸ x.property)).elim
      · exact (H.irrefl ((value y hy).symm.trans (eqV.symm.trans (lost x hx)) ▸ y.property)).elim
      have same := unique (lead a) ⟨x.val,inCore x hx⟩ ⟨y.val,inCore y hy⟩ x.property.symm y.property.symm
      exact Subtype.ext (congrArg (fun z : ↥B=>z.val) same)
    exact (minimum (lead a).val).trans (Fintype.card_le_of_injective map once)
  let send (s : Σ a : ↥B,C a) : ↥Outside := s.2.val
  have once : Function.Injective send := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have eqXY : x.val=y.val := e
    by_cases same : a=b
    · subst b
      have eq : x=y := Subtype.ext eqXY
      subst y
      rfl
    have join : K.Reachable (lead a) (lead b) :=
      x.property.trans (eqXY.symm ▸ y.property).symm
    exact False.elim (separated a b same (lead a) (lead b) (lead_edge a) (lead_edge b) join)
  have all := Fintype.card_le_of_injective send once
  rw [Fintype.card_sigma] at all
  have paid := Finset.sum_le_sum (s:=(Finset.univ : Finset ↥B)) (fun x _=>cardC x)
  have rooms : Fintype.card ↥Outside + B.card = Fintype.card V := by
    rw [Fintype.card_coe]
    have fits := Finset.card_le_univ B
    rw [show Outside.card=Fintype.card V-B.card by
      dsimp [Outside]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]]
    omega
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,Nat.nsmul_eq_mul] at paid
  omega

#print axioms exists_ear
end Erdos556External.C30EarCounting
