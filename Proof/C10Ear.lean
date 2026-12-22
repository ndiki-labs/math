module
public meta import Lean.PrivateName
import all C30EarAugment

namespace Erdos556External.C10Ear
open SimpleGraph PathExtension TwoPathExtension C30EarAugment C30EarCounting
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

theorem exists_ear {V : Type u} [Fintype V] (H : SimpleGraph V)
    (B : Finset V) {stock : Nat}
    (minimum : ∀ v,2≤degree H.Adj v)
    (paired : ∀ x y,H.Adj x y → 3≤max (degree H.Adj x) (degree H.Adj y))
    (triple : ∀ x y z,x≠z→H.Adj x y→H.Adj y z→
      stock≤max (max (degree H.Adj x) (degree H.Adj y)) (degree H.Adj z))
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
    obtain ⟨u,fromA,enough⟩ : ∃ u : ↥Outside,K.Reachable (lead a) u ∧ 3≤degree H.Adj u.val := by
      have more : ∃ y : V,H.Adj (lead a).val y ∧ y≠a.val := by
        by_contra none
        let N := {y : V // H.Adj (lead a).val y}
        have only (y : N) : y.val=a.val := by
          by_contra wrong
          exact none ⟨y.val,y.property,wrong⟩
        have small : degree H.Adj (lead a).val ≤ 1 := by
          have once : Function.Injective (fun _ : N=>(0 : Fin 1)) :=
            fun x y _=>Subtype.ext ((only x).trans (only y).symm)
          exact (Fintype.card_le_of_injective _ once).trans_eq (Fintype.card_fin _)
        have := minimum (lead a).val
        omega
      obtain ⟨y,edge,ne⟩ := more
      have outsideY : y∉B := by
        intro hy
        have eq := unique (lead a) ⟨y,hy⟩ a edge.symm (lead_edge a)
        exact ne (congrArg (fun z : ↥B=>z.val) eq)
      let t : ↥Outside := ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outsideY⟩⟩
      rcases le_max_iff.mp (paired _ _ edge) with high|high
      · exact ⟨lead a,⟨Walk.nil⟩,high⟩
      exact ⟨t,⟨Walk.cons (show K.Adj (lead a) t from edge) Walk.nil⟩,high⟩
    let N := (Finset.univ : Finset V).filter (fun v=>H.Adj u.val v)
    have sizeN : N.card=degree H.Adj u.val := by
      symm
      exact Fintype.card_of_subtype N (by intro v;simp [N])
    have enoughN : 2≤(N.erase a.val).card := by
      by_cases ha : a.val∈N
      · rw [Finset.card_erase_of_mem ha];omega
      rw [Finset.erase_eq_of_notMem ha];omega
    obtain ⟨x,hx,z,hz,xz⟩ := Finset.one_lt_card.mp enoughN
    have free (v) (h : v∈N.erase a.val) : v∈Outside := by
      obtain ⟨ne,seen⟩ := Finset.mem_erase.mp h
      have edge := (Finset.mem_filter.mp seen).2
      by_cases hv : v∈B
      · have same : (⟨v,hv⟩:↥B)≠a := fun e=>ne (congrArg Subtype.val e)
        exact (separated a ⟨v,hv⟩ (Ne.symm same) (lead a) u (lead_edge a) edge.symm fromA).elim
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
    have ux := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have uz := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
    let xx : ↥Outside := ⟨x,free x hx⟩
    let zz : ↥Outside := ⟨z,free z hz⟩
    obtain ⟨w,reached,high⟩ : ∃ w : ↥Outside,K.Reachable (lead a) w ∧ stock≤degree H.Adj w.val := by
      rcases le_max_iff.mp (triple x u.val z xz ux.symm uz) with h|h
      · rcases le_max_iff.mp h with h|h
        · exact ⟨xx,fromA.trans (show K.Adj u xx from ux).reachable,h⟩
        exact ⟨u,fromA,h⟩
      exact ⟨zz,fromA.trans (show K.Adj u zz from uz).reachable,h⟩
    let root : C a := ⟨w,reached⟩
    let N := {v : V // H.Adj w.val v}
    let map (v : N) : C a :=
      if free : v.val∈Outside then
        let t : ↥Outside := ⟨v.val,free⟩
        ⟨t,reached.trans ⟨Walk.cons (show K.Adj w t from v.property) Walk.nil⟩⟩
      else root
    have inCore (v : N) (h : v.val∉Outside) : v.val∈B := by
      by_contra outside
      exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩)
    have value (v : N) (hv : v.val∈Outside) : (map v).val.val=v.val := by simp [map,hv]
    have lost (v : N) (hv : v.val∉Outside) : (map v).val.val=w.val := by simp [map,hv,root]
    have once : Function.Injective map := by
      intro x y eq
      have eqV := congrArg (fun v : C a=>v.val.val) eq
      by_cases hx : x.val∈Outside <;> by_cases hy : y.val∈Outside
      · exact Subtype.ext ((value x hx).symm.trans (eqV.trans (value y hy)))
      · exact (H.irrefl ((value x hx).symm.trans (eqV.trans (lost y hy)) ▸ x.property)).elim
      · exact (H.irrefl ((value y hy).symm.trans (eqV.symm.trans (lost x hx)) ▸ y.property)).elim
      have same := unique w ⟨x.val,inCore x hx⟩ ⟨y.val,inCore y hy⟩ x.property.symm y.property.symm
      exact Subtype.ext (congrArg (fun z : ↥B=>z.val) same)
    exact high.trans (Fintype.card_le_of_injective map once)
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


macro "c10Ear%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30EarAugment name.getId))

theorem augment_small_block {V : Type u} [Fintype V] (H : SimpleGraph V)
    (B : Finset V) {stock : Nat} (old : SafeSupport H B)
    (minimum : ∀ v,2≤TwoPathExtension.degree H.Adj v)
    (paired : ∀ x y,H.Adj x y → 3≤max (degree H.Adj x) (degree H.Adj y))
    (triple : ∀ x y z,x≠z→H.Adj x y→H.Adj y z→
      stock≤max (max (degree H.Adj x) (degree H.Adj y)) (degree H.Adj z))
    (leaves : ∀ v∈B, ∃ z,z∉B ∧ H.Adj v z)
    (budget : Fintype.card V < B.card+B.card*stock) :
    ∃ S : Finset V, B⊆S ∧ B.card+1≤S.card ∧ SafeSupport H S := by
  classical
  obtain ⟨a,aB,b,bB,ab,E,ear⟩ := exists_ear H B minimum paired triple leaves budget
  let S := B∪E.support.toFinset
  have enlarge : B⊆S := Finset.subset_union_left
  have hit (z : V) : z∈S ↔ z∈B ∨ z∈E.support := by simp [S]
  have interior : E.getVert 1∉B := by
    intro inside
    rcases ear.2.2 _ (E.getVert_mem_support 1) inside with start|finish
    · have equal := ear.1.getVert_injOn (show 1≤E.length by have h:=ear.2.1;omega)
        (show 0≤E.length by omega) (start.trans E.getVert_zero.symm)
      omega
    have equal := ear.1.getVert_injOn (show 1≤E.length by have h:=ear.2.1;omega)
      (show E.length≤E.length by omega) (finish.trans E.getVert_length.symm)
    have lo := ear.2.1
    omega
  have strict : B ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨enlarge,fun eq=>interior (eq.symm ▸ (hit _).mpr (Or.inr (E.getVert_mem_support 1)))⟩
  refine ⟨S,enlarge,Finset.card_lt_card strict,?_⟩
  intro x hx y hy xy
  have build (u v : V) (hu : u∈B ∨ u∈E.support) (hv : v∈B) (uv : u≠v) :
      ∃ w : H.Walk u v,w.IsPath ∧ 3≤w.length ∧ ∀ z∈w.support,z∈S := by
    by_cases h : u∈B
    · obtain ⟨w,path,long,support⟩ := old u h v hv uv
      exact ⟨w,path,long,fun z hz=>enlarge (support z hz)⟩
    obtain ⟨w,path,long,support⟩ :=
      (c10Ear% Erdos556External.C30EarAugment.one_ear_end) E ear old aB bB ab (hu.resolve_left h) h hv
    exact ⟨w,path,long,fun z hz=>(hit z).mpr (support z hz)⟩
  by_cases yB : y∈B
  · exact build x y ((hit x).mp hx) yB xy
  by_cases xB : x∈B
  · obtain ⟨w,path,long,support⟩ := build y x ((hit y).mp hy) xB xy.symm
    exact ⟨w.reverse,path.reverse,by rwa [Walk.length_reverse],
      fun z hz=>support z ((c10Ear% Erdos556External.C30EarAugment.reverse_inside) w hz)⟩
  obtain ⟨w,path,long,support⟩ :=
    (c10Ear% Erdos556External.C30EarAugment.both_ear_ends) E ear old aB bB ab (((hit x).mp hx).resolve_left xB) (((hit y).mp hy).resolve_left yB) xy
  exact ⟨w,path,long,fun z hz=>(hit z).mpr (support z hz)⟩

#print axioms augment_small_block
end Erdos556External.C10Ear
