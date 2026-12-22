module
import all WeightedWindowSplice
import all WeightedMissingData

namespace Erdos556External.WeightedMissingGeometry
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute WeightedMissingData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem block_sublist {α β : Type} (f : α→List β) {a : α} {L : List α}
    (present : a∈L) : (f a).Sublist (L.flatMap f) := by
  induction L with
  | nil => simp at present
  | cons x xs ih =>
    rcases List.mem_cons.mp present with rfl|inside
    · simpa only [List.append_nil,List.flatMap_cons] using
         (List.Sublist.refl (f a)).append (List.nil_sublist (xs.flatMap f))
    simpa only [List.nil_append,List.flatMap_cons] using (List.nil_sublist (f x)).append (ih inside)

private theorem gather {kind : Kind} (h : Fin 5) {facts : Charge→Prop}
    (rules : List (Rule kind))
    (choose : ∀ r∈rules,∃ e∈r.chords,r.toll≤(charged h e).length ∧
      ∀ a∈charged h e,facts a) :
    ∃ L : List Charge,L.Sublist (possibleCharges h rules) ∧
      (rules.map Rule.toll).sum≤L.length ∧ ∀ a∈L,facts a := by
  induction rules with
  | nil => exact ⟨[],List.Sublist.refl _,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨e,listed,cost,factsE⟩ := choose r (by simp)
    obtain ⟨L,contained,pay,factsL⟩ := ih (fun d mem=>choose d (List.mem_cons_of_mem _ mem))
    refine ⟨charged h e++L,(block_sublist (charged h) listed).append contained,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,List.length_append]
      omega
    intro a mem
    rcases List.mem_append.mp mem with first|last
    · exact factsE a first
    exact factsL a last

theorem budget {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬OutsideExtension P Q)
    (start : Nat) (room : start+7≤q) (h : Fin 5) (kind : Kind)
    (extraV : Fin (count kind)→Exterior P Q apart) (once : Function.Injective extraV)
    (attached : ∀ k, G.Adj (Q.vertex ⟨start+h.val+(port kind k).1.val,
        by have b:=h.isLt;have a:=(port kind k).1.isLt;omega⟩) (extraV k).val.val ∧
      G.Adj (Q.vertex ⟨start+h.val+(port kind k).2.val,
        by have b:=h.isLt;have a:=(port kind k).2.isLt;omega⟩) (extraV k).val.val) :
    fourSum (fun r : Fin 4=>PathDoubleSweep.contacts Q (Q.vertex ⟨start+h.val+r.val,
      by have a:=h.isLt;have b:=r.isLt;omega⟩))+need kind≤4*q := by
  classical
  let T := liftOutside P Q apart
  let index (i : Fin 8) : Fin (q+1) := ⟨start+i.val,by have := i.isLt;omega⟩
  let label : Label kind → Outside P :=
    Fin.addCases (fun i=>T.vertex (index i)) (fun i=>(extraV i).val)
  have onCore (i : Fin 8) : label (core kind i)=T.vertex (index i) := by
    simp [label,core]
  have onExtra (i : Fin (count kind)) : label (extra kind i)=(extraV i).val := by
    simp [label,extra]
  have indexInj : Function.Injective index := by
    intro a b eq
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val eq)
  have labelsInj : Function.Injective label := by
    intro a
    refine Fin.addCases (m:=8) (n:=count kind) ?_ ?_ a
    · intro i b
      refine Fin.addCases (m:=8) (n:=count kind) ?_ ?_ b
      · intro j same
        rw [show i.castAdd (count kind)=core kind i from rfl,onCore,
          show j.castAdd (count kind)=core kind j from rfl,onCore] at same
        exact congrArg (core kind) (indexInj (T.injective same))
      intro j same
      rw [show i.castAdd (count kind)=core kind i from rfl,onCore,
        show j.natAdd 8=extra kind j from rfl,onExtra] at same
      exact ((extraV j).property (index i) same).elim
    intro i b
    refine Fin.addCases (m:=8) (n:=count kind) ?_ ?_ b
    · intro j same
      rw [show i.natAdd 8=extra kind i from rfl,onExtra,
        show j.castAdd (count kind)=core kind j from rfl,onCore] at same
      exact ((extraV i).property (index j) same.symm).elim
    intro j same
    rw [show i.natAdd 8=extra kind i from rfl,onExtra,
      show j.natAdd 8=extra kind j from rfl,onExtra] at same
    exact congrArg (extra kind) (once (Subtype.ext same))
  have labelsAway (i : Fin (q+1)) (j : Label kind)
      (outside : i.val<start ∨ start+7 < i.val) : T.vertex i≠label j := by
    refine Fin.addCases (m:=8) (n:=count kind) ?_ ?_ j
    · intro k equal
      rw [show k.castAdd (count kind)=core kind k from rfl,onCore] at equal
      have qk := k.isLt
      have eq := congrArg Fin.val (T.injective equal)
      change i.val=start+k.val at eq
      omega
    intro k equal
    rw [show k.natAdd 8=extra kind k from rfl,onExtra] at equal
    exact (extraV k).property i equal
  have physicalKnown (i j : Label kind) (hit : known kind h i j) : outsideEdge P (label i) (label j) := by
    unfold known at hit
    rcases hit with ⟨u,ordered|ordered⟩|⟨k,ordered|ordered⟩
    · obtain ⟨rfl,rfl⟩ := ordered
      rw [onCore,onCore]
      exact T.step ⟨start+u.val,by have := u.isLt;omega⟩
    · obtain ⟨rfl,rfl⟩ := ordered
      rw [onCore,onCore]
      exact (T.step ⟨start+u.val,by have := u.isLt;omega⟩).symm
    · rcases ordered with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [onCore,onExtra]
        simpa only [T,liftOutside,outsideEdge,index,slot,Nat.add_assoc] using (attached k).1
      rw [onExtra,onCore]
      simpa only [T,liftOutside,outsideEdge,index,slot,Nat.add_assoc] using (attached k).1.symm
    rcases ordered with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [onCore,onExtra]
      simpa only [T,liftOutside,outsideEdge,index,slot,Nat.add_assoc] using (attached k).2
    rw [onExtra,onCore]
    simpa only [T,liftOutside,outsideEdge,index,slot,Nat.add_assoc] using (attached k).2.symm
  have exclusion (r : Rule kind) (rValid : valid kind h r) :
      ∃ e∈r.chords, ¬G.Adj (Q.vertex (index e.1)) (Q.vertex (index e.2)) := by
    by_contra! all
    obtain ⟨_,_,lower,upper,head,tail,chain⟩ := rValid
    have physical (i j : Label kind) (hit : usable kind h r i j) : outsideEdge P (label i) (label j) := by
      rcases hit with base|⟨e,mem,same⟩
      · exact physicalKnown i j base
      have existsEdge := all e mem
      rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [onCore,onCore]
      · exact existsEdge
      exact existsEdge.symm
    let d := r.route.length-8
    have len : r.route.length=7+d+1 := by dsimp [d];omega
    let visit (j : Fin (7+d+1)) := label (atIndex (core kind 0) r.route j.val)
    let R : Path (outsideEdge P) (7+d+1) :=
      ⟨visit,labelsInj.comp (Odd35LocalRoute.injective _ _ len chain.1),
        fun j=>physical _ _ (chain.2 ⟨j.val,by have := j.isLt;omega⟩)⟩
    have first : R.vertex 0=T.vertex ⟨start,by omega⟩ := by
      change label (atIndex (core kind 0) r.route 0)=_
      rw [head,onCore]
      rfl
    have last : R.vertex ⟨7+d,by omega⟩=T.vertex ⟨start+7,by omega⟩ := by
      change label (atIndex (core kind 0) r.route (7+d))=_
      rw [show 7+d=r.route.length-1 by omega,tail,onCore]
      rfl
    exact (ShortWindowDetours.no_lifted_extension P Q apart absent)
      (WeightedWindowSplice.replace T R room (by dsimp [d];omega) (by dsimp [d];omega)
        first last (fun i j exterior=>labelsAway i _ exterior))
  let list := rules kind h
  obtain ⟨validList,total,onceList⟩ := certified kind h
  let facts (x : Charge) : Prop := ¬G.Adj (Q.vertex (index (slot h x.1))) (Q.vertex (index x.2))
  obtain ⟨L,contained,pay,missing⟩ := gather h (facts:=facts) list (by
    intro r mem
    have validRule := validList r mem
    obtain ⟨e,allowed,none⟩ := exclusion r validRule
    refine ⟨e,allowed,validRule.2.1 e allowed,?_⟩
    intro x xmem
    rcases charged_sound xmem with ⟨eq₁,eq₂⟩|⟨eq₁,eq₂⟩
    · simpa only [facts,eq₁,eq₂] using none
    · intro edge
      apply none
      simpa only [eq₁,eq₂] using edge.symm)
  let missed := loops h++L
  have separated : missed.Nodup := (contained.append_left (loops h)).nodup onceList
  have genuinelyMissing (x : Charge) (mem : x∈missed) : facts x := by
    rcases List.mem_append.mp mem with loop|rest
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp loop
      exact G.irrefl
    exact missing x rest
  have countMissed : need kind+4≤missed.toFinset.card := by
    rw [List.toFinset_card_of_nodup separated]
    change need kind+4≤(loops h++L).length
    simp only [loops,List.length_append,List.length_map,List.length_finRange]
    have numeric : need kind≤(list.map Rule.toll).sum := total
    omega
  let actual := Σ r : Fin 4,{j : Fin (q+1) // G.Adj (Q.vertex (index (slot h r))) (Q.vertex j)}
  let encoded : actual ⊕ ↥missed.toFinset → Fin 4×Fin (q+1) :=
    Sum.elim (fun ⟨r,j⟩=>(r,j.val)) (fun x=>(x.val.1,index x.val.2))
  have once' : Function.Injective encoded := by
    rintro (⟨r,i⟩|x) (⟨s,j⟩|y) eq
    · have rs : r=s := congrArg Prod.fst eq
      subst s
      exact congrArg Sum.inl (congrArg (Sigma.mk r) (Subtype.ext (congrArg Prod.snd eq)))
    · have rs : r=y.val.1 := congrArg Prod.fst eq
      have ik : i.val=index y.val.2 := congrArg Prod.snd eq
      exact (genuinelyMissing y.val (List.mem_toFinset.mp y.property) (by simpa only [←rs,←ik] using i.property)).elim
    · have rs : x.val.1=s := congrArg Prod.fst eq
      have ik : index x.val.2=j.val := congrArg Prod.snd eq
      exact (genuinelyMissing x.val (List.mem_toFinset.mp x.property) (by simpa only [rs,ik] using j.property)).elim
    have rp : x.val.1=y.val.1 := congrArg (fun pair : Fin 4×Fin (q+1)=>pair.1) eq
    have rc : index x.val.2=index y.val.2 := congrArg (fun pair : Fin 4×Fin (q+1)=>pair.2) eq
    exact congrArg Sum.inr (Subtype.ext (Prod.ext rp (indexInj rc)))
  have cap := Fintype.card_le_of_injective encoded once'
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_sigma,actual] at cap
  change (∑ r : Fin 4, PathDoubleSweep.contacts Q (Q.vertex (index (slot h r))))+missed.toFinset.card≤4*(q+1) at cap
  have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  have payQ : fourSum (fun r : Fin 4=>PathDoubleSweep.contacts Q (Q.vertex (index (slot h r))))+need kind≤4*q := by
    simp [four,fourSum,Nat.add_assoc] at cap ⊢
    omega
  exact payQ

#print axioms budget
end Erdos556External.WeightedMissingGeometry
