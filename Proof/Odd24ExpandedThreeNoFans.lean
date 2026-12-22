module
import all Erdos556External.Even47DetourIncidence
import all Odd31CycleJoins

namespace Erdos556External.Odd24ExpandedThreeNoFans
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

private theorem detour {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (absent : ¬OutsideExtension P Q)
    (middle : List V) (lo : 3≤middle.length) (hi : middle.length≤4)
    (once : (Q.vertex 0::(middle++[Q.vertex 3])).Nodup)
    (step : Erdos556Splices.Chain G.Adj (Q.vertex 0::(middle++[Q.vertex 3])))
    (clear : ∀ j v,v∈Q.vertex 0::(middle++[Q.vertex 3]) → P.vertex j≠v) : False := by
  let route := Q.vertex 0::(middle++[Q.vertex 3])
  have len : route.length=3+(middle.length-2)+1 := by simp [route];omega
  let R := Erdos556.IndexedPaths.ofList route ⟨once,step⟩ len
  apply absent
  refine ⟨middle.length-2,by omega,by omega,R,rfl,?_,?_⟩
  · change route[3+(middle.length-2)]'(by rw [len];omega)=Q.vertex 3
    rw [show route[3+(middle.length-2)] = route[middle.length+1] by
      apply getElem_congr rfl
      omega]
    change (middle++[Q.vertex 3])[middle.length]=Q.vertex 3
    rw [List.getElem_append_right (by omega)]
    simp
  · intro i j
    exact clear i _ (List.getElem_mem _)

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+6≤4*δ)
    (stock : 37≤δ) (roof : p≤46)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (absent : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (clique : ∀ i j,i≠j → G.Adj (Q.vertex i) (Q.vertex j))
    (w : Exterior P Q apart)
    (firstW : G.Adj w.val.val (Q.vertex 0)) (lastW : G.Adj w.val.val (Q.vertex 3))
    (miss : let m := Fintype.card {z : Exterior P Q apart // ∀ i,¬G.Adj z.val.val (Q.vertex i)}
      m≤1 ∨ p≤21 ∧ m≤2)
    (eachSmall : ∀ z : Exterior P Q apart, z≠w → contacts Q z.val.val≤1) : False := by
  classical
  let Z := Exterior P Q apart
  let lifted := liftOutside P Q apart
  let W := w.val.val
  have Wdef : W=w.val.val := rfl
  let A := Q.vertex 0
  let B := Q.vertex 3
  have ab : Q.vertex 0≠Q.vertex 3 := fun eq=>(by decide : (0 : Fin 4)≠3) (Q.injective eq)
  have safeQ (r : Fin 4) (j : Fin (p+1)) : P.vertex j≠Q.vertex r := apart j r
  have safeZ (z : Z) (j : Fin (p+1)) : P.vertex j≠z.val.val := z.val.property j
  have distinctQ (r : Fin 4) (z : Z) : Q.vertex r≠z.val.val :=
    fun eq=>z.property r (Subtype.ext eq)
  have sameZ (z v : Z) (eq : z.val.val=v.val.val) : z=v :=
    Subtype.ext (Subtype.ext eq)
  have badMiddle (v : Z) (wv : G.Adj W v.val.val) (i : Fin 4)
      (lo : i≠0) (hi : i≠3) (inside : G.Adj v.val.val (Q.vertex i)) : False := by
    have distinct : w.val.val≠v.val.val := G.ne_of_adj wv
    apply detour G P Q noDetour [W,v.val.val,Q.vertex i] (by simp) (by simp)
    · have ai : Q.vertex 0≠Q.vertex i := fun h=>lo (Q.injective h.symm)
      have ib : Q.vertex i≠Q.vertex 3 := fun h=>hi (Q.injective h)
      have ab' : Q.vertex 0≠Q.vertex 3 := ab
      simp [List.nodup_cons,Wdef,ab',ai,ib,distinct,Ne.symm (distinctQ 3 w),Ne.symm (distinctQ 3 v),
        Ne.symm (distinctQ i w),Ne.symm (distinctQ i v),distinctQ]
    · exact .cons firstW.symm (.cons wv (.cons inside (.cons (clique i 3 hi) (.single _))))
    intro j v' mem
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h <;> subst v'
    · exact safeQ 0 j
    · exact safeZ w j
    · exact safeZ v j
    · exact safeQ i j
    exact safeQ 3 j
  have side (v : Z) (wv : G.Adj W v.val.val) (covered : ∃ i,G.Adj v.val.val (Q.vertex i)) :
      G.Adj v.val.val A ∨ G.Adj v.val.val B := by
    obtain ⟨i,edge⟩ := covered
    by_cases left : i=0
    · subst i
      exact Or.inl edge
    by_cases right : i=3
    · subst i
      exact Or.inr edge
    exact False.elim (badMiddle v wv i left right edge)
  have budgetW : δ≤contacts P W+contacts Q W+outsideContacts lifted w.val := by
    have equal := ShortWindowDetours.two_path_degree_split G P Q apart w.val
    exact (minimum W).trans_eq equal
  have lowP (z : Z) : 2*contacts P z.val.val≤p+2 :=
    BicycleLengthBound.contacts_sparse G P absent z.val.val z.val.property
  have lowQ : 2*contacts Q W≤5 :=
    BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P) lifted
      (ShortWindowDetours.no_lifted_extension P Q apart noDetour) w.val w.property
  let All := {v : Z // G.Adj W v.val.val}
  let N := {v : Z // G.Adj W v.val.val ∧ ∃ i,G.Adj v.val.val (Q.vertex i)}
  let M := {v : Z // ∀ i,¬G.Adj v.val.val (Q.vertex i)}
  have size : outsideContacts lifted w.val=Fintype.card All := by
    have carried := ShortWindowDetours.exterior_contacts G P Q apart w.val
    exact carried.trans Nat.card_eq_fintype_card
  let place (v : All) : N ⊕ M :=
    if known : ∃ i,G.Adj v.val.val (Q.vertex i) then .inl ⟨v.val,v.property,known⟩
    else .inr ⟨v.val,fun i hit=>known ⟨i,hit⟩⟩
  let read : N ⊕ M → Z := Sum.elim Subtype.val Subtype.val
  have undo (v : All) : read (place v)=v.val := by unfold place;split <;> rfl
  have oncePlace : Function.Injective place := fun a b same=>Subtype.ext
    ((undo a).symm.trans ((congrArg read same).trans (undo b)))
  have cap := Fintype.card_le_of_injective place oncePlace
  rw [Fintype.card_sum] at cap
  have capM : Fintype.card M≤1 ∨ p≤21 ∧ Fintype.card M≤2 := miss
  obtain ⟨selection⟩ : Nonempty (Fin 9 ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      have sparse : 2*contacts P W≤p+2 := lowP w
      rcases capM with one|⟨short,two⟩ <;> omega)
  let choose (i : Fin 9) : Z := (selection i).val
  have link (i : Fin 9) : G.Adj W (choose i).val.val := (selection i).property.1
  have covered (i : Fin 9) : ∃ j,G.Adj (choose i).val.val (Q.vertex j) := (selection i).property.2
  have once : Function.Injective choose := fun _ _ h=>selection.injective (Subtype.ext h)
  have noSelf (i : Fin 9) : choose i≠w := fun eq=>G.irrefl (eq ▸ link i)
  have nodes (i j : Fin 9) (ne : i≠j) : (choose i).val.val≠(choose j).val.val :=
    fun same=>ne (once (sameZ _ _ same))
  have opposite (i j : Fin 9) (ne : i≠j) (first : G.Adj (choose i).val.val A)
      (last : G.Adj (choose j).val.val B) : False := by
    have iW : w.val.val ≠ (choose i).val.val := G.ne_of_adj (link i)
    have jW : w.val.val ≠ (choose j).val.val := G.ne_of_adj (link j)
    apply detour G P Q noDetour [(choose i).val.val,W,(choose j).val.val] (by simp) (by simp)
    · simp [List.nodup_cons,Wdef,ab,distinctQ,Ne.symm (distinctQ 3 (choose i)),
        Ne.symm (distinctQ 3 w),Ne.symm (distinctQ 3 (choose j)),nodes i j ne,
        iW.symm,jW]
    · exact .cons first.symm (.cons (link i).symm (.cons (link j) (.cons last (.single _))))
    intro k v mem
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h <;> subst v
    · exact safeQ 0 k
    · exact safeZ (choose i) k
    · exact safeZ w k
    · exact safeZ (choose j) k
    exact safeQ 3 k
  have sameSide : (∀ i : Fin 9,G.Adj (choose i).val.val A) ∨
      (∀ i : Fin 9,G.Adj (choose i).val.val B) := by
    rcases side (choose 0) (link 0) (covered 0) with first|last
    · left
      intro i
      by_cases zero : i=0
      · subst i; exact first
      exact (side (choose i) (link i) (covered i)).resolve_right (opposite 0 i (Ne.symm zero) first)
    right
    intro i
    by_cases zero : i=0
    · subst i; exact last
    exact (side (choose i) (link i) (covered i)).resolve_left (fun h=>opposite i 0 zero h last)
  let C (i : Fin 9) := {z : Z // G.Adj (choose i).val.val z.val.val ∧ z≠w}
  have separate (i j : Fin 9) (ne : i≠j) (z : Z) (host : z≠w)
      (iz : G.Adj (choose i).val.val z.val.val) (jz : G.Adj (choose j).val.val z.val.val) : False := by
    have izNe := G.ne_of_adj iz
    have jzNe := G.ne_of_adj jz
    have zw : z.val.val≠w.val.val := fun eq=>host (sameZ _ _ eq)
    have iW : w.val.val ≠ (choose i).val.val := G.ne_of_adj (link i)
    have jW : w.val.val ≠ (choose j).val.val := G.ne_of_adj (link j)
    rcases sameSide with onA|onB
    · apply detour G P Q noDetour [(choose i).val.val,z.val.val,(choose j).val.val,W] (by simp) (by simp)
      · simp [List.nodup_cons,Wdef,ab,distinctQ,Ne.symm (distinctQ 3 (choose i)),Ne.symm (distinctQ 3 w),
          Ne.symm (distinctQ 3 (choose j)),Ne.symm (distinctQ 3 z),nodes i j ne,
          iW.symm,jW.symm,izNe,Ne.symm jzNe,zw]
      · exact .cons (onA i).symm (.cons iz (.cons jz.symm (.cons (link j).symm (.cons lastW (.single _)))))
      intro k v mem
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h|h|h|h <;> subst v
      · exact safeQ 0 k
      · exact safeZ (choose i) k
      · exact safeZ z k
      · exact safeZ (choose j) k
      · exact safeZ w k
      exact safeQ 3 k
    apply detour G P Q noDetour [W,(choose i).val.val,z.val.val,(choose j).val.val] (by simp) (by simp)
    · simp [List.nodup_cons,Wdef,ab,distinctQ,Ne.symm (distinctQ 3 (choose i)),Ne.symm (distinctQ 3 w),
        Ne.symm (distinctQ 3 (choose j)),Ne.symm (distinctQ 3 z),nodes i j ne,
        iW,jW,izNe,Ne.symm jzNe,Ne.symm zw]
    · exact .cons firstW.symm (.cons (link i) (.cons iz (.cons jz.symm (.cons (onB j) (.single _)))))
    intro k v mem
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h <;> subst v
    · exact safeQ 0 k
    · exact safeZ w k
    · exact safeZ (choose i) k
    · exact safeZ z k
    · exact safeZ (choose j) k
    exact safeQ 3 k
  let send (u : Σ i : Fin 9, C i) : Z := u.2.val
  have injective : Function.Injective send := by
    rintro ⟨i,a⟩ ⟨j,b⟩ same
    change a.val=b.val at same
    by_cases sameIndex : i=j
    · subst j
      have eq : a=b := Subtype.ext same
      cases eq
      rfl
    have bc : G.Adj (choose j).val.val a.val.val := by rw [same]; exact b.property.1
    exact False.elim (separate i j sameIndex a.val a.property.2 a.property.1 bc)
  have room := Fintype.card_le_of_injective send injective
  rw [Fintype.card_sigma] at room
  have lower (i : Fin 9) : δ≤(p+2)/2+2+Fintype.card (C i) := by
    let D := {z : Z // G.Adj (choose i).val.val z.val.val}
    let retain (v : D) : Option (C i) :=
      if eq : v.val=w then none else some ⟨v.val,v.property,eq⟩
    have once : Function.Injective retain := by
      intro a b same
      by_cases ha : a.val=w <;> by_cases hb : b.val=w
      · exact Subtype.ext (ha.trans hb.symm)
      · simp [retain,ha,hb] at same
      · simp [retain,ha,hb] at same
      have eq := Option.some.inj (by simpa only [retain,dite_eq_right ha,dite_eq_right hb] using same)
      exact Subtype.ext (congrArg (fun t : C i=>t.val) eq)
    have cap := Fintype.card_le_of_injective retain once
    rw [Fintype.card_option] at cap
    have split := ShortWindowDetours.two_path_degree_split G P Q apart (choose i).val
    have actual : outsideContacts lifted (choose i).val=Fintype.card D := by
      exact (ShortWindowDetours.exterior_contacts G P Q apart (choose i).val).trans Nat.card_eq_fintype_card
    have enough := minimum (choose i).val.val
    have one := eachSmall (choose i) (noSelf i)
    have few := lowP (choose i)
    rw [actual] at split
    omega
  have sum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 9)))=>lower i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
  have order := split_order G P Q apart
  change Fintype.card V=p+3+2+Fintype.card Z at order
  omega

#print axioms impossible
end Erdos556External.Odd24ExpandedThreeNoFans
