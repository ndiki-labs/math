module
public meta import Lean.PrivateName
import all Erdos556External.ShortOutsidePath
import Lean

/-! Christian Hissibini, private. The short-path reduction at margin 10 using the reciprocal bands of two middle vertices. -/

namespace Erdos556External.Odd31ShortenNine10
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

macro "odd73OutsidePathFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsidePath name.getId))

theorem shorten_nine {V : Type u} [Fintype V] {edge : V → V → Prop}
    {p q δ : Nat} (symmetric : ∀ {x y},edge x y → edge y x)
    (loopless : ∀ x,¬edge x x)
    (degree : ∀ x,δ ≤ Fintype.card {y // edge x y})
    (margin : Fintype.card V+10 ≤ 4*δ)
    (P : Path edge (p+1)) (Q : Path edge (q+1)) (long : 3 ≤ q)
    (apart : ∀ i j,P.vertex i ≠ Q.vertex j)
    (noExtension : ¬∃ R : Path edge (p+3),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+2,by omega⟩=P.vertex ⟨p,by omega⟩) :
    ∃ r,3 ≤ r ∧ r ≤ 9 ∧ ∃ R : Path edge (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀ i j,P.vertex i ≠ R.vertex j := by
  classical
  let onP : V → Prop := fun v => ∃ i,P.vertex i=v
  let allowed : V → Prop := fun v => ¬onP v
  have inhabit : ∃ k,(odd73OutsidePathFact% Erdos556External.ShortOutsidePath.Eligible) edge allowed (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k := by
    refine ⟨q,long,Q,rfl,rfl,?_⟩
    intro j ⟨i,same⟩
    exact apart i j same
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimum⟩ := (odd73OutsidePathFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
  refine ⟨k,lower,?_,T,first,last,?_⟩
  · by_contra tooLong
    have wide : 10 ≤ k := by omega
    let pick : Fin 4 → Fin (k+1) := fun a => ⟨3*a.val,by have := a.isLt;omega⟩
    have pick_inj : Function.Injective pick := by
      intro a b same
      have values := congrArg Fin.val same
      change 3*a.val=3*b.val at values
      exact Fin.ext (by omega)
    let onT : V → Prop := fun v => ∃ j,T.vertex j=v
    have noP : ∀ i j,P.vertex i ≠ T.vertex j := by
      intro i j same
      exact inside j ⟨i,same⟩
    let T0 : Path edge 10 := T.window (D:=9) ⟨0,by omega⟩
    have zeroAt : ∀ j : Fin 10,T0.vertex j=T.vertex ⟨j.val,by omega⟩ := by
      intro j
      simp only [T0,Path.window,Nat.zero_add]
    have apart0 : ∀ i j,P.vertex i ≠ T0.vertex j := by
      intro i j
      rw [zeroAt]
      exact noP i _
    have contacts : CombSweep.contactCount P T0 ≤ p+10 := by
      by_contra dense
      have actualDense : p+9+1 < CombSweep.contactCount P T0 := by omega
      obtain ⟨R,start,finish,_⟩ := CombSweep.extend_two (q:=9)
        (fun {_ _} h => symmetric h) P T0 apart0 actualDense
      exact noExtension ⟨R,start,finish⟩
    have internal : ∀ a : Fin 4,
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)} ≤ 4 := by
      intro a
      exact (odd73OutsidePathFact% Erdos556External.ShortOutsidePath.internal_neighbor_bound) wide (fun {a b : V} (h : edge a b) => symmetric h)
        loopless T first last inside minimum (pick a)
    have internalMiddle (a : Fin 4) (middle : a=1 ∨ a=2) :
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)} ≤ 2 := by
      let i := pick a
      have iLower : 3≤i.val := by
        rcases middle with rfl|rfl
        · change 3≤3; decide
        · change 3≤6; decide
      have iUpper : i.val+2≤k := by
        rcases middle with rfl|rfl
        · change 3+2≤k; omega
        · change 6+2≤k; omega
      let A := {j : Fin (k+1) // edge (T.vertex i) (T.vertex j)}
      have adjacent (x : A) : x.val.val+1=i.val ∨ i.val+1=x.val.val := by
        have f := (odd73OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum i x.val x.property
        have r := (odd73OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum x.val i (symmetric x.property)
        omega
      let label (x : A) : Fin 2 := if x.val.val+1=i.val then 0 else 1
      have inj : Function.Injective label := by
        intro x y same
        apply Subtype.ext
        apply Fin.ext
        have hx := adjacent x
        have hy := adjacent y
        by_cases px : x.val.val+1=i.val <;> by_cases py : y.val.val+1=i.val
        · omega
        · simp [label,px,py] at same
        · simp [label,px,py] at same
        · omega
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label inj
    have firstTighter (exactLength : k=10) :
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick 0)) (T.vertex j)} ≤ 3 := by
      let A := {j : Fin (k+1) // edge (T.vertex (pick 0)) (T.vertex j)}
      have options (j : A) : j.val.val=1 ∨ j.val.val=9 ∨ j.val.val=10 := by
        have allowed := (odd73OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum
          (pick 0) j.val j.property
        have upper := j.val.isLt
        change j.val.val+1=0 ∨ 0+1=j.val.val ∨ 0≤1 ∧ k-1≤j.val.val ∨ 1<0 ∧ j.val.val≤1 at allowed
        omega
      let label (j : A) : Fin 3 := if j.val.val=1 then 0 else if j.val.val=9 then 1 else 2
      have injective : Function.Injective label := by
        intro i j same
        apply Subtype.ext
        apply Fin.ext
        rcases options i with a|a|a <;> rcases options j with b|b|b <;> simp_all [label]
      exact (Fintype.card_le_of_injective label injective).trans_eq (Fintype.card_fin _)
    have common : ∃ a b : Fin 4,∃ z : V,a ≠ b ∧ ¬onP z ∧ ¬onT z ∧
        edge (T.vertex (pick a)) z ∧ edge (T.vertex (pick b)) z := by
      by_contra absent
      let C := {av : Fin 4 × V // edge (T.vertex (pick av.1)) av.2}
      let CP := {x : C // onP x.val.2}
      let CT := {x : C // onT x.val.2}
      let CR := {x : C // ¬onP x.val.2 ∧ ¬onT x.val.2}
      have sameAnchor : ∀ a b z,¬onP z → ¬onT z →
          edge (T.vertex (pick a)) z → edge (T.vertex (pick b)) z → a=b := by
        intro a b z hp ht ea eb
        by_contra different
        exact absent ⟨a,b,z,different,hp,ht,ea,eb⟩
      have totalLower : 4*δ ≤ Fintype.card C := by
        let chooseNeighbor : Fin 4 × Fin δ → C := fun av =>
          let n := (Fintype.equivFin {v : V // edge (T.vertex (pick av.1)) v}).symm
            ⟨av.2.val,Nat.lt_of_lt_of_le av.2.isLt (degree _)⟩
          ⟨(av.1,n.val),n.property⟩
        have inj : Function.Injective chooseNeighbor := by
          intro av bv same
          have bases := congrArg (fun x : C => x.val.1) same
          have vertices := congrArg (fun x : C => x.val.2) same
          rcases av with ⟨a,v⟩
          rcases bv with ⟨b,w⟩
          change a=b at bases
          subst b
          apply Prod.ext
          · rfl
          · apply Fin.ext
            have neighborSame := Subtype.ext vertices
            have indices := (Fintype.equivFin {z : V // edge (T.vertex (pick a)) z}).symm.injective neighborSame
            have values := congrArg (fun t : Fin (Fintype.card {z : V // edge (T.vertex (pick a)) z}) => t.val) indices
            change v.val=w.val at values
            exact values
        simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective chooseNeighbor inj
      have pBound : Fintype.card CP ≤ CombSweep.contactCount P T0 := by
        let E := {ij : Fin (p+1) × Fin 10 // edge (P.vertex ij.1) (T0.vertex ij.2)}
        let f : CP → E := fun x =>
          ⟨(Classical.choose x.property,⟨3*x.val.val.1.val,by have := x.val.val.1.isLt;omega⟩),by
            rw [Classical.choose_spec x.property,zeroAt]
            exact symmetric x.val.property⟩
        have inj : Function.Injective f := by
          intro x y same
          have pair := congrArg Subtype.val same
          have indices := congrArg (fun z : Fin (p+1) × Fin 10 => z.1) pair
          have anchors := congrArg (fun z : Fin (p+1) × Fin 10 => z.2.val) pair
          apply Subtype.ext
          apply Subtype.ext
          apply Prod.ext
          · apply Fin.ext
            change 3*x.val.val.1.val=3*y.val.val.1.val at anchors
            omega
          · exact (Classical.choose_spec x.property).symm.trans
              ((congrArg P.vertex indices).trans (Classical.choose_spec y.property))
        exact Fintype.card_le_of_injective f inj
      have tBound : Fintype.card CT ≤ (if k=10 then 11 else 12) := by
        let neighbor (a : Fin 4) := {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)}
        let index (x : CT) : neighbor x.val.val.1 :=
          ⟨Classical.choose x.property,by rw [Classical.choose_spec x.property];exact x.val.property⟩
        let f : CT → Fin 4 × Fin 4 := fun x =>
          (x.val.val.1,⟨(Fintype.equivFin (neighbor x.val.val.1) (index x)).val,
            Nat.lt_of_lt_of_le (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt (internal _)⟩)
        have inj : Function.Injective f := by
          intro x y same
          have anchor := congrArg Prod.fst same
          have code := congrArg (fun z : Fin 4 × Fin 4 => z.2.val) same
          rcases x with ⟨⟨⟨a,x⟩,ex⟩,hx⟩
          rcases y with ⟨⟨⟨b,y⟩,ey⟩,hy⟩
          change a=b at anchor
          subst b
          have recovered : (Classical.choose hx : Fin (k+1))=Classical.choose hy := by
            have actual := (Fintype.equivFin (neighbor a)).injective (Fin.ext code)
            exact congrArg Subtype.val actual
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun v => (a,v)) ((Classical.choose_spec hx).symm.trans
            ((congrArg T.vertex recovered).trans (Classical.choose_spec hy)))
        let Allowed := {z : Fin 4 × Fin 4 // ((z.1=1 ∨ z.1=2) → z.2.val<2) ∧
          (k=10 ∧ z.1=0 → z.2.val<3)}
        let narrow (x : CT) : Allowed := ⟨f x,by
          constructor
          · intro indexEq
            change (x.val.val.1=1 ∨ x.val.val.1=2) at indexEq
            change (Fintype.equivFin (neighbor x.val.val.1) (index x)).val<2
            have bound := (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt
            exact bound.trans_le (internalMiddle x.val.val.1 indexEq)
          · rintro ⟨exactLength, firstIndex⟩
            change x.val.val.1=0 at firstIndex
            change (Fintype.equivFin (neighbor x.val.val.1) (index x)).val<3
            have bound := (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt
            have firstBound := firstTighter exactLength
            change Fintype.card (neighbor 0)≤3 at firstBound
            exact bound.trans_le (firstIndex.symm ▸ firstBound)⟩
        have narrowInj : Function.Injective narrow := fun _ _ same=>inj (congrArg Subtype.val same)
        have size : Fintype.card Allowed=(if k=10 then 11 else 12) := by
          by_cases h : k=10
          · simp only [Allowed,h,if_pos, true_and]
            decide +kernel
          simp only [Allowed,h,if_neg,false_and,IsEmpty.forall_iff,true_and,and_true]
          decide +kernel
        exact (Fintype.card_le_of_injective narrow narrowInj).trans_eq size
      have outsideBound : Fintype.card CR+(p+1)+(k+1) ≤ Fintype.card V := by
        let f : Sum CR (Sum (Fin (p+1)) (Fin (k+1))) → V :=
          Sum.elim (fun x => x.val.val.2) (Sum.elim P.vertex T.vertex)
        have inj : Function.Injective f := by
          intro x y same
          rcases x with x | (i | j) <;> rcases y with y | (h | l)
          · apply congrArg Sum.inl
            apply Subtype.ext
            apply Subtype.ext
            apply Prod.ext
            · apply sameAnchor _ _ x.val.val.2 x.property.1 x.property.2 x.val.property
              have vertexSame : x.val.val.2=y.val.val.2 := same
              exact vertexSame.symm ▸ y.val.property
            · exact same
          · exact False.elim (x.property.1 ⟨h,same.symm⟩)
          · exact False.elim (x.property.2 ⟨l,same.symm⟩)
          · exact False.elim (y.property.1 ⟨i,same⟩)
          · exact congrArg (fun z => Sum.inr (Sum.inl z)) (P.injective same)
          · exact False.elim (noP i l same)
          · exact False.elim (y.property.2 ⟨j,same⟩)
          · exact False.elim (noP h j same.symm)
          · exact congrArg (fun z => Sum.inr (Sum.inr z)) (T.injective same)
        have count := Fintype.card_le_of_injective f inj
        simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using count
      have partition := (odd73OutsidePathFact% Erdos556External.ShortOutsidePath.cover_card) (fun x : C => onP x.val.2) (fun x => onT x.val.2)
        (fun x => ¬onP x.val.2 ∧ ¬onT x.val.2) (by
          intro x;by_cases hp : onP x.val.2;exact Or.inl hp
          by_cases ht : onT x.val.2;exact Or.inr (Or.inl ht)
          exact Or.inr (Or.inr ⟨hp,ht⟩))
      change Fintype.card C ≤ Fintype.card CP+Fintype.card CT+Fintype.card CR at partition
      by_cases exactLength : k=10
      · simp [exactLength] at tBound
        omega
      simp [exactLength] at tBound
      omega
    obtain ⟨a,b,z,different,offP,offT,ea,eb⟩ := common
    have avoidT : ∀ j,T.vertex j ≠ z := by intro j same;exact offT ⟨j,same⟩
    have detour : ∃ r,3 ≤ r ∧ r < k ∧ ∃ R : Path edge (r+1),
        R.vertex ⟨0,by omega⟩=T.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨r,by omega⟩=T.vertex ⟨k,by omega⟩ ∧
        ∀ t,(∃ j,R.vertex t=T.vertex j) ∨ R.vertex t=z := by
      have ai := a.isLt
      have bi := b.isLt
      have values : a.val ≠ b.val := fun same => different (Fin.ext same)
      by_cases order : a.val < b.val
      · obtain ⟨r,_,lo,sh,R,st,fi,sup⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
          (by dsimp [pick];omega) (by dsimp [pick];omega) z avoidT ea (symmetric eb)
        exact ⟨r,lo,sh,R,st,fi,sup⟩
      · obtain ⟨r,_,lo,sh,R,st,fi,sup⟩ := PathSegmentSplice.fresh_shortcut T (pick b) (pick a)
          (by dsimp [pick];omega) (by dsimp [pick];omega) z avoidT eb (symmetric ea)
        exact ⟨r,lo,sh,R,st,fi,sup⟩
    obtain ⟨r,lo,sh,R,st,fi,support⟩ := detour
    apply minimum r sh
    refine ⟨lo,R,st.trans first,fi.trans last,?_⟩
    intro t
    rcases support t with ⟨j,same⟩ | atZ
    · rw [same];exact inside j
    · rw [atZ];exact offP
  · intro i j same
    exact inside j ⟨i,same⟩

#print axioms shorten_nine

end Erdos556External.Odd31ShortenNine10
