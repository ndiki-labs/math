module
import all Erdos556External.PathSegmentSplice
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import all Erdos556External.CombSweep

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Selected root: the proposed outside-path shortening3..9 with4δ≥|V|+32,
as specified in BFG-SHORT-DOMAIN-SELECTION-PLAN-R2.md. This file builds
only its necessary private supports until the final root is proved.
In particular, no existence of a fresh common neighbor is asserted here.
-/
namespace Erdos556External.ShortOutsidePath
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

private def Eligible {V : Type u} (edge : V → V → Prop) (allowed : V → Prop)
    (a b : V) (k : Nat) : Prop :=
  3 ≤ k ∧ ∃ Q : Path edge (k+1),
    Q.vertex ⟨0,by omega⟩=a ∧ Q.vertex ⟨k,by omega⟩=b ∧
    ∀ t,allowed (Q.vertex t)

/-- The minimum is recruited from actual witnesses in the same allowed
vertex set. It is not an extra minimality hypothesis of the selected root. -/
private theorem recruit_minimum {V : Type u} {edge : V → V → Prop}
    {allowed : V → Prop} {a b : V}
    (inhabited : ∃ k,Eligible edge allowed a b k) :
    ∃ k,Eligible edge allowed a b k ∧
      ∀ r,r < k → ¬Eligible edge allowed a b r := by
  classical
  refine ⟨Nat.find inhabited,Nat.find_spec inhabited,?_⟩
  intro r shorter
  exact Nat.find_min inhabited shorter

private theorem no_middle_chord {V : Type u} {edge : V → V → Prop}
    {allowed : V → Prop} {a b : V} {q : Nat}
    (Q : Path edge (q+1))
    (first : Q.vertex ⟨0,by omega⟩=a) (last : Q.vertex ⟨q,by omega⟩=b)
    (inside : ∀ t,allowed (Q.vertex t))
    (minimum : ∀ r,r < q → ¬Eligible edge allowed a b r)
    (i j : Fin (q+1)) (gap : i.val+2 ≤ j.val) (room : j.val+2 ≤ q+i.val) :
    ¬edge (Q.vertex i) (Q.vertex j) := by
  intro chord
  obtain ⟨r,_,lower,shorter,R,start,finish,support⟩ :=
    PathSegmentSplice.chord_shortcut Q i j gap room chord
  apply minimum r shorter
  refine ⟨lower,R,start.trans first,finish.trans last,?_⟩
  intro t
  obtain ⟨k,same⟩ := support t
  rw [same]
  exact inside k

/-- Every actual internal neighbor of a minimum path is consecutive,
or belongs to one of the two possible remote end positions. -/
private theorem neighbor_band {V : Type u} {edge : V → V → Prop}
    {allowed : V → Prop} {a b : V} {q : Nat}
    (wide : 10 ≤ q) (symmetric : ∀ {x y},edge x y → edge y x)
    (loopless : ∀ x,¬edge x x) (Q : Path edge (q+1))
    (first : Q.vertex ⟨0,by omega⟩=a) (last : Q.vertex ⟨q,by omega⟩=b)
    (inside : ∀ t,allowed (Q.vertex t))
    (minimum : ∀ r,r < q → ¬Eligible edge allowed a b r)
    (i j : Fin (q+1)) (adjacent : edge (Q.vertex i) (Q.vertex j)) :
    j.val+1=i.val ∨ i.val+1=j.val ∨
      (i.val ≤ 1 ∧ q-1 ≤ j.val) ∨ (1 < i.val ∧ j.val ≤ 1) := by
  have ii := i.isLt
  have ji := j.isLt
  have different : i.val ≠ j.val := by
    intro same
    have indices : i=j := Fin.ext same
    subst j
    exact loopless _ adjacent
  by_cases previous : j.val+1=i.val
  · exact Or.inl previous
  by_cases next : i.val+1=j.val
  · exact Or.inr (Or.inl next)
  by_cases order : i.val < j.val
  · have cannot : ¬j.val+2 ≤ q+i.val := by
      intro room
      exact no_middle_chord Q first last inside minimum i j (by omega) room adjacent
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  · have cannot : ¬i.val+2 ≤ q+j.val := by
      intro room
      exact no_middle_chord Q first last inside minimum j i (by omega) room (symmetric adjacent)
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

/-- Indices count physical neighbors exactly, because Q is injective.
Four labels suffice; no enumeration of graphs is used. -/
private theorem internal_neighbor_bound {V : Type u} {edge : V → V → Prop}
    {allowed : V → Prop} {a b : V} {q : Nat}
    (wide : 10 ≤ q) (symmetric : ∀ {x y},edge x y → edge y x)
    (loopless : ∀ x,¬edge x x) (Q : Path edge (q+1))
    (first : Q.vertex ⟨0,by omega⟩=a) (last : Q.vertex ⟨q,by omega⟩=b)
    (inside : ∀ t,allowed (Q.vertex t))
    (minimum : ∀ r,r < q → ¬Eligible edge allowed a b r)
    (i : Fin (q+1)) :
    Fintype.card {j : Fin (q+1) // edge (Q.vertex i) (Q.vertex j)} ≤ 4 := by
  classical
  let A := {j : Fin (q+1) // edge (Q.vertex i) (Q.vertex j)}
  let code : A → Nat := fun x =>
    if x.val.val+1=i.val then 0 else if i.val+1=x.val.val then 1 else
    if i.val ≤ 1 then (if x.val.val=q-1 then 2 else 3) else
      (if x.val.val=0 then 2 else 3)
  let decode : Nat → Nat := fun c =>
    if c=0 then i.val-1 else if c=1 then i.val+1 else
    if i.val ≤ 1 then (if c=2 then q-1 else q) else
      (if c=2 then 0 else 1)
  have bounded : ∀ x,code x < 4 := by
    intro x
    dsimp only [code]
    split_ifs <;> omega
  have recover : ∀ x : A,decode (code x)=x.val.val := by
    intro x
    have band := neighbor_band (edge:=edge) wide (fun {_ _} h => symmetric h)
      loopless Q first last inside minimum i x.val x.property
    have xi := x.val.isLt
    by_cases previous : x.val.val+1=i.val
    · have coded : code x=0 := by simp only [code,ite_eq_left previous]
      rw [coded]
      simpa [decode] using (show i.val-1=x.val.val by omega)
    · by_cases next : i.val+1=x.val.val
      · have coded : code x=1 := by simp only [code,ite_eq_right previous,ite_eq_left next]
        rw [coded]
        simpa [decode] using next
      · by_cases low : i.val ≤ 1
        · by_cases finalTwo : x.val.val=q-1
          · have coded : code x=2 := by
              simp only [code,ite_eq_right previous,ite_eq_right next,ite_eq_left low,
                ite_eq_left finalTwo]
            rw [coded]
            simpa [decode,low] using finalTwo.symm
          · have atLast : x.val.val=q := by omega
            have coded : code x=3 := by
              simp only [code,ite_eq_right previous,ite_eq_right next,ite_eq_left low,
                ite_eq_right finalTwo]
            rw [coded]
            simpa [decode,low] using atLast.symm
        · by_cases zero : x.val.val=0
          · have coded : code x=2 := by
              simp only [code,ite_eq_right previous,ite_eq_right next,ite_eq_right low,
                ite_eq_left zero]
            rw [coded]
            simpa [decode,low] using zero.symm
          · have one : x.val.val=1 := by omega
            have coded : code x=3 := by
              simp only [code,ite_eq_right previous,ite_eq_right next,ite_eq_right low,
                ite_eq_right zero]
            rw [coded]
            simpa [decode,low] using one.symm
  let label : A → Fin 4 := fun x => ⟨code x,bounded x⟩
  have injective : Function.Injective label := by
    intro x y same
    apply Subtype.ext
    apply Fin.ext
    have codes := congrArg Fin.val same
    change code x=code y at codes
    exact (recover x).symm.trans ((congrArg decode codes).trans (recover y))
  have bound := Fintype.card_le_of_injective label injective
  simpa only [Fintype.card_fin] using bound

private theorem cover_card {A : Type u} [Fintype A] (p q r : A → Prop)
    [Fintype {a // p a}] [Fintype {a // q a}] [Fintype {a // r a}]
    (cover : ∀ a,p a ∨ q a ∨ r a) :
    Fintype.card A ≤ Fintype.card {a // p a}+Fintype.card {a // q a}+Fintype.card {a // r a} := by
  classical
  let f : A → Sum {a // p a} (Sum {a // q a} {a // r a}) := fun a =>
    if hp : p a then .inl ⟨a,hp⟩ else if hq : q a then .inr (.inl ⟨a,hq⟩)
    else .inr (.inr ⟨a,(cover a).resolve_left hp |>.resolve_left hq⟩)
  let back : Sum {a // p a} (Sum {a // q a} {a // r a}) → A :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have recover : ∀ a,back (f a)=a := by intro a;dsimp only [f];split_ifs <;> rfl
  have inj : Function.Injective f := by
    intro a b same
    exact (recover a).symm.trans ((congrArg back same).trans (recover b))
  have count := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_sum,Nat.add_assoc] using count

/-- Used variant of the outside-path bound: actual paths, actual degrees,
and a fresh neighbor recruited outside BOTH full supports. Only the absence
of a p+2 path is used. The stronger degree margin replaces the original+3
bound of BFG4.9; no claim about that sharper statement is made. -/
theorem shorten_nine {V : Type u} [Fintype V] {edge : V → V → Prop}
    {p q δ : Nat} (symmetric : ∀ {x y},edge x y → edge y x)
    (loopless : ∀ x,¬edge x x)
    (degree : ∀ x,δ ≤ Fintype.card {y // edge x y})
    (margin : Fintype.card V+32 ≤ 4*δ)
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
  have inhabit : ∃ k,Eligible edge allowed (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k := by
    refine ⟨q,long,Q,rfl,rfl,?_⟩
    intro j ⟨i,same⟩
    exact apart i j same
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimum⟩ := recruit_minimum inhabit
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
      exact internal_neighbor_bound (edge:=edge) wide (fun {_ _} h => symmetric h)
        loopless T first last inside minimum (pick a)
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
      have tBound : Fintype.card CT ≤ 16 := by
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
        simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj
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
      have partition := cover_card (A:=C) (fun x => onP x.val.2) (fun x => onT x.val.2)
        (fun x => ¬onP x.val.2 ∧ ¬onT x.val.2) (by
          intro x;by_cases hp : onP x.val.2;exact Or.inl hp
          by_cases ht : onT x.val.2;exact Or.inr (Or.inl ht)
          exact Or.inr (Or.inr ⟨hp,ht⟩))
      change Fintype.card C ≤ Fintype.card CP+Fintype.card CT+Fintype.card CR at partition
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

#check shorten_nine
#print axioms shorten_nine
#check recruit_minimum
#print axioms recruit_minimum
#check no_middle_chord
#print axioms no_middle_chord
#check internal_neighbor_bound
#print axioms internal_neighbor_bound
end Erdos556External.ShortOutsidePath
