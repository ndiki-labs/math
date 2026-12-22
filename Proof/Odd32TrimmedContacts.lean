module
import all Erdos556External.CommonNeighborExtension
import Mathlib.Data.Fintype.Option

/-! Private candidate under Christian Hissibini, BFG4.6c at its exact
contact threshold. The equality case is handled by one-collision packing,
not a stronger assumed degree bound. Selected consumer: BFG4.7 and D3.
No module in the previously accepted source snapshots is modified. -/
namespace Erdos556External.Odd32TrimmedContacts
open CommonNeighborExtension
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

/-- Missing end contacts leave empty slots at the two ends of the doubled code. -/
theorem budget {V:Type u} {edge:V→V→Prop} {p:Nat}
    (symm:∀x y,edge x y→edge y x) (loopless:∀x,¬edge x x)
    (P:Path edge (p+1)) (x y z:V) (different:x≠y)
    (freshX:∀k,P.vertex k≠x) (freshY:∀k,P.vertex k≠y) (freshZ:∀k,P.vertex k≠z)
    (xz : edge x z) (zy : edge z y) (present : 0<contacts P x) (absent : ¬Extends P)
    (l r : Nat) (lSmall : l≤2) (rSmall : r≤2)
    (left : ∀ i,edge y (P.vertex i) → l≤i.val)
    (right : ∀ i,edge x (P.vertex i) → i.val+r≤p) :
    (2*(contacts P x+contacts P y)+l+r≤p+5) ∧
    ((∀ i j : Fin (p+1),i.val+1=j.val → edge x (P.vertex i) → ¬edge y (P.vertex j)) →
      2*(contacts P x+contacts P y)+l+r≤p+4) := by
  classical
  let A:={i:Fin (p+1)//edge x (P.vertex i)}
  let B:={i:Fin (p+1)//edge y (P.vertex i)}
  let f0 (a : Fin 2 × A) := a.2.val.val + 2 + a.1.val
  let g0 (b : Fin 2 × B) := b.2.val.val + b.1.val
  have lF (a) : l ≤ f0 a := by dsimp [f0]; omega
  have rF (a) : f0 a + r < p + 4 := by
    have h1 := a.1.isLt
    have h2 := right a.2.val a.2.property
    dsimp [f0]
    omega
  have lG (b) : l ≤ g0 b := (left b.2.val b.2.property).trans (by dsimp [g0]; omega)
  have rG (b) : g0 b + r < p + 4 := by
    have h1 := b.1.isLt
    have h2 := b.2.val.isLt
    dsimp [g0]
    omega
  let f (a : Fin 2 × A) : Fin (p + 4 - l - r) :=
    ⟨f0 a - l, by have := lF a; have := rF a; omega⟩
  let g (b : Fin 2 × B) : Fin (p + 4 - l - r) :=
    ⟨g0 b - l, by have := lG b; have := rG b; omega⟩
  have noX (i j : Fin (p+1)) (adjacent : i.val+1=j.val) :
      ¬(edge x (P.vertex i) ∧ edge x (P.vertex j)) := fun h =>
    absent (consecutive symm P x freshX i j adjacent h.1 h.2)
  have noY (i j : Fin (p+1)) (adjacent : i.val+1=j.val) :
      ¬(edge y (P.vertex i) ∧ edge y (P.vertex j)) := fun h =>
    absent (consecutive symm P y freshY i j adjacent h.1 h.2)
  have injF : Function.Injective f := by
    intro a b same
    have eq := congrArg Fin.val same
    change f0 a - l = f0 b - l at eq
    apply doubled_code_injective P x noX 2
    change f0 a = f0 b
    have := lF a
    have := lF b
    omega
  have injG : Function.Injective g := by
    intro a b same
    have eq := congrArg Fin.val same
    change g0 a - l = g0 b - l at eq
    apply doubled_code_injective P y noY 0
    change g0 a = g0 b
    have := lG a
    have := lG b
    omega
  have pairOfCollision (a : Fin 2 × A) (b : Fin 2 × B) (same : f a = g b) :
      a.2.val.val + 1 = b.2.val.val ∧ a.1.val = 0 := by
    have eq := congrArg Fin.val same
    change f0 a - l = g0 b - l at eq
    have aa := lF a
    have bb := lG b
    have ai := a.1.isLt
    have bi := b.1.isLt
    have num : a.2.val.val+2+a.1.val=b.2.val.val+b.1.val := by
      have h : f0 a = g0 b := by omega
      exact h
    have adjacent : a.2.val.val+1 = b.2.val.val := by
      by_contra far
      exact absent (via_common symm loopless P x y z different freshX freshY freshZ
        xz zy a.2.val b.2.val (by omega) (by omega) a.2.property b.2.property)
    exact ⟨adjacent, by omega⟩
  have unique :
      ∃ special : Fin 2 × A, ∀ a b, f a = g b → a = special := by
    by_cases collision : ∃ a b, f a = g b
    · obtain ⟨a0,b0,same0⟩ := collision
      refine ⟨a0, ?_⟩
      intro a b same
      obtain ⟨next,zero⟩ := pairOfCollision a b same
      obtain ⟨next0,zero0⟩ := pairOfCollision a0 b0 same0
      have orderedImpossible (u v : Fin 2 × A) (s t : Fin 2 × B)
          (nu : u.2.val.val+1=s.2.val.val) (nv : v.2.val.val+1=t.2.val.val)
          (order : u.2.val.val < v.2.val.val) : False := by
        have apart : u.2.val.val+1 < v.2.val.val := by
          by_contra close
          exact noX u.2.val v.2.val (by omega) ⟨u.2.property,v.2.property⟩
        have room : v.2.val.val < p := by have := t.2.val.isLt; omega
        have hu : edge y (P.vertex ⟨u.2.val.val+1,by have := s.2.val.isLt; omega⟩) := by
          have same : (⟨u.2.val.val+1,by have := s.2.val.isLt; omega⟩ : Fin (p+1)) = s.2.val := Fin.ext nu
          rw [same]
          exact s.2.property
        have hv : edge y (P.vertex ⟨v.2.val.val+1,by omega⟩) := by
          have same : (⟨v.2.val.val+1,by omega⟩ : Fin (p+1)) = t.2.val := Fin.ext nv
          rw [same]
          exact t.2.property
        exact absent (rotate_pairs symm P x y different freshX freshY u.2.val v.2.val
          apart room u.2.property v.2.property hu hv)
      have left : a.2.val.val = a0.2.val.val := by
        by_contra diff
        rcases lt_or_gt_of_ne diff with h | h
        · exact orderedImpossible a a0 b b0 next next0 h
        · exact orderedImpossible a0 a b0 b next0 next h
      exact Prod.ext (Fin.ext (zero.trans zero0.symm)) (Subtype.ext (Fin.ext left))
    · have pos : 0 < Fintype.card A := present
      obtain ⟨a0⟩ := Fintype.card_pos_iff.mp pos
      exact ⟨(0,a0), fun a b same => False.elim (collision ⟨a,b,same⟩)⟩
  obtain ⟨special, only⟩ := unique
  have count := one_collision_bound f g injF injG special only
  simp only [Fintype.card_prod, Fintype.card_fin] at count
  change 2 * contacts P x + 2 * contacts P y ≤ p + 4 - l - r + 1 at count
  constructor
  · omega
  intro noPair
  let pack : (Fin 2 × A) ⊕ (Fin 2 × B) → Fin (p+4-l-r) := Sum.elim f g
  have once : Function.Injective pack := by
    intro a b same
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (injF same)
    · exact False.elim (noPair a.2.val b.2.val (pairOfCollision a b same).1 a.2.property b.2.property)
    · exact False.elim (noPair b.2.val a.2.val (pairOfCollision b a same.symm).1 b.2.property a.2.property)
    exact congrArg Sum.inr (injG same)
  have sharp := Fintype.card_le_of_injective pack once
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at sharp
  change 2 * contacts P x + 2 * contacts P y ≤ p + 4 - l - r at sharp
  omega
#print axioms budget

end Erdos556External.Odd32TrimmedContacts
