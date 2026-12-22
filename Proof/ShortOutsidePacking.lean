module
import Mathlib.Combinatorics.SimpleGraph.Metric
import all C28TwoMoreShort

namespace Erdos556External.ShortOutsidePacking
open SimpleGraph
set_option autoImplicit false
universe u

theorem triangle {V : Type u} {G : SimpleGraph V} {a b c : V}
    (ab : G.Reachable a b) (bc : G.Reachable b c) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨P, hP⟩ := ab.exists_walk_length_eq_dist
  obtain ⟨Q, hQ⟩ := bc.exists_walk_length_eq_dist
  simpa only [Walk.length_append,hP,hQ] using G.dist_le (P.append Q)

private abbrev Ball {V : Type u} (G : SimpleGraph V) (v : V) :=
  {w : V // w=v ∨ G.Adj v w}

private theorem ball_reachable {V : Type u} {G : SimpleGraph V} {v : V} (w : Ball G v) :
    G.Reachable v w.val := by
  rcases w.property with eq|adj
  · rw [eq]
  exact adj.reachable

private theorem ball_walk {V : Type u} {G : SimpleGraph V} {v : V} (w : Ball G v) :
    ∃ P : G.Walk v w.val,P.length≤1 := by
  rcases w.property with eq|adj
  · exact ⟨Walk.nil.copy rfl eq.symm,by simp⟩
  exact ⟨Walk.cons adj Walk.nil,by simp⟩

private theorem ball_apart {V : Type u} {G : SimpleGraph V} {x y : V}
    (far : 3≤G.dist x y) (a : Ball G x) (b : Ball G y) : a.val≠b.val := by
  intro same
  obtain ⟨P,hP⟩ := ball_walk a
  obtain ⟨Q,hQ⟩ := ball_walk b
  let R := Q.reverse.copy same.symm rfl
  have length : R.length = Q.length := by simp [R]
  have minimum := G.dist_le (P.append R)
  rw [Walk.length_append,length] at minimum
  omega

private theorem ball_size {V : Type u} [Fintype V] {G : SimpleGraph V}
    (v : V) {d : Nat} (minimum : d≤Erdos556External.TwoPathExtension.degree G.Adj v) :
    d+1≤Nat.card (Ball G v) := by
  classical
  let send : Option {w : V // G.Adj v w} → Ball G v
    | none => ⟨v,Or.inl rfl⟩
    | some w => ⟨w.val,Or.inr w.property⟩
  have one : Function.Injective send := by
    intro i j same
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some b => exact (G.ne_of_adj b.property (congrArg Subtype.val same)).elim
    | some a =>
      cases j with
      | none => exact (G.ne_of_adj a.property (congrArg Subtype.val same).symm).elim
      | some b => exact congrArg some (Subtype.ext (congrArg (fun w : Ball G v=>w.val) same))
  have bound := Fintype.card_le_of_injective send one
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_option] at bound
  exact (Nat.add_le_add_right minimum 1).trans bound

theorem component_bound {V : Type u} [Fintype V] (G : SimpleGraph V) {d : Nat}
    (minimum : ∀ v,d≤Erdos556External.TwoPathExtension.degree G.Adj v)
    {x y : V} (reach : G.Reachable x y) (far : 6≤G.dist x y) :
    3*(d+1)≤Nat.card {v // G.Reachable x v} := by
  classical
  obtain ⟨W, exactLength⟩ := reach.exists_walk_length_eq_dist
  let z := W.getVert 3
  let first := W.take 3
  let last := W.drop 3
  have firstLength : first.length=3 := by
    simp [first, Nat.min_eq_left (by omega : 3≤W.length)]
  have lastLength : last.length=W.length-3 := by simp [last]
  have full := triangle first.reachable last.reachable
  have before := G.dist_le first
  have after := G.dist_le last
  have xz : 3≤G.dist x z := by
    change G.dist x y≤G.dist x z+G.dist z y at full
    rw [firstLength] at before
    rw [lastLength] at after
    change G.dist z y≤W.length-3 at after
    omega
  have zy : 3≤G.dist z y := by
    change G.dist x y≤G.dist x z+G.dist z y at full
    rw [firstLength] at before
    change G.dist x z≤3 at before
    omega
  let toComponent {v : V} (hv : G.Reachable x v) (a : Ball G v) : {v // G.Reachable x v} :=
    ⟨a.val,hv.trans (ball_reachable a)⟩
  let send : Ball G x ⊕ Ball G z ⊕ Ball G y → {v // G.Reachable x v} :=
    Sum.elim (toComponent (Reachable.refl x))
      (Sum.elim (toComponent first.reachable) (toComponent reach))
  have one : Function.Injective send := by
    rintro (a|a|a) (b|b|b) same
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun v : {v // G.Reachable x v}=>v.val) same))
    · exact (ball_apart xz a b (congrArg (fun v : {v // G.Reachable x v}=>v.val) same)).elim
    · exact (ball_apart (by omega : 3≤G.dist x y) a b (congrArg (fun v : {v // G.Reachable x v}=>v.val) same)).elim
    · exact (ball_apart xz b a (congrArg (fun v : {v // G.Reachable x v}=>v.val) same).symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (congrArg (fun v : {v // G.Reachable x v}=>v.val) same))
    · exact (ball_apart zy a b (congrArg (fun v : {v // G.Reachable x v}=>v.val) same)).elim
    · exact (ball_apart (by omega : 3≤G.dist x y) b a (congrArg (fun v : {v // G.Reachable x v}=>v.val) same).symm).elim
    · exact (ball_apart zy b a (congrArg (fun v : {v // G.Reachable x v}=>v.val) same).symm).elim
    exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (congrArg (fun v : {v // G.Reachable x v}=>v.val) same))
  have bound := Fintype.card_le_of_injective send one
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_sum,Fintype.card_sum] at bound
  have cx := ball_size x (minimum x)
  have cz := ball_size z (minimum z)
  have cy := ball_size y (minimum y)
  rw [Nat.card_eq_fintype_card] at cx cz cy
  omega

theorem preconnected_of_component_bound {V : Type u} [Fintype V]
    (G : SimpleGraph V) {d : Nat} (below : Fintype.card V<6*(d+1))
    (large : ∀ x,3*(d+1)≤Nat.card {v // G.Reachable x v}) :
    G.Preconnected := by
  classical
  intro x y
  by_contra separated
  let send : {v // G.Reachable x v} ⊕ {v // G.Reachable y v} → V :=
    Sum.elim Subtype.val Subtype.val
  have one : Function.Injective send := by
    rintro (a|a) (b|b) same
    · exact congrArg Sum.inl (Subtype.ext same)
    · have equal : a.val=b.val := same
      exact (separated (a.property.trans (equal ▸ b.property).symm)).elim
    · have equal : a.val=b.val := same
      exact (separated (b.property.trans (equal.symm ▸ a.property).symm)).elim
    exact congrArg Sum.inr (Subtype.ext same)
  have size := Fintype.card_le_of_injective send one
  rw [Fintype.card_sum] at size
  have left := large x
  have right := large y
  rw [Nat.card_eq_fintype_card] at left right
  omega

theorem separated {V : Type u} {A : Type u} [Fintype V] [Fintype A]
    (G : SimpleGraph V) {d : Nat} (minimum : ∀ v,d≤Erdos556External.TwoPathExtension.degree G.Adj v)
    (center : A→V) (far : ∀ a b,a≠b → 3≤G.dist (center a) (center b)) :
    Fintype.card A*(d+1)≤Fintype.card V := by
  classical
  let send (x : Σ a,Ball G (center a)) : V := x.2.val
  have one : Function.Injective send := by
    rintro ⟨a,u⟩ ⟨b,v⟩ same
    by_cases equal : a=b
    · subst b
      exact congrArg (Sigma.mk a) (Subtype.ext same)
    exact (ball_apart (far a b equal) u v same).elim
  have volume := Fintype.card_le_of_injective send one
  rw [Fintype.card_sigma] at volume
  calc
    Fintype.card A*(d+1) = ∑ a : A,(d+1) := by simp
    _ ≤ ∑ a : A,Fintype.card (Ball G (center a)) :=
      Finset.sum_le_sum (s:=Finset.univ) (fun a _=>by
        have bound := ball_size (center a) (minimum (center a))
        rwa [Nat.card_eq_fintype_card] at bound)
    _ ≤ Fintype.card V := volume

#print axioms separated

#print axioms component_bound
#print axioms preconnected_of_component_bound
end Erdos556External.ShortOutsidePacking
