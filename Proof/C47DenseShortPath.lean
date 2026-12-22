module
import all Erdos556External.RoutePathTransport
import all Erdos556External.TwoPathExtension
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace Erdos556External.C47DenseShortPath
open SimpleGraph Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

def closed {V : Type u} (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

private theorem shortWalk {V : Type u} {G : SimpleGraph V} {x y : V} (near : closed G x y) :
    ∃ w : G.Walk x y, w.length ≤ 1 := by
  rcases near with rfl | edge
  · exact ⟨.nil, by simp⟩
  exact ⟨.cons edge .nil, by simp⟩

private theorem disjointOnWalk {V : Type u} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (optimal : ∀ r : G.Walk x y, w.length ≤ r.length)
    (a b : Nat) (apart : a + 3 ≤ b) (within : b ≤ w.length) {z : V}
    (fromA : closed G (w.getVert a) z) (fromB : closed G (w.getVert b) z) : False := by
  obtain ⟨first, hFirst⟩ := shortWalk fromA
  obtain ⟨last, hLast⟩ := shortWalk fromB
  let skip := (w.take a).append ((first.append last.reverse).append (w.drop b))
  have size : skip.length = a + (first.length + last.length) + (w.length - b) := by
    simp only [skip, Walk.length_append, Walk.length_reverse, Walk.take_length, Walk.drop_length]
    rw [Nat.min_eq_left (show a ≤ w.length by omega)]
    omega
  have cut := optimal skip
  omega

theorem count_closed {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V) :
    Fintype.card {z : V // closed G x z} = 1 + TwoPathExtension.degree G.Adj x := by
  classical
  let lift : Unit ⊕ {z : V // G.Adj x z} → {z : V // closed G x z} := fun tag =>
    match tag with
    | .inl _ => ⟨x, Or.inl rfl⟩
    | .inr z => ⟨z.val, Or.inr z.property⟩
  have once : Function.Injective lift := by
    intro a b eq
    cases a with
    | inl a =>
      cases b with
      | inl b => cases a; cases b; rfl
      | inr b =>
        have same : x = b.val := congrArg Subtype.val eq
        have edge := b.property
        rw [← same] at edge
        exact (G.irrefl edge).elim
    | inr a =>
      cases b with
      | inl b =>
        have same : a.val = x := congrArg Subtype.val eq
        have edge := a.property
        rw [same] at edge
        exact (G.irrefl edge).elim
      | inr b =>
        have same : a.val = b.val := congrArg (fun z : {v : V // closed G x v} => z.val) eq
        exact congrArg Sum.inr (Subtype.ext same)
  have all : Function.Surjective lift := by
    intro z
    rcases z.property with same | edge
    · exact ⟨.inl (), Subtype.ext same⟩
    exact ⟨.inr ⟨z.val, edge⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective lift ⟨once, all⟩)]
  simp [TwoPathExtension.degree]

theorem packed {V : Type u} [Fintype V] {δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ v, δ ≤ TwoPathExtension.degree G.Adj v) (v : Fin k → V)
    (apart : ∀ i j : Fin k, i ≠ j → ∀ z, closed G (v i) z → closed G (v j) z → False) :
    k*(δ+1) ≤ Fintype.card V := by
  classical
  let S := Σ i : Fin k, {z : V // closed G (v i) z}
  let f : S → V := fun s => s.2.val
  have once : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change a.val = b.val at eq
    by_cases same : i=j
    · subst j
      have ab : a=b := Subtype.ext eq
      cases ab
      rfl
    exact (apart i j same a.val a.property (eq.symm ▸ b.property)).elim
  refine Nat.le_trans ?_ (Fintype.card_le_of_injective f once)
  rw [Fintype.card_sigma]
  calc
    k*(δ+1) = ∑ _ : Fin k, (δ+1) := by simp
    _ ≤ ∑ i : Fin k, Fintype.card {z : V // closed G (v i) z} := by
      apply Finset.sum_le_sum
      intro i _
      rw [count_closed]
      have bound := minimum (v i)
      omega

private theorem length_lt {V : Type u} [Fintype V] {δ k : Nat}
    (G : SimpleGraph V) (minimum : ∀ v, δ ≤ TwoPathExtension.degree G.Adj v)
    (dense : Fintype.card V < k*(δ+1)) {x y : V} (w : G.Walk x y)
    (optimal : ∀ r : G.Walk x y, w.length ≤ r.length) : w.length < 3*(k-1) := by
  by_contra! long
  let v : Fin k → V := fun i => w.getVert (3*i.val)
  have apart (i j : Fin k) (ne : i ≠ j) (z : V)
      (first : closed G (v i) z) (last : closed G (v j) z) : False := by
    have hi := i.isLt
    have hj := j.isLt
    have different : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    by_cases order : i.val < j.val
    · exact disjointOnWalk w optimal (3*i.val) (3*j.val) (by omega) (by omega) first last
    exact disjointOnWalk w optimal (3*j.val) (3*i.val) (by omega) (by omega) last first
  exact (not_le_of_gt dense) (packed G minimum v apart)

theorem between {V : Type u} [Fintype V] {δ k : Nat}
    (G : SimpleGraph V) (minimum : ∀ v, δ ≤ TwoPathExtension.degree G.Adj v)
    (dense : Fintype.card V < k*(δ+1)) (connected : G.Connected) (x y : V) :
    ∃ q : Nat, q < 3*(k-1) ∧ ∃ P : Path G.Adj (q+1),
      P.vertex ⟨0, by omega⟩ = x ∧ P.vertex ⟨q, by omega⟩ = y := by
  classical
  obtain ⟨initial⟩ := connected.preconnected x y
  have possible : ∃ q : Nat, ∃ w : G.Walk x y, w.length=q := ⟨initial.length, initial, rfl⟩
  obtain ⟨w,length⟩ := Nat.find_spec possible
  have optimal : ∀ r : G.Walk x y, w.length ≤ r.length := by
    intro r
    rw [length]
    exact Nat.find_min' possible ⟨r,rfl⟩
  have restored : w.bypass=w := (Walk.length_le_bypass_length_iff w).mp (optimal w.bypass)
  have simple : w.IsPath := by rw [←restored]; exact w.bypass_isPath
  exact ⟨w.length, length_lt G minimum dense w optimal, RoutePathTransport.toIndexed w simple,
    w.getVert_zero, w.getVert_length⟩

#print axioms packed
#print axioms between
end Erdos556External.C47DenseShortPath
