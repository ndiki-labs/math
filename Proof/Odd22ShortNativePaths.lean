module
import all Erdos556External.RoutePathTransport
import all Erdos556External.TwoPathExtension
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! Four disjoint closed neighbourhoods on a shortest walk give
the eight-edge bound at weak density equality. -/
namespace Erdos556External.Odd22ShortNativePaths
open SimpleGraph Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

private theorem no_shortcut {V:Type u} {G:SimpleGraph V} {x y:V}
    (w:G.Walk x y) (optimal:∀r:G.Walk x y,w.length ≤ r.length)
    (a b:Nat) (far:a+3 ≤ b) (within:b ≤ w.length)
    (middle:G.Walk (w.getVert a) (w.getVert b))
    (short:middle.length ≤ 2):False := by
  let shortened:=(w.take a).append (middle.append (w.drop b))
  have bound:=optimal shortened
  have length:shortened.length=a+middle.length+(w.length-b) := by
    simp only [shortened,Walk.length_append,
      Walk.take_length,Walk.drop_length]
    rw [min_eq_left (show a ≤ w.length by omega)]
    omega
  omega

private theorem shortest_length_le_eight {V:Type u} [Fintype V] {δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V < 4*(δ+1)) {x y:V}
    (w:G.Walk x y) (optimal:∀r:G.Walk x y,w.length ≤ r.length):w.length ≤ 8 := by
  classical
  by_contra long
  have nine:9 ≤ w.length:=by omega
  let vertex:Fin 4 → V:=fun i=>w.getVert (3*i.val)
  let part (v : V) := {z : V // z=v ∨ G.Adj v z}
  let S:=Σi:Fin 4,part (vertex i)
  let f:S → V:=fun z=>z.2.val
  have step (v z : V) (hit : z=v ∨ G.Adj v z) : ∃ W : G.Walk v z, W.length≤1 := by
    rcases hit with rfl|edge
    · exact ⟨.nil,by simp⟩
    exact ⟨.cons edge .nil,by simp⟩
  have injective:Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ same
    change a.val=b.val at same
    by_cases equal:i=j
    · subst j
      have ab:a=b:=Subtype.ext same
      cases ab
      rfl
    have different:i.val≠j.val:=fun h=>equal (Fin.ext h)
    have hi:=i.isLt
    have hj:=j.isLt
    obtain ⟨before,brief⟩ := step (vertex i) a.val a.property
    have other : a.val=vertex j ∨ G.Adj (vertex j) a.val := by rw [same];exact b.property
    obtain ⟨after,short⟩ := step (vertex j) a.val other
    by_cases order:i.val < j.val
    · exact False.elim (no_shortcut w optimal (3*i.val) (3*j.val) (by omega) (by omega)
        (before.append after.reverse) (by simp only [Walk.length_append,Walk.length_reverse]; omega))
    exact False.elim (no_shortcut w optimal (3*j.val) (3*i.val) (by omega) (by omega)
      (after.append before.reverse) (by simp only [Walk.length_append,Walk.length_reverse]; omega))
  have upper:=Fintype.card_le_of_injective f injective
  have lower:4*(δ+1) ≤ Fintype.card S := by
    rw [Fintype.card_sigma]
    calc
      4*(δ+1) = ∑_i:Fin 4,(δ+1) := by simp [Nat.mul_comm]
      _ ≤ ∑i:Fin 4,Fintype.card (part (vertex i)):=by
        apply Finset.sum_le_sum
        intro i _
        let into : Option {z:V // G.Adj (vertex i) z} → part (vertex i)
          | none => ⟨vertex i, Or.inl rfl⟩
          | some z => ⟨z.val, Or.inr z.property⟩
        have once : Function.Injective into := by
          intro a b eq
          have same := congrArg Subtype.val eq
          cases a with
          | none =>
            cases b with
            | none => rfl
            | some b =>
              change vertex i=b.val at same
              have edge := b.property
              rw [←same] at edge
              exact (G.irrefl edge).elim
          | some a =>
            cases b with
            | none =>
              change a.val=vertex i at same
              have edge := a.property
              rw [same] at edge
              exact (G.irrefl edge).elim
            | some b => exact congrArg some (Subtype.ext same)
        have all:=Fintype.card_le_of_injective into once
        rw [Fintype.card_option] at all
        have actual:TwoPathExtension.degree G.Adj (vertex i)=
            Fintype.card {z:V // G.Adj (vertex i) z}:=Fintype.card_congr (Equiv.refl _)
        rw [←actual] at all
        exact (Nat.succ_le_succ (minimum (vertex i))).trans all
  omega

/-- Recruit an actual simple path of at most eight edges between the prescribed
vertices. A zero-edge path is retained when the endpoints coincide. -/
theorem between {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V < 4*(δ+1)) (connected:G.Connected) (x y:V):
    ∃q:Nat,q ≤ 8 ∧ ∃P:Path G.Adj (q+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨q,by omega⟩=y := by
  classical
  obtain ⟨initial⟩:=connected.preconnected x y
  have existsLength:∃q:Nat,∃w:G.Walk x y,w.length=q:=⟨initial.length,initial,rfl⟩
  obtain ⟨w,equal⟩:=Nat.find_spec existsLength
  have optimal:∀r:G.Walk x y,w.length ≤ r.length := by
    intro r
    rw [equal]
    exact Nat.find_min' existsLength ⟨r,rfl⟩
  have restored:w.bypass=w:=(Walk.length_le_bypass_length_iff w).mp (optimal w.bypass)
  have simple:w.IsPath:=by rw [←restored];exact w.bypass_isPath
  have bound:=shortest_length_le_eight G minimum dense w optimal
  refine ⟨w.length,bound,RoutePathTransport.toIndexed w simple,?_,?_⟩
  · exact w.getVert_zero
  · exact w.getVert_length

#check between
#print axioms between
end Erdos556External.Odd22ShortNativePaths
