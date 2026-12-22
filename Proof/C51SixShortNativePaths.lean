module
import all Erdos556External.RoutePathTransport
import all Erdos556External.TwoPathExtension
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! Private necessary support, Christian Hissibini. A shortest real walk
cannot have a two-edge shortcut between positions at distance>=3. Six
disjoint actual neighbourhoods at positions0/3/6/9 contradict 4delta>|V|.
The recruited path preserves actual edges and its prescribed endpoints.
-/
namespace Erdos556External.C51SixShortNativePaths
open SimpleGraph Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

private theorem no_common_neighbor {V:Type u} {G:SimpleGraph V} {x y:V}
    (w:G.Walk x y) (optimal:∀r:G.Walk x y,w.length ≤ r.length)
    (a b:Nat) (far:a+3 ≤ b) (within:b ≤ w.length) (z:V)
    (first:G.Adj (w.getVert a) z) (last:G.Adj (w.getVert b) z):False := by
  let middle:G.Walk (w.getVert a) (w.getVert b):=
    .cons first (.cons last.symm (.nil))
  let shortened:=(w.take a).append (middle.append (w.drop b))
  have bound:=optimal shortened
  have length:shortened.length=a+2+(w.length-b) := by
    simp only [shortened,middle,Walk.length_append,Walk.length_cons,Walk.length_nil,
      Walk.take_length,Walk.drop_length]
    rw [min_eq_left (show a ≤ w.length by omega)]
    omega
  omega

private theorem shortest_length_le_fourteen {V:Type u} [Fintype V] {δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V < 6*δ) {x y:V}
    (w:G.Walk x y) (optimal:∀r:G.Walk x y,w.length ≤ r.length):w.length ≤ 14 := by
  classical
  by_contra long
  have twelve:15 ≤ w.length:=by omega
  let vertex:Fin 6 → V:=fun i=>w.getVert (3*i.val)
  let S:=Σi:Fin 6,{z:V // G.Adj (vertex i) z}
  let f:S → V:=fun z=>z.2.val
  have injective:Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ same
    change a.val=b.val at same
    by_cases equal:i=j
    · subst j
      have ab:a=b:=Subtype.ext same
      cases ab
      rfl
    · have different:i.val≠j.val:=fun h=>equal (Fin.ext h)
      have hi:=i.isLt
      have hj:=j.isLt
      have first:G.Adj (w.getVert (3*i.val)) a.val:=a.property
      have last:G.Adj (w.getVert (3*j.val)) a.val:=by rw [same];exact b.property
      by_cases order:i.val < j.val
      · exact False.elim (no_common_neighbor w optimal (3*i.val) (3*j.val)
          (by omega) (by omega) a.val first last)
      · exact False.elim (no_common_neighbor w optimal (3*j.val) (3*i.val)
          (by omega) (by omega) a.val last first)
  have upper:=Fintype.card_le_of_injective f injective
  have lower:6*δ ≤ Fintype.card S := by
    rw [Fintype.card_sigma]
    calc
      6*δ = ∑_i:Fin 6,δ := by simp [Nat.mul_comm]
      _ ≤ ∑i:Fin 6,Fintype.card {z:V // G.Adj (vertex i) z}:=by
        apply Finset.sum_le_sum
        intro i _
        have actual:TwoPathExtension.degree G.Adj (vertex i)=
            Fintype.card {z:V // G.Adj (vertex i) z}:=Fintype.card_congr (Equiv.refl _)
        rw [←actual]
        exact minimum (vertex i)
  omega

/-- Recruit an actual simple path of at most fourteen edges between the prescribed
vertices. A zero-edge path is retained when the endpoints coincide. -/
theorem between {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V < 6*δ) (connected:G.Connected) (x y:V):
    ∃q:Nat,q ≤ 14 ∧ ∃P:Path G.Adj (q+1),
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
  have bound:=shortest_length_le_fourteen G minimum dense w optimal
  refine ⟨w.length,bound,RoutePathTransport.toIndexed w simple,?_,?_⟩
  · exact w.getVert_zero
  · exact w.getVert_length

#check between
#print axioms between
end Erdos556External.C51SixShortNativePaths
