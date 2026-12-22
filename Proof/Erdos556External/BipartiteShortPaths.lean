module
public meta import Lean.PrivateName
import all Erdos556External.ShortNativePaths
import all Erdos556External.BipartiteLayerTransport
import Lean

/-! Private necessary support for exact initial paths, Christian Hissibini.
The actual bipartition makes the0/1/4/5 neighbourhoods disjoint in a shortest
walk of length>=5. This sharpens the general bound8 to4. No graph enumeration
or replacement of the real graph by a witness view occurs. -/
namespace Erdos556External.BipartiteShortPaths
open SimpleGraph Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

macro "walkFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortNativePaths name.getId))

private theorem bool_two_steps {a b c:Bool} (first:a≠b) (last:b≠c):a=c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem bool_flip (a b c:Bool) (edge:b≠c):(a=c ↔ a≠b) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem shortest_walk {V:Type u} (G:SimpleGraph V) (connected:G.Connected) (x y:V):
    ∃w:G.Walk x y,w.IsPath ∧ ∀r:G.Walk x y,w.length ≤ r.length := by
  classical
  obtain ⟨initial⟩:=connected.preconnected x y
  have existsLength:∃q:Nat,∃w:G.Walk x y,w.length=q:=⟨initial.length,initial,rfl⟩
  obtain ⟨w,equal⟩:=Nat.find_spec existsLength
  have optimal:∀r:G.Walk x y,w.length ≤ r.length := by
    intro r
    rw [equal]
    exact Nat.find_min' existsLength ⟨r,rfl⟩
  have restored:w.bypass=w:=(Walk.length_le_bypass_length_iff w).mp (optimal w.bypass)
  exact ⟨w,by rw [←restored];exact w.bypass_isPath,optimal⟩

private theorem length_le_four {V:Type u} [Fintype V] {δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V < 4*δ) (part:V → Bool)
    (proper:∀x y,G.Adj x y → part x≠part y) {x y:V}
    (w:G.Walk x y) (optimal:∀r:G.Walk x y,w.length ≤ r.length):w.length ≤ 4 := by
  classical
  by_contra long
  have five:5 ≤ w.length:=by omega
  have e01:=proper _ _ (w.adj_getVert_succ (i:=0) (by omega))
  have e12:=proper _ _ (w.adj_getVert_succ (i:=1) (by omega))
  have e23:=proper _ _ (w.adj_getVert_succ (i:=2) (by omega))
  have e34:=proper _ _ (w.adj_getVert_succ (i:=3) (by omega))
  have e45:=proper _ _ (w.adj_getVert_succ (i:=4) (by omega))
  have h04:part (w.getVert 0)=part (w.getVert 4):=
    (bool_two_steps e01 e12).trans (bool_two_steps e23 e34)
  have h15:part (w.getVert 1)=part (w.getVert 5):=
    (bool_two_steps e12 e23).trans (bool_two_steps e34 e45)
  let position:Fin 4 → Nat:=fun i=>if i.val < 2 then i.val else i.val+2
  let vertex:Fin 4 → V:=fun i=>w.getVert (position i)
  have posBound:∀i:Fin 4,position i ≤ 5 := by
    intro i
    have hi:=i.isLt
    dsimp only [position]
    split_ifs <;> omega
  have separated:∀i j:Fin 4,i≠j → i.val%2=j.val%2 →
      position i+3 ≤ position j ∨ position j+3 ≤ position i := by
    intro i j different parity
    have hi:=i.isLt
    have hj:=j.isLt
    have unequal:i.val≠j.val:=fun h=>different (Fin.ext h)
    dsimp only [position]
    split_ifs <;> omega
  have labelAt:∀i:Fin 4,part (vertex i)=
      if i.val%2=0 then part (w.getVert 0) else part (w.getVert 1) := by
    intro i
    fin_cases i
    · simp [vertex,position]
    · simp [vertex,position]
    · simpa [vertex,position] using h04.symm
    · simpa [vertex,position] using h15.symm
  let S:=Σi:Fin 4,{z:V // G.Adj (vertex i) z}
  let f:S → V:=fun z=>z.2.val
  have injective:Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ same
    change a.val=b.val at same
    by_cases equal:i=j
    · subst j
      have ab:a=b:=Subtype.ext same
      cases ab
      rfl
    · have first:G.Adj (vertex i) a.val:=a.property
      have last:G.Adj (vertex j) a.val:=by rw [same];exact b.property
      by_cases parity:i.val%2=j.val%2
      · rcases separated i j equal parity with order|order
        · exact False.elim ((walkFact% Erdos556External.ShortNativePaths.no_common_neighbor)
            w optimal (position i) (position j) order (by have h:=posBound j;omega) a.val first last)
        · exact False.elim ((walkFact% Erdos556External.ShortNativePaths.no_common_neighbor)
            w optimal (position j) (position i) order (by have h:=posBound i;omega) a.val last first)
      · have labels:part (vertex i)≠part (vertex j) := by
          rw [labelAt i,labelAt j]
          by_cases ip:i.val%2=0 <;> by_cases jp:j.val%2=0
          · exact False.elim (parity (by omega))
          · simpa only [if_pos ip,if_neg jp] using e01
          · simpa only [if_neg ip,if_pos jp] using Ne.symm e01
          · exact False.elim (parity (by omega))
        exact False.elim (labels (bool_two_steps (proper _ _ first) (Ne.symm (proper _ _ last))))
  have upper:=Fintype.card_le_of_injective f injective
  have lower:4*δ ≤ Fintype.card S := by
    rw [Fintype.card_sigma]
    calc
      4*δ = ∑_i:Fin 4,δ := by simp [Nat.mul_comm]
      _ ≤ ∑i:Fin 4,Fintype.card {z:V // G.Adj (vertex i) z}:=by
        apply Finset.sum_le_sum
        intro i _
        have actual:TwoPathExtension.degree G.Adj (vertex i)=
            Fintype.card {z:V // G.Adj (vertex i) z}:=Fintype.card_congr (Equiv.refl _)
        rw [←actual]
        exact minimum (vertex i)
  omega

theorem between {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V < 4*δ) (part:V → Bool)
    (proper:∀x y,G.Adj x y → part x≠part y)
    (connected:G.Connected) (x y:V):
    ∃q:Nat,q ≤ 4 ∧ ∃P:Path G.Adj (q+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨q,by omega⟩=y := by
  obtain ⟨w,simple,optimal⟩:=shortest_walk G connected x y
  refine ⟨w.length,length_le_four G minimum dense part proper w optimal,
    RoutePathTransport.toIndexed w simple,?_,?_⟩
  · exact w.getVert_zero
  · exact w.getVert_length

/-- The same edge-count parity as the exact initial-path contract. -/
theorem path_parity {V:Type u} {p:Nat} (G:SimpleGraph V) (part:V → Bool)
    (proper:∀x y,G.Adj x y → part x≠part y) (P:Path G.Adj (p+1)):
    BipartiteLayerTransport.parity (part (P.vertex ⟨0,by omega⟩))
      (part (P.vertex ⟨p,by omega⟩)) p := by
  have classify:∀k:Nat,∀hk:k ≤ p,
      (part (P.vertex ⟨0,by omega⟩)=part (P.vertex ⟨k,by omega⟩) ↔ k%2=0) := by
    intro k
    induction k with
    | zero => intro hk;simp
    | succ k ih =>
      intro hk
      have old:=ih (by omega)
      have adjacent:=P.step ⟨k,by omega⟩
      have edge:=proper _ _ adjacent
      have flip:=bool_flip (part (P.vertex ⟨0,by omega⟩))
        (part (P.vertex ⟨k,by omega⟩)) (part (P.vertex ⟨k+1,by omega⟩)) edge
      have arithmetic:(¬k%2=0) ↔ (k+1)%2=0:=by omega
      exact flip.trans ((not_congr old).trans arithmetic)
  unfold BipartiteLayerTransport.parity
  have last:=classify p (Nat.le_refl p)
  by_cases same:part (P.vertex ⟨0,by omega⟩)=part (P.vertex ⟨p,by omega⟩)
  · rw [if_pos same]
    exact last.mp same
  · rw [if_neg same]
    have notZero:¬p%2=0:=fun h=>same (last.mpr h)
    omega

#check between
#print axioms between
#check path_parity
#print axioms path_parity
end Erdos556External.BipartiteShortPaths
