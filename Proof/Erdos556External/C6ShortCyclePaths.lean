module
import all Erdos556.Statement
import all Erdos556.IndexedPaths
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FinCases

/-! The endpoint injection needed by the structural bound for C₆ on K₂₁.
Christian Hissibini. See C6-STRUCTURAL-PATH-COUNT-SELECTION-r1.md. -/
namespace Erdos556External.C6ShortCyclePaths

open Erdos556 Erdos556.OddWindows
set_option autoImplicit false
universe u

/-- Exact simple cycles in the graph, indexed by the canonical closing step. -/
def HasCycle {V : Type u} (G : SimpleGraph V) (n : Nat) : Prop :=
  ∃ vertices : Fin n → V, Function.Injective vertices ∧
    ∀ i, G.Adj (vertices i) (vertices (Erdos556.next i))

private theorem close {V : Type u} {G : SimpleGraph V} {n : Nat}
    (p : Path G.Adj n) (positive : 0 < n)
    (last : G.Adj (p.vertex ⟨n-1, by omega⟩) (p.vertex ⟨0, positive⟩)) :
    HasCycle G n := by
  refine ⟨p.vertex, p.injective, ?_⟩
  intro i
  by_cases advance : i.val + 1 < n
  · have before : i.val < n-1 := by omega
    have step := p.step ⟨i.val, before⟩
    have same : Erdos556.next i = ⟨i.val+1, advance⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt advance
    rw [same]
    exact step
  · have endIndex : i = ⟨n-1, by omega⟩ := by
      apply Fin.ext
      change i.val=n-1
      omega
    have wrap : Erdos556.next i = ⟨0, positive⟩ := by
      apply Fin.ext
      change (i.val + 1) % n = 0
      rw [show i.val + 1 = n by omega, Nat.mod_self]
    rw [wrap, endIndex]
    exact last

private theorem triangle {V : Type u} {G : SimpleGraph V} {a b c : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : HasCycle G 3 := by
  let p : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [a,b,c]
    ⟨by simp [ab.ne, bc.ne, ca.ne', List.nodup_cons],
      .cons ab (.cons bc (.single _))⟩ rfl
  exact close p (by decide) ca

private theorem quad {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : HasCycle G 4 := by
  let p : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [a,b,c,d]
    ⟨by simp [ab.ne, bc.ne, cd.ne, da.ne', ac, bd, List.nodup_cons],
      .cons ab (.cons bc (.cons cd (.single _)))⟩ rfl
  exact close p (by decide) da

private theorem hex {V : Type u} {G : SimpleGraph V} {u a b v d c : V}
    (ua : G.Adj u a) (ab : G.Adj a b) (bv : G.Adj b v)
    (vd : G.Adj v d) (dc : G.Adj d c) (cu : G.Adj c u)
    (nodup : ([u,a,b,v,d,c] : List V).Nodup) : HasCycle G 6 := by
  let p : Path G.Adj 6 := Erdos556.IndexedPaths.ofList [u,a,b,v,d,c]
    ⟨nodup, .cons ua (.cons ab (.cons bv (.cons vd (.cons dc (.single _)))))⟩ rfl
  exact close p (by decide) cu

private theorem interior_eq {V : Type u} {G : SimpleGraph V}
    (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4) (no6 : ¬ HasCycle G 6)
    {u a b v c d : V} (ua : G.Adj u a) (ab : G.Adj a b) (bv : G.Adj b v)
    (uc : G.Adj u c) (cd : G.Adj c d) (dv : G.Adj d v)
    (ub : u ≠ b) (uv : u ≠ v) (av : a ≠ v) (ud : u ≠ d) (cv : c ≠ v) :
    a = c ∧ b = d := by
  classical
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · exact ⟨rfl, bd⟩
    · exact False.elim (no4 (quad ab bv dv.symm cd.symm av bd))
  by_cases bd : b = d
  · subst d
    exact False.elim (no4 (quad ua ab cd.symm uc.symm ub ac))
  by_cases ad : a = d
  · subst d
    exact False.elim (no3 (triangle ab bv dv.symm))
  by_cases bc : b = c
  · subst c
    exact False.elim (no3 (triangle ua ab uc.symm))
  have un : ([u,a,b,v,d,c] : List V).Nodup := by
    simp [List.nodup_cons, ua.ne, ub, uv, ud, uc.ne, ab.ne, av, ad, ac,
      bv.ne, bd, bc, dv.ne', cv.symm, cd.ne']
  exact False.elim (no6 (hex ua ab bv dv.symm cd.symm uc.symm un))

/-- Every oriented three-edge path occupies a distinct ordered nonedge. -/
def endpointEmbedding {V : Type u} (G : SimpleGraph V)
    (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4) (no6 : ¬ HasCycle G 6) :
    Path G.Adj 4 ↪ {p : V × V // p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2} where
  toFun p := ⟨(p.vertex 0, p.vertex 3), by
    refine ⟨fun h => (by decide : (0 : Fin 4) ≠ 3) (p.injective h), ?_⟩
    intro h
    exact no4 (close p (by decide) h.symm)⟩
  inj' := by
    intro p q equal
    have first : p.vertex 0 = q.vertex 0 := congrArg (fun z => z.val.1) equal
    have last : p.vertex 3 = q.vertex 3 := congrArg (fun z => z.val.2) equal
    have ua : G.Adj (p.vertex 0) (p.vertex 1) := p.step 0
    have ab : G.Adj (p.vertex 1) (p.vertex 2) := p.step 1
    have bv : G.Adj (p.vertex 2) (p.vertex 3) := p.step 2
    have uc : G.Adj (p.vertex 0) (q.vertex 1) := by
      rw [first]
      exact q.step 0
    have cd : G.Adj (q.vertex 1) (q.vertex 2) := q.step 1
    have dv : G.Adj (q.vertex 2) (p.vertex 3) := by
      rw [last]
      exact q.step 2
    have ub : p.vertex 0 ≠ p.vertex 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (p.injective h)
    have uv : p.vertex 0 ≠ p.vertex 3 := fun h => (by decide : (0 : Fin 4) ≠ 3) (p.injective h)
    have av : p.vertex 1 ≠ p.vertex 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (p.injective h)
    have ud : p.vertex 0 ≠ q.vertex 2 := by
      rw [first]
      exact fun h => (by decide : (0 : Fin 4) ≠ 2) (q.injective h)
    have cv : q.vertex 1 ≠ p.vertex 3 := by
      rw [last]
      exact fun h => (by decide : (1 : Fin 4) ≠ 3) (q.injective h)
    obtain ⟨middle₁, middle₂⟩ := interior_eq no3 no4 no6 ua ab bv uc cd dv ub uv av ud cv
    have same : p.vertex = q.vertex := by
      funext i
      fin_cases i
      · exact first
      · exact middle₁
      · exact middle₂
      · exact last
    cases p
    cases q
    cases same
    rfl

#check endpointEmbedding
#print axioms endpointEmbedding

end Erdos556External.C6ShortCyclePaths
