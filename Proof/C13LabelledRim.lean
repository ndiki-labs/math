module
public meta import Lean.PrivateName
import all C13RimGeometry
import all Erdos556External.SelectedDegreeBudget

/-! Christian Hissibini, private. The Kopylov instance and the genuine
graph of the stability stop have the same labelled edges and cycles. -/
namespace Erdos556External.C13LabelledRim

open SimpleGraph Erdos556.OddWindows C13StabilityRecruitment C13RimGeometry
open ActualOddBase (labelled)
open scoped Classical
set_option autoImplicit false

private theorem two_connected {V : Type} [Fintype V] (G : SimpleGraph V)
    (room : 3≤Fintype.card V) (deletion : DeletionConnected G) :
    (labelled G).IsTwoConnected := by
  classical
  refine ⟨room,?_⟩
  intro removed a b aFree bFree
  let e := Fintype.equivFin V
  let x := e.symm removed
  let u : ↥({x}ᶜ : Set V) := ⟨e.symm a,fun same=>aFree (e.symm.injective same)⟩
  let v : ↥({x}ᶜ : Set V) := ⟨e.symm b,fun same=>bFree (e.symm.injective same)⟩
  obtain ⟨P⟩ := deletion x u v
  let Q := P.bypass
  let f (i : Fin (Q.length+1)) := e (Q.getVert i.val).val
  have once : Function.Injective f := by
    intro i j same
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    exact P.bypass_isPath.getVert_injOn (by change i.val≤Q.length;omega)
      (by change j.val≤Q.length;omega) (Subtype.ext (e.injective same))
  refine ⟨Q.length,⟨f,once,?_,?_,?_⟩,?_⟩
  · change e (Q.getVert 0).val=a
    rw [Q.getVert_zero]
    exact e.apply_symm_apply a
  · change e (Q.getVert Q.length).val=b
    rw [Q.getVert_length]
    exact e.apply_symm_apply b
  · intro i
    have hi := i.isLt
    change G.Adj (e.symm (e (Q.getVert i.val).val)) (e.symm (e (Q.getVert (i.val+1)).val))
    simp only [Equiv.symm_apply_apply]
    exact Q.adj_getVert_succ (by omega)
  intro i same
  change e (Q.getVert i.val).val=removed at same
  exact (Q.getVert i.val).property (e.injective (same.trans (e.apply_symm_apply removed).symm))

macro "rimWalk%":term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13RimGeometry `Erdos556External.C13RimGeometry.walk_of_indices))

private theorem no_long_cycle {V : Type} [Fintype V] (G : SimpleGraph V)
    (ceiling : CycleCeiling G) : ¬(labelled G).HasCycleAtLeast 13 := by
  classical
  rintro ⟨n,large,f,once,rim⟩
  let e := Fintype.equivFin V
  let step (i : Fin (n-1+1)) : Fin n := Fin.cast (by omega) i
  let P : Path G.Adj (n-1+1) :=
    ⟨e.symm ∘ f ∘ step,e.symm.injective.comp (once.comp (Fin.cast_injective _)),by
      intro i
      let start : Fin n := ⟨i.val,by have := i.isLt;omega⟩
      have t := rim start
      have next : RamseyC9.cycleStep start 1=step i.succ := by
        apply Fin.ext
        change (i.val+1)%n=i.val+1
        exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
      rw [next] at t
      exact t⟩
  obtain ⟨Q,length,support⟩ := rimWalk% P
  have path : Q.IsPath := by
    rw [Walk.isPath_def,support]
    exact List.nodup_ofFn_ofInjective P.injective
  let a := P.vertex ⟨0,by omega⟩
  let b := P.vertex ⟨n-1,by omega⟩
  have back : G.Adj b a := by
    have last := rim (⟨n-1,by omega⟩ : Fin n)
    have wrap : RamseyC9.cycleStep (⟨n-1,by omega⟩ : Fin n) 1=⟨0,by omega⟩ := by
      apply Fin.ext
      change (n-1+1)%n=0
      rw [show n-1+1=n by omega,Nat.mod_self]
    rw [wrap] at last
    exact last
  let E : G.Walk b a := .cons back .nil
  have short : E.IsPath := by rw [Walk.isPath_def]; change [b,a].Nodup; simp [back.ne]
  have apart : Q.support.tail.Disjoint E.support.tail := by
    apply List.disjoint_left.mpr
    intro v inQ inE
    change v∈[a] at inE
    have same := List.mem_singleton.mp inE
    subst v
    have qNodup : (a::Q.support.tail).Nodup := by
      have eq : a::Q.support.tail=Q.support := Q.cons_tail_support
      rw [eq]
      exact path.support_nodup
    exact (List.nodup_cons.mp qNodup).1 inQ
  have eLength : E.length=1 := rfl
  have closed := path.isCycle_append short apart (by omega)
  have maximum := ceiling (Q.append E) closed
  rw [Walk.length_append,length,eLength] at maximum
  omega

theorem twelve {V : Type} [Fintype V] (G : SimpleGraph V)
    (large : 15≤Fintype.card V) (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (dense : 5*Fintype.card V-12<G.edgeSet.ncard) : Nonempty (Rim G) := by
  classical
  have edges := SelectedDegreeBudget.labelled_edges G
  rw [←G.coe_edgeFinset,Set.ncard_coe_finset] at dense
  obtain ⟨p,once,steps⟩ := C13StoppedRim.exists_twelve (labelled G) large
    (two_connected G (by omega) deletion) (no_long_cycle G ceiling) (edges.symm ▸ dense)
  let e := Fintype.equivFin V
  have next (i : Fin 12) : RamseyC9.cycleStep i 1=i+1 := by
    apply Fin.ext
    rfl
  refine ⟨⟨⟨e.symm ∘ p,e.symm.injective.comp once⟩,?_⟩⟩
  intro i
  have step := steps i
  rw [next] at step
  exact step

#print axioms twelve
end Erdos556External.C13LabelledRim
