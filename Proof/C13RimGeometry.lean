module
public meta import Lean.PrivateName
import all Erdos556.OddWindows
import all C13RimEdgeSafe
import all C13StoppedRim


/-! Christian Hissibini, private. Every edge of the longest twelve-rim
preserves two-connectivity on contraction. Its common neighbours are
actual vertices of that rim. -/
namespace Erdos556External.C13RimGeometry

open SimpleGraph C13StabilityRecruitment
open Erdos556.OddWindows
open C13StabilitySeparator (AfterCut)
set_option autoImplicit false

structure Rim {V : Type} (G : SimpleGraph V) where
  vertex : Fin 12 ↪ V
  step (i : Fin 12) : G.Adj (vertex i) (vertex (i+1))

private theorem walk_of_indices {V : Type} {G : SimpleGraph V} {q : Nat}
    (P : Path G.Adj (q+1)) :
    ∃ w : G.Walk (P.vertex ⟨0,by omega⟩) (P.vertex ⟨q,by omega⟩),
      w.length=q ∧ w.support=List.ofFn P.vertex := by
  induction q with
  | zero =>
    refine ⟨Walk.nil,rfl,?_⟩
    simp [List.ofFn_succ]
  | succ q ih =>
    let tail : Path G.Adj (q+1) :=
      ⟨fun i => P.vertex i.succ,fun _ _ h => Fin.succ_injective _ (P.injective h),
        fun i => P.step ⟨i.val+1,by have := i.isLt;omega⟩⟩
    obtain ⟨w,amount,vertices⟩ := ih tail
    have edge : G.Adj (P.vertex ⟨0,by omega⟩) (P.vertex ⟨1,by omega⟩) := P.step ⟨0,by omega⟩
    refine ⟨Walk.cons edge w,?_,?_⟩
    · exact (Walk.length_cons edge w).trans (congrArg (·+1) amount)
    · rw [Walk.support_cons,vertices]
      exact (List.ofFn_succ (f:=P.vertex)).symm

macro "rimPath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13F0Stable name.getId))

private theorem rest_of_rim {V : Type} {G : SimpleGraph V} (C : Rim G) (i : Fin 12) :
    ∃ P : G.Walk (C.vertex (i+1)) (C.vertex i),P.IsPath ∧ P.length=11 ∧
      ∀ v∈P.support,v∈Set.range C.vertex := by
  let rotate (j : Fin 12) := i+(j+1)
  have once : Function.Injective rotate := by
    intro a b same
    change i+(a+1)=i+(b+1) at same
    exact add_right_cancel (add_left_cancel same)
  have start : rotate 0=i+1 := by simp [rotate]
  have last : rotate 11=i := by
    have wrap : (11 : Fin 12)+1=0 := by decide
    simp only [rotate,wrap,add_zero]
  let P : Path G.Adj (11+1) :=
    ⟨C.vertex ∘ rotate,C.vertex.injective.comp once,by
      intro j
      have adj := C.step (rotate j.castSucc)
      change G.Adj (C.vertex (rotate j.castSucc)) (C.vertex (rotate j.succ))
      have next : rotate j.castSucc+1=rotate j.succ := by
        have succ : (j.castSucc : Fin 12)+1=j.succ := by
          apply Fin.ext
          change (j.val+1)%12=j.val+1
          exact Nat.mod_eq_of_lt (by have := j.isLt;omega)
        rw [←succ]
        simp [rotate,add_assoc]
      simpa only [next] using adj⟩
  obtain ⟨Q,length,support⟩ := walk_of_indices P
  let Q' := Q.copy (congrArg C.vertex start) (congrArg C.vertex last)
  have qSupport : Q'.support=List.ofFn P.vertex := (Walk.support_copy _ _ _).trans support
  have simple : Q'.IsPath := by rw [Walk.isPath_def,qSupport];exact List.nodup_ofFn_ofInjective P.injective
  refine ⟨Q',simple,by simpa [Q',Walk.length_copy] using length,?_⟩
  intro v member
  rw [qSupport] at member
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
  exact ⟨rotate j,rfl⟩

theorem no_cut {V : Type} {G : SimpleGraph V} (C : Rim G) (i : Fin 12)
    (deletion : DeletionConnected G) (ceiling : CycleCeiling G) :
    (AfterCut G (C.vertex i) (C.vertex (i+1))).Connected := by
  obtain ⟨P,simple,length,_⟩ := rest_of_rim C i
  exact C13RimEdgeSafe.rim_ends_not_cut G _ _ (C.step i).ne deletion ceiling P simple (by omega)

theorem every_triangle_on_rim {V : Type} {G : SimpleGraph V} (C : Rim G) (i : Fin 12)
    (ceiling : CycleCeiling G) (w : V)
    (first : G.Adj (C.vertex i) w) (last : G.Adj (C.vertex (i+1)) w) :
    w∈Set.range C.vertex := by
  classical
  by_contra absent
  obtain ⟨P,simple,length,within⟩ := rest_of_rim C i
  let E : G.Walk (C.vertex i) (C.vertex (i+1)) := .cons first (.cons last.symm .nil)
  have support : E.support=[C.vertex i,w,C.vertex (i+1)] := rfl
  have path : E.IsPath := by
    rw [Walk.isPath_def,support]
    simp [first.ne,last.ne.symm,(C.step i).ne]
  have disjoint : E.support.tail.Disjoint P.support.tail := by
    apply List.disjoint_left.mpr
    intro v inE inP
    rw [support] at inE
    simp only [List.tail_cons,List.mem_cons,List.not_mem_nil,or_false] at inE
    rcases inE with rfl|rfl
    · exact absent (within _ (List.mem_of_mem_tail inP))
    exact (rimPath% Erdos556External.C13F0Stable.start_excluded) P simple (C.step i).ne.symm inP
  have lenE : E.length=2 := rfl
  have cycle := path.isCycle_append simple disjoint (by omega)
  have bad := ceiling (E.append P) cycle
  rw [Walk.length_append] at bad
  omega

#print axioms no_cut
#print axioms every_triangle_on_rim
end Erdos556External.C13RimGeometry
