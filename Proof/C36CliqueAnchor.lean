module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C36CliqueAnchor
open SimpleGraph Erdos556.OddWindows PathExtension
set_option autoImplicit false
universe u

macro "c36CliqueFromList%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.PathExtension `Erdos556External.PathExtension.from_list))

def Tours {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) : Prop :=
  ∀ r : Fin 4,∃ turn : Fin 4 → Fin 4,Function.Injective turn ∧ turn 0=r ∧
    ∀ i : Fin 3,G.Adj (Q.vertex (turn i.castSucc)) (Q.vertex (turn i.succ))

private def after (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4,Nat.mod_lt _ (by decide)⟩

private theorem rotate_cycle {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4)
    (label : Fin 4 → Fin 4) (once : Function.Injective label)
    (edges : ∀ i : Fin 4,G.Adj (Q.vertex (label i)) (Q.vertex (label (after i)))) : Tours G Q := by
  intro r
  obtain ⟨j,head⟩ := Finite.injective_iff_surjective.mp once r
  let rot (i : Fin 4) : Fin 4 := ⟨(j.val+i.val)%4,Nat.mod_lt _ (by decide)⟩
  have injective : Function.Injective rot := by
    intro a b equal
    have same := congrArg Fin.val equal
    change (j.val+a.val)%4=(j.val+b.val)%4 at same
    exact Fin.ext (by omega)
  have start : rot 0=j := Fin.ext (by change (j.val+0)%4=j.val;omega)
  refine ⟨label ∘ rot,once.comp injective,by simpa [Function.comp_def,start] using head,?_⟩
  intro i
  have next : after (rot i.castSucc)=rot i.succ := Fin.ext (by
    change ((j.val+i.val)%4+1)%4=(j.val+(i.val+1))%4
    omega)
  rw [Function.comp_apply,Function.comp_apply,←next]
  exact edges (rot i.castSucc)

theorem tours {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4)
    (cyclic : G.Adj (Q.vertex 0) (Q.vertex 3) ∨
      (G.Adj (Q.vertex 0) (Q.vertex 2) ∧ G.Adj (Q.vertex 1) (Q.vertex 3))) : Tours G Q := by
  rcases cyclic with closing|⟨a,b⟩
  · refine rotate_cycle G Q id (fun _ _ h=>h) ?_
    intro i
    fin_cases i
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    exact closing.symm
  let label : Fin 4 → Fin 4 := fun i=>[0,2,3,1][i.val]
  have once : Function.Injective label := by decide +kernel
  refine rotate_cycle G Q label once ?_
  intro i
  fin_cases i
  · exact a
  · exact Q.step 2
  · exact b.symm
  exact (Q.step 0).symm

private theorem forward {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i ≠ Q.vertex j)
    (tour : Tours G Q)
    (i j : Fin (p+1)) (before : i<j) (near : j.val ≤ i.val+5)
    (anchor : ∀ r,G.Adj (P.vertex j) (Q.vertex r)) (z : V)
    (awayP : ∀ i,P.vertex i ≠ z) (awayQ : ∀ i,Q.vertex i ≠ z)
    (hitP : G.Adj (P.vertex i) z) (r : Fin 4) (hitQ : G.Adj z (Q.vertex r)) : Extends P := by
  obtain ⟨rot,rotate,start,steps⟩ := tour r
  have enter : G.Adj z (Q.vertex (rot 0)) := by rw [start];exact hitQ
  have between (a b : Fin 4) (next : a.val+1=b.val) : G.Adj (Q.vertex (rot a)) (Q.vertex (rot b)) := by
    let i : Fin 3 := ⟨a.val,by have h:=b.isLt;omega⟩
    have left : i.castSucc=a := Fin.ext rfl
    have right : i.succ=b := Fin.ext next
    simpa only [left,right] using steps i
  have old : P.vertex i ≠ P.vertex j := fun same=>ne_of_lt before (P.injective same)
  have differentQ (a b : Fin 4) (different : a ≠ b) : Q.vertex (rot a) ≠ Q.vertex (rot b) :=
    fun same=>different (rotate (Q.injective same))
  have forward : i.val<j.val := before
  by_cases close : j.val ≤ i.val+2
  · refine (c36CliqueFromList%) P i j [P.vertex i, z, Q.vertex (rot 0), P.vertex j]
      before (by change j.val < i.val+3;omega) (by change i.val+3 ≤ j.val+2;omega) ?_ rfl rfl rfl ?_
    · exact ⟨by simp [List.nodup_cons,old,awayP,apart,fun i=>(awayP i).symm,fun i j=>(apart i j).symm,fun a=> (awayQ a).symm],.cons hitP (.cons enter (.cons (anchor (rot 0)).symm (.single _)))⟩
    intro v mem ht hz q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact (ht rfl).elim
    · exact awayP q
    · exact apart q (rot 0)
    exact (hz rfl).elim
  by_cases middle : j.val ≤ i.val+4
  · refine (c36CliqueFromList%) P i j [P.vertex i, z, Q.vertex (rot 0), Q.vertex (rot 1), Q.vertex (rot 2), P.vertex j]
      before (by change j.val < i.val+5;omega) (by change i.val+5 ≤ j.val+2;omega) ?_ rfl rfl rfl ?_
    · exact ⟨by simp [List.nodup_cons,old,awayP,apart,fun i=>(awayP i).symm,fun i j=>(apart i j).symm,fun a=> (awayQ a).symm, differentQ 0 1 (by decide), differentQ 0 2 (by decide), differentQ 1 2 (by decide)],.cons hitP (.cons enter (.cons (between 0 1 (by decide)) (.cons (between 1 2 (by decide)) (.cons (anchor (rot 2)).symm (.single _)))))⟩
    intro v mem ht hz q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ht rfl).elim
    · exact awayP q
    · exact apart q (rot 0)
    · exact apart q (rot 1)
    · exact apart q (rot 2)
    exact (hz rfl).elim
  refine (c36CliqueFromList%) P i j [P.vertex i, z, Q.vertex (rot 0), Q.vertex (rot 1), Q.vertex (rot 2), Q.vertex (rot 3), P.vertex j]
    before (by change j.val < i.val+6;omega) (by change i.val+6 ≤ j.val+2;omega) ?_ rfl rfl rfl ?_
  · exact ⟨by simp [List.nodup_cons,old,awayP,apart,fun i=>(awayP i).symm,fun i j=>(apart i j).symm,fun a=> (awayQ a).symm, differentQ 0 1 (by decide), differentQ 0 2 (by decide), differentQ 0 3 (by decide), differentQ 1 2 (by decide), differentQ 1 3 (by decide), differentQ 2 3 (by decide)],.cons hitP (.cons enter (.cons (between 0 1 (by decide)) (.cons (between 1 2 (by decide)) (.cons (between 2 3 (by decide)) (.cons (anchor (rot 3)).symm (.single _))))))⟩
  intro v mem ht hz q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ht rfl).elim
  · exact awayP q
  · exact apart q (rot 0)
  · exact apart q (rot 1)
  · exact apart q (rot 2)
  · exact apart q (rot 3)
  exact (hz rfl).elim

/-- A full contact to the exterior four-clique forbids any vertex attached to
that clique from touching the original path within five columns of the contact. -/
theorem no_neighbor {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i ≠ Q.vertex j)
    (tour : Tours G Q) (absent : ¬Extends P)
    (i j : Fin (p+1)) (different : i ≠ j) (near : i.val ≤ j.val+5 ∧ j.val ≤ i.val+5)
    (anchor : ∀ r,G.Adj (P.vertex j) (Q.vertex r)) (z : V)
    (awayP : ∀ i,P.vertex i ≠ z) (awayQ : ∀ i,Q.vertex i ≠ z)
    (r : Fin 4) (hitQ : G.Adj z (Q.vertex r)) : ¬G.Adj (P.vertex i) z := by
  intro hitP
  by_cases forwardOrder : i<j
  · exact absent (forward G P Q apart tour i j forwardOrder near.2 anchor z awayP awayQ hitP r hitQ)
  let P' := reversed (edge:=G.Adj) (fun _ _ e=>e.symm) P
  let i' : Fin (p+1) := ⟨p-i.val,by omega⟩
  let j' : Fin (p+1) := ⟨p-j.val,by omega⟩
  have ne : i.val ≠ j.val := fun equal=>different (Fin.ext equal)
  have first : P'.vertex i'=P.vertex i := by
    have raw : p-(p-i.val)=i.val := by have h:=i.isLt;omega
    exact congrArg P.vertex (Fin.ext raw)
  have last : P'.vertex j'=P.vertex j := by
    have raw : p-(p-j.val)=j.val := by have h:=j.isLt;omega
    exact congrArg P.vertex (Fin.ext raw)
  apply absent
  apply extends_reversed (fun _ _ e=>e.symm) P
  refine forward G P' Q (fun a b=>apart _ b) tour i' j' ?_ ?_
    (fun k=>last.symm ▸ anchor k) z (fun a=>awayP _) awayQ (first.symm ▸ hitP) r hitQ
  · change p-i.val<p-j.val
    have actualI := i.isLt
    have actualJ := j.isLt
    change ¬i.val<j.val at forwardOrder
    omega
  change p-j.val ≤ p-i.val+5
  omega

#print axioms no_neighbor
end Erdos556External.C36CliqueAnchor
