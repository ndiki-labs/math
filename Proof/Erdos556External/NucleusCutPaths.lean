module
import all Erdos556External.CompleteCutPaths

/-! Private #556, Christian Hissibini. Unbounded actual complete-cut
constructors needed by the nucleus-return witness paths. These reproduce
our admitted private constructors of CompleteCutPaths in a new namespace,
without changing any admitted source. No independent progress unit.
-/
namespace Erdos556External.NucleusCutPaths
open RamseyC9 CompleteCutPaths
set_option autoImplicit false

theorem same_side {N a b d : Nat} (G : Graph N)
    (positive : 1≤d) (roomP : d+1≤a) (roomQ : d≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u v : Fin a) (different : u≠v) :
    ∃ path : G.SimplePath (2*d) (P u) (P v),∀ i,InCut P Q (path.vertex i) := by
  let complete : Graph a := ⟨(· ≠ ·),Ne.symm,fun _ h => h rfl⟩
  obtain ⟨order,_⟩ := complete.clique_paths (length:=d) id (fun _ _ equal => equal)
    (fun _ _ different => different) u v different (by omega) (by omega)
  let outer := P ∘ order.vertex
  let inner := fun i : Fin d => Q ⟨i.val,by have := i.isLt;omega⟩
  have outerDistinct : Function.Injective outer := pDistinct.comp order.injective
  have innerDistinct : Function.Injective inner := by
    intro i j equal
    have values := congrArg (fun k : Fin b => k.val) (qDistinct equal)
    exact Fin.ext values
  let path := G.alternatingPath outer inner outerDistinct innerDistinct
    (fun i j => apart (order.vertex i) _)
    (fun i => cut (order.vertex i.castSucc) _)
    (fun i => G.symmetric (cut (order.vertex i.succ) _))
  have first : outer 0=P u := congrArg P order.first
  have last : outer (Fin.last d)=P v := congrArg P order.last
  refine ⟨⟨path.vertex,path.injective,path.first.trans first,path.last.trans last,path.consecutive⟩,?_⟩
  intro i
  change InCut P Q (if hi : i.val%2=0 then
    outer ⟨i.val/2,by omega⟩ else inner ⟨i.val/2,by omega⟩)
  split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

theorem opposite_sides {N a b d : Nat} (G : Graph N)
    (positive : 1≤d) (roomP : d+1≤a) (roomQ : d+1≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u : Fin a) (v : Fin b) :
    ∃ path : G.SimplePath (2*d+1) (P u) (Q v),∀ i,InCut P Q (path.vertex i) := by
  obtain ⟨extra,_,extraFresh⟩ := choose_indices (s:=1) [u] (by simp;omega)
  let finish := extra 0
  have different : u≠finish := by
    have fresh : extra 0≠u := by simpa using extraFresh 0
    exact Ne.symm fresh
  obtain ⟨chosen,chosenDistinct,chosenFresh⟩ := choose_indices (s:=d) [v] (by simpa using roomQ)
  let inner := Q ∘ chosen
  obtain ⟨path,inside⟩ := same_side G positive roomP (show d≤d by omega)
    P inner pDistinct (qDistinct.comp chosenDistinct)
    (fun i j => apart i (chosen j)) (fun i j => cut i (chosen j)) u finish different
  have newEnd : ∀ i,path.vertex i≠Q v := by
    intro i equal
    rcases inside i with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact apart j v (atP.symm.trans equal)
    · exact chosenFresh j (by
        have indices := qDistinct (atQ.symm.trans equal)
        simpa only [List.mem_singleton] using indices)
  let full := path.snoc (Q v) newEnd (cut finish v)
  refine ⟨full,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact Or.inr ⟨v,full.last⟩
  | cast i =>
    have same : full.vertex i.castSucc=path.vertex i := by
      change Fin.lastCases (Q v) path.vertex i.castSucc=path.vertex i
      exact Fin.lastCases_castSucc i
    rcases inside i with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact Or.inl ⟨j,same.trans atP⟩
    · exact Or.inr ⟨chosen j,same.trans atQ⟩

#check same_side
#check opposite_sides
end Erdos556External.NucleusCutPaths
