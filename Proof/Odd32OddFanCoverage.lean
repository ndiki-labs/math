module
import all OddDetourWitnessBounds
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd32OddFanCoverage

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u

theorem paired {V : Type u} {q : Nat} (G : SimpleGraph V) (T : Path G.Adj (q+1))
    (absent : ¬Extends T) {z : V} (fresh : ∀ t,T.vertex t≠z)
    (odd : q%2=1) (rich : (q+2)/2≤contacts T z)
    (a b : Fin (q+1)) (even : a.val%2=0) (next : a.val+1=b.val) :
    G.Adj z (T.vertex a) ∨ G.Adj z (T.vertex b) := by
  classical
  let A := {i : Fin (q+1) // G.Adj z (T.vertex i)}
  let half := (q+1)/2
  let index (i : A) : Fin half := ⟨i.val.val/2,by
    have := i.val.isLt
    dsimp only [half]
    omega⟩
  have once : Function.Injective index := by
    intro i j eq
    have paired : i.val.val/2=j.val.val/2 := congrArg Fin.val eq
    apply Subtype.ext
    apply Fin.ext
    by_contra! distinct
    rcases (show i.val.val+1=j.val.val ∨ j.val.val+1=i.val.val by omega) with forward|reverse
    · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T z fresh
        i.val j.val forward i.property j.property)
    exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T z fresh
      j.val i.val reverse j.property i.property)
  by_contra! missing
  let partition : Fin half := ⟨a.val/2,by dsimp only [half];have := a.isLt;omega⟩
  have gap : ¬Function.Surjective index := by
    intro surjective
    obtain ⟨j,eq⟩ := surjective partition
    have same : j.val.val/2=a.val/2 := congrArg Fin.val eq
    rcases (show j.val.val=a.val ∨ j.val.val=b.val by omega) with first|last
    · exact missing.1 ((Fin.ext first : j.val=a) ▸ j.property)
    exact missing.2 ((Fin.ext last : j.val=b) ▸ j.property)
  have strict := Fintype.card_lt_of_injective_not_surjective index once gap
  rw [Fintype.card_fin] at strict
  change contacts T z<half at strict
  dsimp only [half] at strict
  omega

theorem widened_pair {V : Type u} {q : Nat} (G : SimpleGraph V) (T : Path G.Adj (q+1))
    (absent : ¬Extends T) {b : V} (fresh : ∀ t,T.vertex t≠b)
    (long : 7≤q) (odd : q%2=1) (rich : (q+2)/2≤contacts T b)
    (i j : Fin (q+1)) (gap : i.val+3=j.val)
    (left : G.Adj b (T.vertex i)) (right : G.Adj b (T.vertex j)) :
    (∃ k : Fin (q+1),k.val+2=i.val ∧ G.Adj b (T.vertex k)) ∨
      (∃ k : Fin (q+1),j.val+2=k.val ∧ G.Adj b (T.vertex k)) := by
  have iEven : i.val%2=0 := by
    by_contra! wrong
    let k : Fin (q+1) := ⟨i.val+1,by have := j.isLt;omega⟩
    let l : Fin (q+1) := ⟨i.val+2,by have := j.isLt;omega⟩
    rcases paired G T absent fresh odd rich k l (by dsimp only [k];omega) rfl with first|second
    · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T b fresh
        i k rfl left first)
    exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T b fresh
      l j (by dsimp only [l];omega) second right)
  by_cases early : 2 ≤ i.val
  · let k : Fin (q+1) := ⟨i.val-2,by have := i.isLt;omega⟩
    let l : Fin (q+1) := ⟨i.val-1,by have := i.isLt;omega⟩
    rcases paired G T absent fresh odd rich k l (by dsimp only [k];omega)
        (by dsimp only [k,l];omega) with first|second
    · exact Or.inl ⟨k,by dsimp only [k];omega,first⟩
    exact False.elim (absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T b fresh
      l i (by dsimp only [l];omega) second left))
  let k : Fin (q+1) := ⟨j.val+1,by omega⟩
  let l : Fin (q+1) := ⟨j.val+2,by omega⟩
  rcases paired G T absent fresh odd rich k l (by dsimp only [k];omega) rfl with first|second
  · exact False.elim (absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T b fresh
      j k rfl right first))
  exact Or.inr ⟨l,rfl,second⟩

#print axioms widened_pair
end Erdos556External.Odd32OddFanCoverage
