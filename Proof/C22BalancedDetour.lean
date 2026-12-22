module
import all C22WeakDetour

namespace Erdos556External.C22WeakDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u
variable {V : Type u} [Fintype V] {p q : Nat} {G : SimpleGraph V}

private def backward (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) :=
  ⟨fun i=>Q.vertex i.rev, Q.injective.comp Fin.rev_injective,by
    intro k
    change G.Adj (Q.vertex (Fin.castSucc (n:=q) k).rev) (Q.vertex (Fin.succ (n:=q) k).rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (Q.step (Fin.rev (n:=q) k)).symm⟩

private theorem restore (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (extended : OutsideExtension P (backward Q)) : OutsideExtension P Q := by
  obtain ⟨d,positive,small,R,first,last,apart⟩ := extended
  change R.vertex 0 = Q.vertex (Fin.rev 0) at first
  change R.vertex (Fin.last (q+d)) = Q.vertex (Fin.last q).rev at last
  rw [Fin.rev_zero] at first
  rw [Fin.rev_last] at last
  refine ⟨d,positive,small,backward R,?_,?_,fun i j=>apart i j.rev⟩
  · change R.vertex (Fin.rev 0) = Q.vertex 0
    rwa [Fin.rev_zero]
  change R.vertex (Fin.last (q+d)).rev = Q.vertex (Fin.last q)
  rwa [Fin.rev_last]

private theorem sum4 (f : Fin 4 → Nat) : ∑ i,f i=f 0+(f 1+(f 2+f 3)) := by
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp [all]
private theorem sum5 (f : Fin 5 → Nat) : ∑ i,f i=f 0+(f 1+(f 2+(f 3+f 4))) := by
  have all : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
  simp [all]
private theorem sum6 (f : Fin 6 → Nat) : ∑ i,f i=f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  have all : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide
  simp [all]

/-- The two five-row charges sum to the six-row charge plus its four inner rows. -/
theorem balanced (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (long : 16≤p) :
    (∑ i : Fin 5,contacts P (Q.vertex i.castSucc))≤p+1 ∨
    (∑ i : Fin 5,contacts P ((backward Q).vertex i.castSucc))≤p+1 := by
  let f := fun i : Fin 6=>contacts P (Q.vertex i)
  have whole := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ e=>e)
  let I := Q.window (D:=3) ⟨1,by decide⟩
  have inner := CroppedUnorderedGapBudget.selected_injective G P I
    (fun i j=>apart i ⟨1+j.val, by have:=j.isLt;omega⟩) standard id (fun _ _ e=>e)
  rw [sum6] at whole
  rw [sum4] at inner
  rw [sum5,sum5]
  change f 0+(f 1+(f 2+(f 3+(f 4+f 5))))+(p+5+1)/7≤p+5+1 at whole
  change f 1+(f 2+(f 3+f 4))+(p+3+1)/5≤p+3+1 at inner
  change f 0+(f 1+(f 2+(f 3+f 4)))≤p+1 ∨ f 5+(f 4+(f 3+(f 2+f 1)))≤p+1
  omega

theorem extend {δ surplus : Nat} (G : SimpleGraph V)
    (qLo : 5≤q) (qHi : q≤6) (catalog : Selector q)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 16≤δ) (credit : 20≤δ+surplus) (heavy : 38≤2*δ+surplus)
    (order : 32≤Fintype.card V)
    (long : 16≤p) (roof : p≤19) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) : Extends P ∨ OutsideExtension P Q := by
  by_cases standard : Extends P
  · exact Or.inl standard
  have tryBoth := directional G qLo qHi catalog minimum margin stock credit heavy order long roof P
  by_cases five : q=5
  · subst q
    rcases balanced P Q apart standard long with left|right
    · exact tryBoth Q apart (fun _=>left)
    exact (tryBoth (backward Q) (fun i j=>apart i j.rev) (fun _=>right)).imp_right (restore P Q)
  exact tryBoth Q apart (fun h=>(five h).elim)

#print axioms balanced
#print axioms extend
end Erdos556External.C22WeakDetour
