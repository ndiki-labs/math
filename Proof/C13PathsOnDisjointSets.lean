module
import all C13RimAnchoredEars

/-! Christian Hissibini, private. Connect simple paths on disjoint
vertex sets by an actual edge, preserving the physical support. -/
namespace Erdos556External.C13PathsOnDisjointSets

open RamseyC12 C12RostaFrame C12RimSplice C13ShortestOddRim
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

structure On {m : Nat} (H : RamseyC9.Graph m) (length : Nat) (x y : Fin m) (support : Set (Fin m)) where
  path : H.SimplePath length x y
  contained : ∀ i,path.vertex i∈support

theorem tail_mem {m l : Nat} {H : RamseyC9.Graph m} {x y : Fin m} {A : Set (Fin m)} (P : On H l x y A) :
    y∈A := by simpa only [P.path.last] using P.contained (Fin.last l)

theorem head_mem {m l : Nat} {H : RamseyC9.Graph m} {x y : Fin m} {A : Set (Fin m)} (P : On H l x y A) :
    x∈A := by
  have h := P.contained ⟨0,by omega⟩
  rwa [P.path.first] at h

def connect {m a b : Nat} {H : RamseyC9.Graph m} {x y u v : Fin m} {A B : Set (Fin m)}
    (P : On H a x y A) (Q : On H b u v B) (apart : Disjoint A B) (edge : H.Adj y u) :
    On H (a+1+b) x v (A∪B) := by
  let PQ := P.path.snoc u (fun i equal=>Set.disjoint_left.mp apart (equal ▸ P.contained i) (head_mem Q)) edge
  have meets (i : Fin (a+1+1)) (j : Fin (b+1)) (equal : PQ.vertex i=Q.path.vertex j) : PQ.vertex i=u := by
    induction i using Fin.lastCases with
    | last => exact PQ.last
    | cast i =>
      have impossible : P.path.vertex i=Q.path.vertex j := by
        simpa [PQ,RamseyC9.Graph.SimplePath.snoc] using equal
      exact (Set.disjoint_left.mp apart (P.contained i) (impossible.symm ▸ Q.contained j)).elim
  let joined := PQ.join Q.path meets
  refine ⟨joined,?_⟩
  intro i
  by_cases first : i.val<a+1
  · let j : Fin (a+1+1) := ⟨i.val,by omega⟩
    have same : joined.vertex i=PQ.vertex j := by
      simp [joined,RamseyC9.Graph.SimplePath.join,first,j]
    rw [same]
    induction j using Fin.lastCases with
    | last => rw [PQ.last];exact .inr (head_mem Q)
    | cast j =>
      have p : PQ.vertex j.castSucc=P.path.vertex j := by simp [PQ,RamseyC9.Graph.SimplePath.snoc]
      exact .inl (p.symm ▸ P.contained j)
  let j : Fin (b+1) := ⟨i.val-(a+1),by have := i.isLt;omega⟩
  have same : joined.vertex i=Q.path.vertex j := by
    simp [joined,RamseyC9.Graph.SimplePath.join,first,j]
  exact .inr (same.symm ▸ Q.contained j)

theorem rim {n k l : Nat} (G : Graph n) (R : Rim G k) (fit : l<k) {a b : Fin k}
    (turn : cycleStep a l=b ∨ cycleStep b l=a) :
    Nonempty (On (relation G) l (R.vertices a) (R.vertices b) (Set.range R.vertices)) := by
  obtain ⟨P,inR⟩ := C13RimAnchoredEars.direction G R fit turn
  exact ⟨⟨P,inR⟩⟩

theorem closes {n l : Nat} (G : Graph n) {x y : Fin n} {S : Set (Fin n)}
    (P : On (relation G) l x y S) (edge : (relation G).Adj y x) : G.ContainsCycle (l+1) :=
  (exact_iff G).mp ⟨P.path.vertex,P.path.injective,(relation G).cycle_embedding_of_closed_path P.path edge⟩

#print axioms connect
#print axioms closes
end Erdos556External.C13PathsOnDisjointSets
