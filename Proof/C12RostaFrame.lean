module
import all C12RostaSpokes

/-! Christian Hissibini, private. Recruit the two splice patterns
from a real rim with fixed outside vertices and actual red adjacencies. -/
namespace Erdos556External.C12RostaFrame

open RamseyC12 C12ShortCircumference
set_option autoImplicit false
set_option maxRecDepth 8192

structure Rim {n : Nat} (G : Graph n) (k : Nat) where
  vertices : Fin k ↪ Fin n
  follows : ∀ i j : Fin k,j.val=(i.val+1)%k → G.adj (vertices i) (vertices j)=true

def outside {n k : Nat} {G : Graph n} (r : Rim G k) (x : Fin n) : Prop :=
  ∀ i,r.vertices i≠x

private def appendVertex {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin n)
    (fresh : ∀ i,f i≠x) : Fin (k+1) ↪ Fin n where
  toFun := Fin.lastCases x f
  inj' := by
    intro a b h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => exact (fresh j (by simpa using h.symm)).elim
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact (fresh i (by simpa using h)).elim
      | cast j => exact congrArg Fin.castSucc (f.injective (by simpa using h))

private theorem labels_old {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin n)
    (fresh : ∀ i,f i≠x) (i : Fin (k+1)) (old : i.val<k) :
    appendVertex f x fresh i=f ⟨i.val,old⟩ := by
  have eq : (Fin.castSucc (⟨i.val,old⟩ : Fin k))=i := Fin.ext rfl
  calc
    appendVertex f x fresh i=appendVertex f x fresh (Fin.castSucc ⟨i.val,old⟩) :=
      congrArg (appendVertex f x fresh) eq.symm
    _ = f ⟨i.val,old⟩ := by
      exact Fin.lastCases_castSucc (motive:=fun _=>Fin n) (last:=x) (cast:=fun a=>f a) ⟨i.val,old⟩

private theorem labels_last {k n : Nat} (f : Fin k ↪ Fin n) (x : Fin n)
    (fresh : ∀ i,f i≠x) (i : Fin (k+1)) (last : i.val=k) :
    appendVertex f x fresh i=x := by
  rw [show i=Fin.last k from Fin.ext last]
  change Fin.lastCases x f (Fin.last k)=x
  simp

private theorem rim_of_pattern {n k s : Nat} (G : Graph n) (r : Rim G k)
    (labels : Fin s→Fin n)
    (same : ∀ i (old : i.val<k), labels i=r.vertices ⟨i.val,old⟩)
    {a b : Fin s} (edge : C12RostaSpokes.rim k s a b=true) :
    G.adj (labels a) (labels b)=true := by
  obtain ⟨first,second,fwd | back⟩ := of_decide_eq_true edge
  rw [same a first,same b second]
  · exact r.follows _ _ fwd.symm
  rw [same a first,same b second,G.symm]
  exact r.follows _ _ back.symm

private theorem named_spoke {n s : Nat} (G : Graph n) (labels : Fin s→Fin n)
    (source target : Nat) (u v : Fin n)
    (atSource : ∀ a,a.val=source → labels a=u)
    (atTarget : ∀ a,a.val=target → labels a=v)
    (edge : G.adj u v=true) {a b : Fin s}
    (named : C12RostaSpokes.undirected s source target a b=true) :
    G.adj (labels a) (labels b)=true := by
  rcases of_decide_eq_true named with ⟨first,second⟩ | ⟨first,second⟩
  · rwa [atSource _ first,atTarget _ second]
  rw [atSource _ second,atTarget _ first,G.symm]
  exact edge

theorem grows_one {n k : Nat} (G : Graph n) (short : k=9 ∨ k=10 ∨ k=11)
    (r : Rim G k) (x : Fin n) (fresh : outside r x)
    (zero : G.adj (r.vertices ⟨0,by omega⟩) x=true)
    (one : G.adj (r.vertices ⟨1,by omega⟩) x=true) :
    (relation G).HasCycleAtLeast (k+1) := by
  let labels := appendVertex r.vertices x fresh
  have old := labels_old r.vertices x fresh
  have last := labels_last r.vertices x fresh
  refine ⟨k+1,le_rfl,C12RostaSpokes.grows_one G short labels ?_⟩
  intro a b valid
  have e : (C12RostaSpokes.rim k (k+1) a b || C12RostaSpokes.undirected (k+1) 0 k a b ||
    C12RostaSpokes.undirected (k+1) 1 k a b)=true := valid
  rcases Bool.or_eq_true_iff.mp e with first | named
  · rcases Bool.or_eq_true_iff.mp first with original | named
    · exact rim_of_pattern G r labels old original
    exact named_spoke G labels 0 k _ x (fun i eq=>by rw [old i (by omega)]; congr) last zero named
  exact named_spoke G labels 1 k _ x (fun i eq=>by rw [old i (by omega)]; congr) last one named

theorem grows_two {n k : Nat} (G : Graph n) (short : k=9 ∨ k=10 ∨ k=11)
    (r : Rim G k) (d : Fin k) (second : 2 ≤ d.val) (spacing : d.val+1 < k)
    (x y : Fin n) (xOutside : outside r x) (yOutside : outside r y) (different : x≠y)
    (zero : G.adj (r.vertices ⟨0,by omega⟩) x=true)
    (dEdge : G.adj (r.vertices d) x=true)
    (one : G.adj (r.vertices ⟨1,by omega⟩) y=true)
    (afterD : G.adj (r.vertices ⟨d.val+1,spacing⟩) y=true) :
    (relation G).HasCycleAtLeast (k+2) := by
  let front := appendVertex r.vertices x xOutside
  have yFresh (i : Fin (k+1)) : front i≠y := by
    by_cases h : i.val<k
    · rw [labels_old r.vertices x xOutside i h]
      exact yOutside _
    rw [labels_last r.vertices x xOutside i (by omega)]
    exact different
  let labels := appendVertex front y yFresh
  have old (i : Fin (k+2)) (inside : i.val<k) :
      labels i=r.vertices ⟨i.val,inside⟩ := by
    rw [labels_old front y yFresh i (by omega)]
    exact labels_old r.vertices x xOutside _ inside
  have fixedX (i : Fin (k+2)) (position : i.val=k) : labels i=x := by
    rw [labels_old front y yFresh i (by omega)]
    exact labels_last r.vertices x xOutside _ position
  have fixedY := labels_last front y yFresh
  have fixedR (j : Fin k) (i : Fin (k+2)) (position : i.val=j.val) :
      labels i=r.vertices j :=
    (old i (position.symm ▸ j.isLt)).trans (congrArg r.vertices (Fin.ext position))
  refine ⟨k+2,le_rfl,C12RostaSpokes.grows_two G short d second spacing labels ?_⟩
  intro a b valid
  have e : (C12RostaSpokes.rim k (k+2) a b ||
    (C12RostaSpokes.undirected (k+2) 0 k a b || C12RostaSpokes.undirected (k+2) d.val k a b) ||
    (C12RostaSpokes.undirected (k+2) 1 (k+1) a b || C12RostaSpokes.undirected (k+2) (d.val+1) (k+1) a b))=true := valid
  rcases Bool.or_eq_true_iff.mp e with first | yArcs
  · rcases Bool.or_eq_true_iff.mp first with original | xArcs
    · exact rim_of_pattern G r labels old original
    rcases Bool.or_eq_true_iff.mp xArcs with zx | dx
    · exact named_spoke G labels 0 k _ x (fixedR ⟨0,by omega⟩) fixedX zero zx
    exact named_spoke G labels d.val k _ x (fixedR d) fixedX dEdge dx
  rcases Bool.or_eq_true_iff.mp yArcs with oy | dy
  · exact named_spoke G labels 1 (k+1) _ y (fixedR ⟨1,by omega⟩) fixedY one oy
  exact named_spoke G labels (d.val+1) (k+1) _ y (fixedR ⟨d.val+1,spacing⟩) fixedY afterD dy

#print axioms grows_one
#print axioms grows_two

end Erdos556External.C12RostaFrame
