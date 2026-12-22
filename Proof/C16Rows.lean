module
import all C16RingPressure

namespace Erdos556External.C16Rows
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C16RingPressure
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

def middle {q : Nat} (i : Fin q) : Fin (q+2) :=
  if h:i.val+1<q then ⟨i.val+1,by omega⟩ else Fin.last (q+1)
def initial {q : Nat} (i : Fin q) : Fin (q+2) := i.castSucc.castSucc

variable {V : Type u} {p q : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}

def vertex (z : Exterior P Q apart) (i : Fin (q+2)) : V :=
  if h:i.val<q+1 then Q.vertex ⟨i.val,h⟩ else z.val.val

theorem base (z : Exterior P Q apart) (i : Fin (q+1)) : vertex z i.castSucc=Q.vertex i := by
  unfold vertex
  rw [dite_eq_left (show i.castSucc.val<q+1 from i.isLt)]
  exact congrArg Q.vertex (Fin.ext rfl)

theorem final (z : Exterior P Q apart) : vertex z (Fin.last (q+1))=z.val.val := by simp [vertex]

theorem distinct (z : Exterior P Q apart) (i : Fin (q+1)) : Q.vertex i≠z.val.val :=
  fun eq=>z.property i (Subtype.ext eq)

theorem outside (z : Exterior P Q apart) (i : Fin (p+1)) (j : Fin (q+2)) :
    P.vertex i≠vertex z j := by
  unfold vertex
  split
  · exact apart _ _
  exact z.val.property i

theorem once (z : Exterior P Q apart) : Function.Injective (vertex z) := by
  intro i j eq
  unfold vertex at eq
  split at eq <;> split at eq
  · exact Fin.ext (congrArg (fun x : Fin (q+1)=>x.val) (Q.injective eq))
  · exact (distinct z _ eq).elim
  · exact (distinct z _ eq.symm).elim
  exact Fin.ext (by have := i.isLt;have := j.isLt;omega)

theorem adjCyclic {n : Nat} (v : Fin (n+1)→V)
    (next : ∀ a b : Fin (n+1),a.val+1=b.val→G.Adj (v a) (v b))
    (loop : G.Adj (v 0) (v (Fin.last n))) (a b : Fin (n+1))
    (yes : cyclic a b=true) : G.Adj (v a) (v b) := by
  rcases of_decide_eq_true yes with forward|reverse|⟨l,r⟩|⟨r,l⟩
  · exact next _ _ forward
  · exact (next _ _ reverse).symm
  · rwa [show a=0 from Fin.ext l,show b=Fin.last n from Fin.ext r]
  rw [show b=0 from Fin.ext r,show a=Fin.last n from Fin.ext l]
  exact loop.symm

theorem forward (Q : Path G.Adj (q+1)) (a b : Fin (q+1))
    (next : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
  let k : Fin q := ⟨a.val,by have := b.isLt;omega⟩
  rw [show a=k.castSucc from Fin.ext rfl,show b=k.succ from Fin.ext next.symm]
  exact Q.step k

theorem ring (z : Exterior P Q apart) (first : G.Adj (Q.vertex 0) z.val.val)
    (last : G.Adj (Q.vertex (Fin.last q)) z.val.val) :
    ∀ a b,cyclic a b=true→G.Adj (vertex z a) (vertex z b) := by
  apply adjCyclic (vertex z)
  · intro a b next
    by_cases inside : b.val<q+1
    · let k : Fin q := ⟨a.val,by omega⟩
      rw [show a=k.castSucc.castSucc from Fin.ext rfl,show b=k.succ.castSucc from Fin.ext next.symm,
        base,base]
      exact Q.step k
    have := b.isLt
    rw [show a=(Fin.last q).castSucc from Fin.ext (by simp;omega),
        show b=Fin.last (q+1) from Fin.ext (by simp;omega),base,final]
    exact last
  rw [show (0 : Fin (q+2))=(0 : Fin (q+1)).castSucc from Fin.ext rfl,base,final]
  exact first

#print axioms ring
end Erdos556External.C16Rows
