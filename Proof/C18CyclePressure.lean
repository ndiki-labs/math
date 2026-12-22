module
import all C18CycleBlock
import all C28LongChordRoute

namespace Erdos556External.C18CyclePressure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C28LongChordRoute (digit)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

def selected {q : Nat} (i : Fin q) : Fin (q+2) := i.castSucc.castSucc

def connection {q : Nat} (extra : Bool) (a b : Fin (q+2)) : Prop :=
  a.val+1=b.val ∨ (a.val=0 ∧ b.val=q+1) ∨ (extra=true ∧ a.val=0 ∧ b.val=3)

instance {q : Nat} (extra : Bool) (a b : Fin (q+2)) : Decidable (connection extra a b) := by
  unfold connection
  infer_instance

structure ShortPath where
  length : Nat
  code : Nat

def ShortPath.atIndex (R : ShortPath) (q i : Nat) : Fin (q+2) :=
  ⟨digit R.code i%(q+2),Nat.mod_lt _ (by omega)⟩

def ShortPath.valid {q : Nat} (extra : Bool) (R : ShortPath) (a b : Fin (q+2)) (d : Nat) : Prop :=
  1≤R.length ∧ R.length≤d ∧ d≤R.length+1 ∧
  R.atIndex q 0=a ∧ R.atIndex q R.length=b ∧
  Function.Injective (fun i : Fin (R.length+1)=>R.atIndex q i.val) ∧
  ∀ i : Fin R.length,connection extra (R.atIndex q i.val) (R.atIndex q (i.val+1)) ∨
    connection extra (R.atIndex q (i.val+1)) (R.atIndex q i.val)

instance {q : Nat} (extra : Bool) (R : ShortPath) (a b : Fin (q+2)) (d : Nat) :
    Decidable (R.valid extra a b d) := by
  unfold ShortPath.valid Function.Injective
  infer_instance

def Certified {q w : Nat} (extra : Bool) (tab : Pattern q)
    (data : Fin q→Fin q→Fin w→ShortPath) : Prop :=
  ∀ a b : Fin q,∀ d : Fin w,a≠b →
    Forbidden w tab a b d.val →
    (data a b d).valid extra (selected a) (selected b) d.val

instance {q w : Nat} (extra : Bool) (tab : Pattern q) (data : Fin q→Fin q→Fin w→ShortPath) :
    Decidable (Certified extra tab data) := by
  unfold Certified
  infer_instance

theorem restrict {V : Type u} {p q w cap : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (z : Exterior P Q apart)
    (first : G.Adj (Q.vertex 0) z.val.val) (last : G.Adj (Q.vertex (Fin.last q)) z.val.val)
    (extra : Bool) (long : 3≤q) (chord : extra=true→∀ i : Fin (q+1),i.val=3→G.Adj (Q.vertex 0) (Q.vertex i))
    (roof : p<2*w) (wLo : 2≤w) (wHi : w≤8)
    (tab : Pattern q) (table : canChoose tab (cap+1) (labels q w)=false)
    (data : Fin q→Fin q→Fin w→ShortPath) (cert : Certified extra tab data) :
    (∑ r : Fin q,contacts P (Q.vertex r.castSucc))≤2*cap := by
  let v (i : Fin (q+2)) := if h:i.val<q+1 then Q.vertex ⟨i.val,h⟩ else z.val.val
  have initial (i : Fin (q+1)) : v i.castSucc=Q.vertex i := by
    unfold v
    rw [dite_eq_left (show i.castSucc.val<q+1 from i.isLt)]
    exact congrArg Q.vertex (Fin.ext rfl)
  have final : v (Fin.last (q+1))=z.val.val := by simp [v]
  have separate (i : Fin (q+1)) : Q.vertex i≠z.val.val :=
    fun eq=>z.property i (Subtype.ext eq)
  have outside (i : Fin (p+1)) (j : Fin (q+2)) : P.vertex i≠v j := by
    unfold v
    split
    · exact apart _ _
    exact z.val.property i
  have once : Function.Injective v := by
    intro i j eq
    unfold v at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun x : Fin (q+1)=>x.val) (Q.injective eq))
    · exact (separate _ eq).elim
    · exact (separate _ eq.symm).elim
    exact Fin.ext (by have := i.isLt;have := j.isLt;omega)
  have known (a b : Fin (q+2)) (hit : connection extra a b) : G.Adj (v a) (v b) := by
    rcases hit with next|⟨l,r⟩|⟨yes,l,r⟩
    · by_cases inside : b.val<q+1
      · let k : Fin q := ⟨a.val,by omega⟩
        rw [show a=k.castSucc.castSucc from Fin.ext rfl,show b=k.succ.castSucc from Fin.ext next.symm,
          initial,initial]
        exact Q.step k
      have := b.isLt
      rw [show a=(Fin.last q).castSucc from Fin.ext (by simp;omega),
          show b=Fin.last (q+1) from Fin.ext (by simp;omega),initial,final]
      exact last
    · rw [show a=(0 : Fin (q+1)).castSucc from Fin.ext l,show b=Fin.last (q+1) from Fin.ext r,initial,final]
      exact first
    let c : Fin (q+1) := ⟨3,by omega⟩
    rw [show a=(0 : Fin (q+1)).castSucc from Fin.ext l,show b=c.castSucc from Fin.ext r,initial,initial]
    exact chord yes c rfl
  apply C18CycleBlock.bound G P roof (fun r=>Q.vertex r.castSucc) wLo wHi tab table
  intro a b i j before barred hits
  have sane : j.val-i.val<w := by
    rcases barred with h|h <;> omega
  by_cases same : a=b
  · subst b
    have adjacent : j.val=i.val+1 := by
      rcases barred with h|h
      · omega
      exact (h.2.2.1 rfl).elim
    exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P
      (Q.vertex a.castSucc) (fun k=>apart k a.castSucc) i j adjacent.symm hits.1 hits.2)
  let d : Fin w := ⟨j.val-i.val,sane⟩
  let R := data a b d
  obtain ⟨positive,lower,upper,start,finish,injective,edges⟩ := cert a b d same barred
  let T : Path G.Adj (R.length+1) :=
    ⟨fun i=>v (R.atIndex q i.val),once.comp injective,fun t=>
      (edges t).elim (known _ _) (fun rev=>(known _ _ rev).symm)⟩
  have enter : G.Adj (P.vertex i) (T.vertex 0) := by
    change G.Adj (P.vertex i) (v (R.atIndex q 0))
    rw [start,selected,initial]
    exact hits.1.symm
  have leave : G.Adj (T.vertex (Fin.last R.length)) (P.vertex j) := by
    change G.Adj (v (R.atIndex q R.length)) (P.vertex j)
    rw [finish,selected,initial]
    exact hits.2
  have out (k : Fin (p+1)) (l : Fin (R.length+1)) : P.vertex k≠T.vertex l := outside k _
  exact absent (bridge_detour P T out i j before (by change R.length≤j.val-i.val at lower;omega)
    (by change j.val-i.val≤R.length+1 at upper;omega) enter leave)

#print axioms restrict
end Erdos556External.C18CyclePressure
