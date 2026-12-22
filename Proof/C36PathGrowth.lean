module
import all Erdos556External.PathExtension

namespace Erdos556External.C36PathGrowth
open Erdos556.OddWindows PathExtension
set_option autoImplicit false
universe u

/-- For a short path, an increase of up to four edges still lies in the
range over which an enclosing bicycle is chosen. -/
def ExtendsShort {V : Type u} {edge : V→V→Prop} {p : Nat} (P : Path edge (p+1)) : Prop :=
  ∃ d : Nat,1≤d ∧ d≤4 ∧ ∃ R : Path edge (p+d+1),
    R.vertex 0=P.vertex 0 ∧ R.vertex (Fin.last (p+d))=P.vertex (Fin.last p)

theorem of_extends {V : Type u} {edge : V→V→Prop} {p : Nat} {P : Path edge (p+1)}
    (extension : Extends P) : ExtendsShort P := by
  obtain ⟨d,lo,hi,R,first,last⟩ := extension
  exact ⟨d,lo,by omega,R,first,last⟩

/-- Replace the first three edges using a longer path whose vertices avoid the
retained tail. The replaced vertices of the original prefix may be used. -/
theorem replace_prefix {V : Type u} {edge : V→V→Prop} {p r : Nat}
    (long : 3≤p) (lower : 4≤r) (upper : r≤7)
    (P : Path edge (p+1)) (T : Path edge (r+1))
    (first : T.vertex 0=P.vertex 0)
    (last : T.vertex (Fin.last r)=P.vertex ⟨3,by omega⟩)
    (fresh : ∀ (i : Fin (p+1)),4≤i.val → ∀ j,P.vertex i≠T.vertex j) : ExtendsShort P := by
  let d := r-3
  have one : 1≤d := by dsimp [d];omega
  have four : d≤4 := by dsimp [d];omega
  let tail (j : Nat) := j+3
  have tailBound (j : Nat) (upper : j≤p-3) : tail j<p+1 := by dsimp [tail];omega
  have tailLower (j : Nat) : j+3≤tail j := le_rfl
  have tailStrict : StrictMono tail := fun _ _ h=>Nat.add_lt_add_right h _
  let vertex (i : Fin (p+d+1)) : V := if h : i.val≤r then T.vertex ⟨i.val,by omega⟩
    else P.vertex ⟨tail (i.val-r),tailBound _ (by have t:=i.isLt;dsimp [d] at t;omega)⟩
  have onT (i : Fin (p+d+1)) (h : i.val≤r) : vertex i=T.vertex ⟨i.val,by omega⟩ :=
    dite_eq_left h
  have onP (i : Fin (p+d+1)) (h : r≤i.val) :
      vertex i=P.vertex ⟨tail (i.val-r),tailBound _ (by have t:=i.isLt;dsimp [d] at t;omega)⟩ := by
    by_cases eq : i.val=r
    · have ht : i.val≤r := by omega
      rw [onT i ht]
      have atT : (⟨i.val,by omega⟩ : Fin (r+1))=⟨r,by omega⟩ := Fin.ext eq
      have atP : tail (i.val-r)=3 := by simp [tail,eq]
      exact (congrArg T.vertex atT).trans (last.trans (congrArg P.vertex (Fin.ext atP.symm)))
    exact dite_eq_right (by omega)
  have once : Function.Injective vertex := by
    intro i j equal
    by_cases a : i.val≤r <;> by_cases b : j.val≤r
    · rw [onT i a,onT j b] at equal
      exact Fin.ext (congrArg (fun k : Fin (r+1)=>k.val) (T.injective equal))
    · rw [onT i a,onP j (by omega)] at equal
      have size := tailLower (j.val-r)
      have separated : 4≤tail (j.val-r) := by omega
      exact (fresh ⟨tail (j.val-r),by have top:=j.isLt;apply tailBound;dsimp [d] at top;omega⟩
        separated ⟨i.val,by omega⟩ equal.symm).elim
    · rw [onP i (by omega),onT j b] at equal
      have size := tailLower (i.val-r)
      have separated : 4≤tail (i.val-r) := by omega
      exact (fresh ⟨tail (i.val-r),by have top:=i.isLt;apply tailBound;dsimp [d] at top;omega⟩
        separated ⟨j.val,by omega⟩ equal).elim
    · rw [onP i (by omega),onP j (by omega)] at equal
      have same := congrArg Fin.val (P.injective equal)
      change tail (i.val-r)=tail (j.val-r) at same
      have raw := tailStrict.injective same
      exact Fin.ext (by omega)
  let R : Path edge (p+d+1) := {
    vertex
    injective := once
    step := by
      intro j
      let i₀ : Fin (p+d+1) := ⟨j.val,by have h:=j.isLt;omega⟩
      let i₁ : Fin (p+d+1) := ⟨j.val+1,by have h:=j.isLt;omega⟩
      change edge (vertex i₀) (vertex i₁)
      by_cases inside : j.val<r
      · rw [onT i₀ (by dsimp [i₀];omega),onT i₁ (by dsimp [i₁];omega)]
        exact T.step ⟨j.val,by omega⟩
      rw [onP i₀ (by dsimp [i₀];omega),onP i₁ (by dsimp [i₁];omega)]
      have next : i₁.val-r=(i₀.val-r)+1 := by dsimp [i₀,i₁];omega
      have eq : tail (i₁.val-r)=tail (i₀.val-r)+1 := by simpa only [next,tail]
      have bound := i₁.isLt
      have small := tailBound (i₁.val-r) (by dsimp [d] at bound;omega)
      have move := P.step ⟨tail (i₀.val-r),by change tail (i₀.val-r)<p;omega⟩
      simpa only [←eq] using move
  }
  refine ⟨d,one,four,R,?_,?_⟩
  · change vertex ⟨0,by omega⟩=_
    rw [onT _ (by simp)]
    exact first
  change vertex ⟨p+d,by omega⟩=_
  have total : r≤p+d := by dsimp [d];omega
  rw [onP _ total]
  apply congrArg P.vertex
  apply Fin.ext
  change tail (p+d-r)=p
  dsimp [tail,d]
  omega

#print axioms replace_prefix
end Erdos556External.C36PathGrowth
