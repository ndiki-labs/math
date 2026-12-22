module
import all C16Splice
import all CroppedUnorderedGapBudget
namespace Erdos556External.C14Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem extra {V : Type u} {p w : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (absent : ¬ExtendsBy P (13-p)) (i j : Fin (p+1)) (gap : i.val+w=j.val)
    (mode : (p=10 ∧ w=6) ∨ (p=11 ∧ w=7))
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (z : V) (outP : ∀ a,P.vertex a≠z) (outQ : ∀ b,Q.vertex b≠z)
    (t : Fin (p+1)) (d : Nat) (position : i.val+d=t.val) (hit : G.Adj (P.vertex t) z)
    (k : Fin 9) (saw : G.Adj (Q.vertex k) z)
    (forbidden : (d=3 ∧ (k=1 ∨ k=2 ∨ k=5 ∨ k=6)) ∨ (d=4 ∧ (k=2 ∨ k=3 ∨ k=6 ∨ k=7))) : False := by
  rcases forbidden with ⟨d3,l|l|l|l⟩|⟨d4,l|l|l|l⟩ <;> subst k
  · let R : Path G.Adj (2+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,Q.vertex 1,z]
      ⟨by simp [Q.injective.eq_iff,outQ],.cons (show G.Adj (Q.vertex 0) (Q.vertex 1) from Q.step 0) (.cons saw (.single _))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 3) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact apart a 0
      · exact apart a 1
      · exact outP a
    exact absent (C16Splice.insert G P R off i t (by omega) (by omega) (by omega) enter hit.symm)
  · let R : Path G.Adj (3+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,Q.vertex 1,Q.vertex 2,z]
      ⟨by simp [Q.injective.eq_iff,outQ],.cons (show G.Adj (Q.vertex 0) (Q.vertex 1) from Q.step 0) (.cons (show G.Adj (Q.vertex 1) (Q.vertex 2) from Q.step 1) (.cons saw (.single _)))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 4) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact apart a 0
      · exact apart a 1
      · exact apart a 2
      · exact outP a
    exact absent (C16Splice.insert G P R off i t (by omega) (by omega) (by omega) enter hit.symm)
  · let R : Path G.Adj (4+1) := Erdos556.IndexedPaths.ofList
      [z,Q.vertex 5,Q.vertex 6,Q.vertex 7,Q.vertex 8]
      ⟨by simp [Q.injective.eq_iff,Ne.symm (outQ 5),Ne.symm (outQ 6),Ne.symm (outQ 7),Ne.symm (outQ 8)],.cons saw.symm (.cons (show G.Adj (Q.vertex 5) (Q.vertex 6) from Q.step 5) (.cons (show G.Adj (Q.vertex 6) (Q.vertex 7) from Q.step 6) (.cons (show G.Adj (Q.vertex 7) (Q.vertex 8) from Q.step 7) (.single _))))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 5) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact outP a
      · exact apart a 5
      · exact apart a 6
      · exact apart a 7
      · exact apart a 8
    exact absent (C16Splice.insert G P R off t j (by omega) (by omega) (by omega) hit leave)
  · let R : Path G.Adj (3+1) := Erdos556.IndexedPaths.ofList
      [z,Q.vertex 6,Q.vertex 7,Q.vertex 8]
      ⟨by simp [Q.injective.eq_iff,Ne.symm (outQ 6),Ne.symm (outQ 7),Ne.symm (outQ 8)],.cons saw.symm (.cons (show G.Adj (Q.vertex 6) (Q.vertex 7) from Q.step 6) (.cons (show G.Adj (Q.vertex 7) (Q.vertex 8) from Q.step 7) (.single _)))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 4) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact outP a
      · exact apart a 6
      · exact apart a 7
      · exact apart a 8
    exact absent (C16Splice.insert G P R off t j (by omega) (by omega) (by omega) hit leave)
  · let R : Path G.Adj (3+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,Q.vertex 1,Q.vertex 2,z]
      ⟨by simp [Q.injective.eq_iff,outQ],.cons (show G.Adj (Q.vertex 0) (Q.vertex 1) from Q.step 0) (.cons (show G.Adj (Q.vertex 1) (Q.vertex 2) from Q.step 1) (.cons saw (.single _)))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 4) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact apart a 0
      · exact apart a 1
      · exact apart a 2
      · exact outP a
    exact absent (C16Splice.insert G P R off i t (by omega) (by omega) (by omega) enter hit.symm)
  · let R : Path G.Adj (4+1) := Erdos556.IndexedPaths.ofList
      [Q.vertex 0,Q.vertex 1,Q.vertex 2,Q.vertex 3,z]
      ⟨by simp [Q.injective.eq_iff,outQ],.cons (show G.Adj (Q.vertex 0) (Q.vertex 1) from Q.step 0) (.cons (show G.Adj (Q.vertex 1) (Q.vertex 2) from Q.step 1) (.cons (show G.Adj (Q.vertex 2) (Q.vertex 3) from Q.step 2) (.cons saw (.single _))))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 5) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact apart a 0
      · exact apart a 1
      · exact apart a 2
      · exact apart a 3
      · exact outP a
    exact absent (C16Splice.insert G P R off i t (by omega) (by omega) (by omega) enter hit.symm)
  · let R : Path G.Adj (3+1) := Erdos556.IndexedPaths.ofList
      [z,Q.vertex 6,Q.vertex 7,Q.vertex 8]
      ⟨by simp [Q.injective.eq_iff,Ne.symm (outQ 6),Ne.symm (outQ 7),Ne.symm (outQ 8)],.cons saw.symm (.cons (show G.Adj (Q.vertex 6) (Q.vertex 7) from Q.step 6) (.cons (show G.Adj (Q.vertex 7) (Q.vertex 8) from Q.step 7) (.single _)))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 4) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact outP a
      · exact apart a 6
      · exact apart a 7
      · exact apart a 8
    exact absent (C16Splice.insert G P R off t j (by omega) (by omega) (by omega) hit leave)
  · let R : Path G.Adj (2+1) := Erdos556.IndexedPaths.ofList
      [z,Q.vertex 7,Q.vertex 8]
      ⟨by simp [Q.injective.eq_iff,Ne.symm (outQ 7),Ne.symm (outQ 8)],.cons saw.symm (.cons (show G.Adj (Q.vertex 7) (Q.vertex 8) from Q.step 7) (.single _))⟩ rfl
    have off (a : Fin (p+1)) (b : Fin 3) : P.vertex a≠R.vertex b := by
      fin_cases b
      · exact outP a
      · exact apart a 7
      · exact apart a 8
    exact absent (C16Splice.insert G P R off t j (by omega) (by omega) (by omega) hit leave)

theorem distinct_extra {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬ExtendsBy P (13-p)) (short : p≤12)
    (z : V) (outP : ∀ a,P.vertex a≠z)
    (i j : Fin (p+1)) (gap : i.val+1=j.val)
    (first : G.Adj (P.vertex i) z) (second : G.Adj (P.vertex j) z) : False := by
  let R : Path G.Adj (0+1) := Erdos556.IndexedPaths.ofList [z] ⟨by simp,.single _⟩ rfl
  have off (a : Fin (p+1)) (b : Fin 1) : P.vertex a≠R.vertex b := by
    fin_cases b
    exact outP a
  exact absent (C16Splice.insert G P R off i j (by omega) (by omega) (by omega) first second.symm)

#print axioms extra
#print axioms distinct_extra
end Erdos556External.C14Eight
