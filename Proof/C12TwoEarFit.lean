module
import all C12TwoCliqueEars

/-! Christian Hissibini, private. The ordinary two-ear closure also
covers a shared anchor at the boundary of the clique budget. -/
namespace Erdos556External.C12TwoEarFit

open RamseyC12 C12CliqueEar C12TwoCliqueEars
set_option autoImplicit false

def backwards {n r k : Nat} {G : Graph n} {f : Fin r→Fin n} {kp : 1≤k}
    (A : Ear G f k kp) : Ear G f k kp where
  start := A.finish
  finish := A.start
  different := A.different.symm
  interior := A.interior ∘ Fin.rev
  distinct := A.distinct.comp Fin.rev_injective
  outside := fun i j=>A.outside i.rev j
  enters := by
    have eq : (⟨0,by omega⟩ : Fin k).rev=⟨k-1,by omega⟩ := Fin.ext (by simp [Fin.val_rev])
    change G.adj (f A.finish) (A.interior ((⟨0,by omega⟩ : Fin k).rev))=true
    rw [eq,G.symm]
    exact A.leaves
  steps := by
    intro i j next
    change G.adj (A.interior i.rev) (A.interior j.rev)=true
    rw [G.symm]
    apply A.steps
    simp only [Fin.val_rev]
    have ij:=i.isLt
    have jj:=j.isLt
    omega
  leaves := by
    have eq : (⟨k-1,by omega⟩ : Fin k).rev=⟨0,by omega⟩ := Fin.ext (by simp only [Fin.val_rev];omega)
    change G.adj (A.interior ((⟨k-1,by omega⟩ : Fin k).rev)) (f A.start)=true
    rw [eq,G.symm]
    exact A.enters


theorem cycle {n r k l : Nat} (G : Graph n) (f : Fin r→Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (kp : 1≤k) (lp : 1≤l)
    (A : Ear G f k kp) (B : Ear G f l lp)
    (apart : ∀ i j,A.interior i≠B.interior j)
    (different : ¬((A.start=B.start ∧ A.finish=B.finish) ∨
      (A.start=B.finish ∧ A.finish=B.start)))
    (room : 12≤r+k+l)
    (fit : k+l≤8 ∨ k+l≤9 ∧
      (A.start=B.start ∨ A.start=B.finish ∨ A.finish=B.start ∨ A.finish=B.finish)) :
    ContainsC12 G := by
  rcases fit with brief | ⟨sum,common⟩
  · exact cycle_of_distinct_end_pairs G f once clique kp lp A B apart different room (by omega)
  have sharing (U : Ear G f k kp) (V : Ear G f l lp)
      (disjoint : ∀ i j,U.interior i≠V.interior j)
      (sum : k+l≤9) (shared : U.finish=V.start) (other : U.start≠V.finish) : ContainsC12 G := by
    let mid : Fin 1 → Fin r := fun _=>U.finish
    apply cycle_of_joined_ears G f once clique kp lp (by decide : 1≤1) U V disjoint mid
      (by intro i j _;exact Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega))
      rfl shared (fun _=>U.different) (fun _ eq=>V.different (shared.symm.trans eq.symm))
      other room (by omega)

  rcases common with startStart | startEnd | endStart | endEnd
  · exact sharing (backwards A) B (fun i j=>apart _ _) sum startStart
      (fun eq=>different (Or.inl ⟨startStart,eq⟩))
  · exact sharing (backwards A) (backwards B) (fun i j=>apart _ _) sum startEnd
      (fun eq=>different (Or.inr ⟨startEnd,eq⟩))
  · exact sharing A B apart sum endStart (fun eq=>different (Or.inr ⟨eq,endStart⟩))
  exact sharing A (backwards B) (fun i j=>apart _ _) sum endEnd
    (fun eq=>different (Or.inl ⟨eq,endEnd⟩))

#print axioms cycle

end Erdos556External.C12TwoEarFit
