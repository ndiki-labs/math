module
import all RamseyC12.Cuts
import Mathlib.Logic.Equiv.Basic

/-! Christian Hissibini, private. A simple ear, together with an
endpoint-prescribed path in the clique, produces the exact forbidden cycle.
This is the one-ear exclusion in the frozen C12 proof. -/
namespace Erdos556External.C12CliqueEar

open RamseyC12
set_option autoImplicit false

/-- An ear is recorded by its ordered interior. Its two clique endpoints
and the two boundary edges are part of the certificate. -/
structure Ear {n r : Nat} (G : Graph n) (clique : Fin r → Fin n) (k : Nat) (positive : 1≤k) where
  start : Fin r
  finish : Fin r
  different : start≠finish
  interior : Fin k → Fin n
  distinct : Function.Injective interior
  outside : ∀ i j,interior i≠clique j
  enters : G.adj (clique start) (interior ⟨0,by omega⟩)=true
  steps : ∀ i j : Fin k,j.val=i.val+1 → G.adj (interior i) (interior j)=true
  leaves : G.adj (interior ⟨k-1,by omega⟩) (clique finish)=true

theorem cycle_of_ear {n r k : Nat} (G : Graph n) (f : Fin r → Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (positive : 1≤k) (ear : Ear G f k positive)
    (room : 12-k≤r) (upper : k≤10) : ContainsC12 G := by
  classical
  let p := 12-k
  have size : 2≤p := by dsimp only [p];omega
  let first : Fin r := ⟨0,by omega⟩
  let last : Fin r := ⟨p-1,by omega⟩
  have different : last≠first := by
    intro eq
    have h := congrArg Fin.val eq
    change p-1=0 at h
    dsimp only [p] at h
    omega
  let e := Equiv.swap first ear.finish
  have starts : e first=ear.finish := Equiv.swap_apply_left _ _
  have fresh : e last≠ear.finish := fun eq => different (e.injective (eq.trans starts.symm))
  let labels := e.trans (Equiv.swap (e last) ear.start)
  have atFirst : labels first=ear.finish := by
    change Equiv.swap (e last) ear.start (e first)=ear.finish
    rw [starts,Equiv.swap_apply_of_ne_of_ne fresh.symm ear.different.symm]
  have atLast : labels last=ear.start := Equiv.swap_apply_left _ _
  let word (i : Fin 12) : Fin n :=
    if h : i.val<p then f (labels ⟨i.val,Nat.lt_of_lt_of_le h room⟩)
    else ear.interior ⟨i.val-p,by have hi:=i.isLt;dsimp only [p] at *;omega⟩
  have inClique (i : Fin 12) (h : i.val<p) : word i=f (labels ⟨i.val,Nat.lt_of_lt_of_le h room⟩) := dite_eq_left h
  have inEar (i : Fin 12) (h : ¬i.val<p) :
      word i=ear.interior ⟨i.val-p,by have hi:=i.isLt;dsimp only [p] at *;omega⟩ := dite_eq_right h
  refine ⟨word,?_,?_⟩
  · intro i j same
    by_cases hi : i.val<p <;> by_cases hj : j.val<p
    · rw [inClique i hi,inClique j hj] at same
      have eq := labels.injective (once same)
      exact Fin.ext (congrArg (fun v : Fin r => v.val) eq)
    · rw [inClique i hi,inEar j hj] at same
      exact False.elim (ear.outside _ _ same.symm)
    · rw [inEar i hi,inClique j hj] at same
      exact False.elim (ear.outside _ _ same)
    rw [inEar i hi,inEar j hj] at same
    have eq := congrArg (fun t : Fin k => t.val) (ear.distinct same)
    apply Fin.ext
    change i.val-p=j.val-p at eq
    omega
  intro i j next
  have iBound := i.isLt
  have jBound := j.isLt
  by_cases cliqueInside : i.val+1<p
  · have step : j.val=i.val+1 := by dsimp only [p] at *;omega
    rw [inClique i (by omega),inClique j (by omega)]
    apply clique
    intro eq
    have indices := congrArg (fun t : Fin r => t.val) (labels.injective eq)
    change i.val=j.val at indices
    omega
  by_cases boundary : i.val+1=p
  · have nextVal : j.val=p := by dsimp only [p] at *;omega
    rw [inClique i (by omega),inEar j (by omega)]
    have atEnd : (⟨i.val,by omega⟩ : Fin r)=last := Fin.ext (by dsimp only [last];omega)
    have atStart : (⟨j.val-p,by dsimp only [p] at *;omega⟩ : Fin k)=⟨0,by omega⟩ :=
      Fin.ext (show j.val-p=0 by omega)
    rw [atEnd,atLast,atStart]
    exact ear.enters
  rw [inEar i (by omega)]
  by_cases beforeWrap : i.val<11
  · have step : j.val=i.val+1 := by omega
    rw [inEar j (by omega)]
    apply ear.steps
    change j.val-p=i.val-p+1
    omega
  have atEnd : (⟨i.val-p,by dsimp only [p] at *;omega⟩ : Fin k)=⟨k-1,by omega⟩ :=
    Fin.ext (by dsimp only [p];omega)
  have atStart : j.val=0 := by omega
  rw [inClique j (by dsimp only [p];omega)]
  have jFirst : (⟨j.val,by dsimp only [p] at *;omega⟩ : Fin r)=first :=
    Fin.ext atStart
  rw [atEnd,jFirst,atFirst]
  exact ear.leaves

/-- A clique of order r in a C12-free graph has no exterior ear of
length between 13-r and 11, inclusive. -/
theorem no_long_ear {n r k : Nat} (G : Graph n) (f : Fin r → Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (positive : 1≤k) (ear : Ear G f k positive)
    (lower : 13≤r+(k+1)) (upper : k+1≤11) : False :=
  avoid (cycle_of_ear G f once clique positive ear (by omega) (by omega))

#print axioms no_long_ear

end Erdos556External.C12CliqueEar
