module
import all C12CliqueEar
import all C12RimSplice
import all C12CliqueExteriorPaths

/-! Christian Hissibini, private. The large-clique branch reuses the
physical ear certificate at the prescribed cycle length. -/
namespace Erdos556External.C13CliqueEar

open RamseyC12 C12CliqueEar
open C12CliqueExteriorPaths (attachments attached distinct_labels)
set_option autoImplicit false

theorem cycle_of_ear {n r k length : Nat} (G : Graph n) (f : Fin r → Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (positive : 1≤k) (ear : Ear G f k positive)
    (room : length-k≤r) (upper : k+2≤length) : G.ContainsCycle length := by
  classical
  let p := length-k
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
  let word (i : Fin length) : Fin n :=
    if h : i.val<p then f (labels ⟨i.val,Nat.lt_of_lt_of_le h room⟩)
    else ear.interior ⟨i.val-p,by have hi:=i.isLt;dsimp only [p] at *;omega⟩
  have inClique (i : Fin length) (h : i.val<p) : word i=f (labels ⟨i.val,Nat.lt_of_lt_of_le h room⟩) := dite_eq_left h
  have inEar (i : Fin length) (h : ¬i.val<p) :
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
  change j.val=(i.val+1)%length at next
  by_cases cliqueInside : i.val+1<p
  · have step : j.val=i.val+1 := by simpa [Nat.mod_eq_of_lt (by omega : i.val+1<length)] using next
    rw [inClique i (by omega),inClique j (by omega)]
    apply clique
    intro eq
    have indices := congrArg (fun t : Fin r => t.val) (labels.injective eq)
    change i.val=j.val at indices
    omega
  by_cases boundary : i.val+1=p
  · have nextVal : j.val=p := by rw [Nat.mod_eq_of_lt (by omega : i.val+1<length),boundary] at next; exact next
    rw [inClique i (by omega),inEar j (by omega)]
    have atEnd : (⟨i.val,by omega⟩ : Fin r)=last := Fin.ext (by dsimp only [last];omega)
    have atStart : (⟨j.val-p,by dsimp only [p] at *;omega⟩ : Fin k)=⟨0,by omega⟩ :=
      Fin.ext (show j.val-p=0 by omega)
    rw [atEnd,atLast,atStart]
    exact ear.enters
  rw [inEar i (by omega)]
  by_cases beforeWrap : i.val+1<length
  · have step : j.val=i.val+1 := by simpa [Nat.mod_eq_of_lt beforeWrap] using next
    rw [inEar j (by omega)]
    apply ear.steps
    change j.val-p=i.val-p+1
    omega
  have atEnd : (⟨i.val-p,by dsimp only [p] at *;omega⟩ : Fin k)=⟨k-1,by omega⟩ :=
    Fin.ext (by dsimp only [p];omega)
  have wrap : i.val+1=length := by omega
  have atStart : j.val=0 := by simpa [wrap] using next
  rw [inClique j (by dsimp only [p];omega)]
  have jFirst : (⟨j.val,by dsimp only [p] at *;omega⟩ : Fin r)=first :=
    Fin.ext atStart
  rw [atEnd,jFirst,atFirst]
  exact ear.leaves

theorem one_attachment {n : Nat} (G : Graph n) (f : Fin 12→Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (avoid : ¬G.ContainsCycle 13) (x : Fin n) (off : ∀ j,x≠f j) :
    (attachments G f x).card≤1 := by
  by_contra! h
  obtain ⟨a,b,ne,edgeA,edgeB⟩ := distinct_labels (G:=G) (f:=f) (x:=x) (z:=x) (by omega)
    (by omega : 0<(attachments G f x).card)
  let P : Ear G f 1 (by decide) :=
    ⟨a,b,ne,fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,fun _=>off,
     (G.symm _ _).trans edgeA,fun i j hs=>by
       have hi := i.isLt
       have hj := j.isLt
       omega,edgeB⟩
  exact avoid (C13CliqueEar.cycle_of_ear G f once clique (by decide) P (by decide) (by decide))

theorem ear_length {n : Nat} (G : Graph n) (f : Fin 12→Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (avoid : ¬G.ContainsCycle 13) {k : Nat} (positive : 1≤k) (ear : Ear G f k positive) :
    12≤k := by
  by_contra! small
  exact avoid (C13CliqueEar.cycle_of_ear G f once clique positive ear (by omega) (by omega))

#print axioms cycle_of_ear
#print axioms one_attachment
#print axioms ear_length
end Erdos556External.C13CliqueEar
