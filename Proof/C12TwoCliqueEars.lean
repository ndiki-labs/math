module
import all C12CliqueEar
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-! Christian Hissibini, private. Join two disjoint interiors through
one shared or two adjacent clique anchors, then close through a clique
with those anchors deleted. -/
namespace Erdos556External.C12TwoCliqueEars

open RamseyC12 C12CliqueEar
set_option autoImplicit false

theorem cycle_of_joined_ears {n r k l h : Nat} (G : Graph n) (f : Fin r → Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (kp : 1≤k) (lp : 1≤l) (hp : 1≤h)
    (A : Ear G f k kp) (B : Ear G f l lp)
    (apart : ∀ i j,A.interior i≠B.interior j)
    (mid : Fin h → Fin r) (midOnce : Function.Injective mid)
    (comes : mid ⟨0,by omega⟩=A.finish) (leaves : mid ⟨h-1,by omega⟩=B.start)
    (freshA : ∀ j,A.start≠mid j) (freshB : ∀ j,B.finish≠mid j)
    (different : A.start≠B.finish)
    (room : 12≤r+k+l) (small : k+h+l≤10) : ContainsC12 G := by
  classical
  let omitted : Finset (Fin r) := Finset.univ.image mid
  let keep : Finset (Fin r) := Finset.univ \ omitted
  have omittedSize : omitted.card=h := by
    rw [show omitted=Finset.univ.image mid by rfl, Finset.card_image_of_injective _ midOnce]
    simp
  have keepSize : keep.card=r-h := by
    rw [show keep=Finset.univ \ omitted by rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ omitted),omittedSize]
    simp
  have fits : h≤r := by
    have cap := Finset.card_le_card (Finset.subset_univ omitted)
    rw [omittedSize] at cap
    simpa using cap
  have fresh (a : Fin r) (outside : ∀ i,a≠mid i) : a∈keep := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hidden
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hidden
    exact outside i eq.symm
  let F : ↥keep ≃ Fin keep.card :=
    (Fintype.equivFin ↥keep).trans (finCongr (Fintype.card_coe keep))
  let first := F ⟨A.start,fresh A.start freshA⟩
  let last := F ⟨B.finish,fresh B.finish freshB⟩
  let g : Fin keep.card → Fin n := fun i => f (F.symm i).val
  have labelOnce : Function.Injective g := once.comp (Subtype.val_injective.comp F.symm.injective)
  have dense : ∀ i j,i≠j → G.adj (g i) (g j)=true := by
    intro i j ij
    exact clique _ _ (fun eq=>ij (F.symm.injective (Subtype.ext eq)))
  have anchors : first≠last := fun eq=>different (congrArg (fun v : ↥keep=>v.val) (F.injective eq))
  have firstEq : g first=f A.start := by simp [g,first]
  have lastEq : g last=f B.finish := by simp [g,last]
  let word (i : Fin (k+h+l)) : Fin n :=
    if hk : i.val<k then A.interior ⟨i.val,hk⟩
    else if hh : i.val<k+h then f (mid ⟨i.val-k,by omega⟩)
    else B.interior ⟨i.val-(k+h),by have hi:=i.isLt;omega⟩
  have left (i : Fin (k+h+l)) (hi : i.val<k) : word i=A.interior ⟨i.val,hi⟩ := dite_eq_left hi
  have centre (i : Fin (k+h+l)) (lo : k≤i.val) (hi : i.val<k+h) :
      word i=f (mid ⟨i.val-k,by omega⟩) := by unfold word;rw [dite_eq_right (by omega : ¬i.val<k),dite_eq_left hi]
  have right (i : Fin (k+h+l)) (lo : k+h≤i.val) :
      word i=B.interior ⟨i.val-(k+h),by have hi:=i.isLt;omega⟩ := by
    unfold word
    rw [dite_eq_right (by omega : ¬i.val<k),dite_eq_right (by omega : ¬i.val<k+h)]
  have pos : 1≤k+h+l := by omega
  have unique : Function.Injective word := by
    intro i j eq
    by_cases il : i.val<k
    · rw [left i il] at eq
      by_cases jl : j.val<k
      · rw [left j jl] at eq
        exact Fin.ext (congrArg (fun a : Fin k=>a.val) (A.distinct eq))
      by_cases jm : j.val<k+h
      · rw [centre j (by omega) jm] at eq
        exact (A.outside _ _ eq).elim
      rw [right j (by omega)] at eq
      exact (apart _ _ eq).elim
    by_cases im : i.val<k+h
    · rw [centre i (by omega) im] at eq
      by_cases jl : j.val<k
      · rw [left j jl] at eq
        exact (A.outside _ _ eq.symm).elim
      by_cases jm : j.val<k+h
      · rw [centre j (by omega) jm] at eq
        have same := congrArg (fun a : Fin h=>a.val) (midOnce (once eq))
        change i.val-k=j.val-k at same
        exact Fin.ext (by omega)
      rw [right j (by omega)] at eq
      exact (B.outside _ _ eq.symm).elim
    rw [right i (by omega)] at eq
    by_cases jl : j.val<k
    · rw [left j jl] at eq
      exact (apart _ _ eq.symm).elim
    by_cases jm : j.val<k+h
    · rw [centre j (by omega) jm] at eq
      exact (B.outside _ _ eq).elim
    rw [right j (by omega)] at eq
    have same := congrArg (fun a : Fin l=>a.val) (B.distinct eq)
    change i.val-(k+h)=j.val-(k+h) at same
    exact Fin.ext (by omega)
  have outside (i : Fin (k+h+l)) (j : Fin keep.card) : word i≠g j := by
    by_cases il : i.val<k
    · rw [left i il]
      exact A.outside _ _
    by_cases im : i.val<k+h
    · rw [centre i (by omega) im]
      intro eq
      have id := once eq
      have hidden : (F.symm j).val∈omitted :=
        Finset.mem_image.mpr ⟨⟨i.val-k,by omega⟩,Finset.mem_univ _,id⟩
      exact (Finset.mem_sdiff.mp (F.symm j).property).2 hidden
    rw [right i (by omega)]
    exact B.outside _ _
  have start : G.adj (g first) (word ⟨0,by omega⟩)=true := by
    rw [firstEq,left _ (show 0<k by omega)]
    exact A.enters
  have stop : G.adj (word ⟨k+h+l-1,by omega⟩) (g last)=true := by
    rw [lastEq,right _ (show k+h≤k+h+l-1 by omega)]
    have endpoint : (⟨k+h+l-1-(k+h),by omega⟩ : Fin l)=⟨l-1,by omega⟩ :=
      Fin.ext (show k+h+l-1-(k+h)=l-1 by omega)
    rw [endpoint]
    exact B.leaves
  have edges (i j : Fin (k+h+l)) (step : j.val=i.val+1) : G.adj (word i) (word j)=true := by
    by_cases insideA : j.val<k
    · rw [left i (by omega),left j insideA]
      exact A.steps _ _ step
    by_cases leaveA : i.val<k
    · rw [left i leaveA,centre j (by omega) (by omega)]
      have tail : (⟨i.val,leaveA⟩ : Fin k)=⟨k-1,by omega⟩ := Fin.ext (show i.val=k-1 by omega)
      have head : (⟨j.val-k,by omega⟩ : Fin h)=⟨0,by omega⟩ := Fin.ext (show j.val-k=0 by omega)
      rw [tail,head,comes]
      exact A.leaves
    by_cases insideMid : j.val<k+h
    · rw [centre i (by omega) (by omega),centre j (by omega) insideMid]
      apply clique
      intro eq
      have same := congrArg (fun a : Fin h=>a.val) (midOnce eq)
      change i.val-k=j.val-k at same
      omega
    by_cases leaveMid : i.val<k+h
    · rw [centre i (by omega) leaveMid,right j (by omega)]
      have tail : (⟨i.val-k,by omega⟩ : Fin h)=⟨h-1,by omega⟩ := Fin.ext (show i.val-k=h-1 by omega)
      have head : (⟨j.val-(k+h),by have hj:=j.isLt;omega⟩ : Fin l)=⟨0,by omega⟩ := Fin.ext (show j.val-(k+h)=0 by omega)
      rw [tail,head,leaves]
      exact B.enters
    rw [right i (by omega),right j (by omega)]
    apply B.steps
    change j.val-(k+h)=i.val-(k+h)+1
    omega
  let combined : Ear G g (k+h+l) pos :=
    ⟨first,last,anchors,word,unique,outside,start,edges,stop⟩
  exact cycle_of_ear G g labelOnce dense pos combined (by rw [keepSize];omega) small

private def reverseIndex {k : Nat} (i : Fin k) : Fin k :=
  ⟨k-1-i.val,by have hi:=i.isLt;omega⟩

private theorem reverseIndex_injective (k : Nat) : Function.Injective (@reverseIndex k) := by
  intro i j eq
  have same := congrArg Fin.val eq
  change k-1-i.val=k-1-j.val at same
  have hi := i.isLt
  have hj := j.isLt
  exact Fin.ext (by omega)

private def reverseEar {n r k : Nat} {G : Graph n} {f : Fin r → Fin n}
    {kp : 1≤k} (A : Ear G f k kp) : Ear G f k kp where
  start := A.finish
  finish := A.start
  different := A.different.symm
  interior := A.interior ∘ reverseIndex
  distinct := A.distinct.comp (reverseIndex_injective k)
  outside := fun i j => A.outside (reverseIndex i) j
  enters := by
    change G.adj (f A.finish) (A.interior (reverseIndex ⟨0,by omega⟩))=true
    have index : reverseIndex (⟨0,by omega⟩ : Fin k)=⟨k-1,by omega⟩ := Fin.ext (by simp [reverseIndex])
    rw [index,G.symm]
    exact A.leaves
  steps := by
    intro i j next
    change G.adj (A.interior (reverseIndex i)) (A.interior (reverseIndex j))=true
    rw [G.symm]
    apply A.steps
    have hi := i.isLt
    have hj := j.isLt
    change k-1-i.val=k-1-j.val+1
    omega
  leaves := by
    change G.adj (A.interior (reverseIndex ⟨k-1,by omega⟩)) (f A.start)=true
    have index : reverseIndex (⟨k-1,by omega⟩ : Fin k)=⟨0,by omega⟩ := Fin.ext (by simp [reverseIndex])
    rw [index,G.symm]
    exact A.enters

theorem cycle_of_distinct_end_pairs {n r k l : Nat} (G : Graph n) (f : Fin r → Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (kp : 1≤k) (lp : 1≤l)
    (A : Ear G f k kp) (B : Ear G f l lp)
    (apart : ∀ i j,A.interior i≠B.interior j)
    (distinctPairs : ¬((A.start=B.start ∧ A.finish=B.finish) ∨
      (A.start=B.finish ∧ A.finish=B.start)))
    (room : 12≤r+k+l) (short : k+l+2≤10) : ContainsC12 G := by
  have sharing (U : Ear G f k kp) (V : Ear G f l lp)
      (disjoint : ∀ i j,U.interior i≠V.interior j)
      (shared : U.finish=V.start) (other : U.start≠V.finish) : ContainsC12 G := by
    let mid : Fin 1 → Fin r := fun _=>U.finish
    apply cycle_of_joined_ears G f once clique kp lp (by decide : 1≤1) U V disjoint mid
      (by intro i j _;exact Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega))
      rfl shared (fun _=>U.different) (fun _ eq=>V.different (shared.symm.trans eq.symm))
      other room (by omega)
  by_cases ab : A.finish=B.start
  · exact sharing A B apart ab (fun eq=>distinctPairs (Or.inr ⟨eq,ab⟩))
  by_cases bb : A.finish=B.finish
  · exact sharing A (reverseEar B) (fun i j=>apart i (reverseIndex j)) bb
      (fun eq=>distinctPairs (Or.inl ⟨eq,bb⟩))
  by_cases aa : A.start=B.start
  · exact sharing (reverseEar A) B (fun i j=>apart (reverseIndex i) j) aa
      (fun eq=>distinctPairs (Or.inl ⟨aa,eq⟩))
  by_cases ba : A.start=B.finish
  · exact sharing (reverseEar A) (reverseEar B) (fun i j=>apart (reverseIndex i) (reverseIndex j)) ba ab
  let mid : Fin 2 → Fin r := fun j=>if j.val=0 then A.finish else B.start
  have midOnce : Function.Injective mid := by
    intro i j same
    have hi := i.isLt
    have hj := j.isLt
    by_cases zeroI : i.val=0 <;> by_cases zeroJ : j.val=0
    · exact Fin.ext (by omega)
    · have eq : A.finish=B.start := by simpa only [mid,ite_eq_left zeroI,ite_eq_right zeroJ] using same
      exact (ab eq).elim
    · have eq : B.start=A.finish := by simpa only [mid,ite_eq_right zeroI,ite_eq_left zeroJ] using same
      exact (ab eq.symm).elim
    exact Fin.ext (by omega)
  have freshA (j : Fin 2) : A.start≠mid j := by
    unfold mid
    split_ifs
    · exact A.different
    exact aa
  have freshB (j : Fin 2) : B.finish≠mid j := by
    unfold mid
    split_ifs
    · exact fun eq=>bb eq.symm
    exact B.different.symm
  exact cycle_of_joined_ears G f once clique kp lp (by decide : 1≤2) A B apart mid midOnce
    rfl rfl freshA freshB ba room (by omega)

theorem no_two_short_ears {n r k l : Nat} (G : Graph n) (f : Fin r → Fin n)
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (order : 8≤r) (kp : 2≤k) (lp : 2≤l)
    (A : Ear G f k (by omega)) (B : Ear G f l (by omega))
    (aShort : k+1≤12-r) (bShort : l+1≤12-r)
    (apart : ∀ i j,A.interior i≠B.interior j) :
    (A.start=B.start ∧ A.finish=B.finish) ∨ (A.start=B.finish ∧ A.finish=B.start) := by
  by_contra different
  exact avoid (cycle_of_distinct_end_pairs G f once clique (by omega) (by omega)
    A B apart different (by omega) (by omega))

#print axioms cycle_of_joined_ears
#print axioms no_two_short_ears

end Erdos556External.C12TwoCliqueEars
