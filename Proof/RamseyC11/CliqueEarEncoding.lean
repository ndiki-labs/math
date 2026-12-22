module
import all RamseyC11.FiveClique.Part02

namespace RamseyC11.CliqueProfiles

open RamseyC9 K6EarCores

/-- The row of a clique vertex records its neighbours along the prescribed
spine. Additional exterior vertices do not enter the ordering. -/
def earRow (q e spine : Nat) (code : Nat) (i : Fin q) : Nat :=
  bitWord e (fun j => decide (j.val<spine) && packedGraph code (i.castAdd e) (Fin.natAdd q j))

def earRowsOrdered (q e spine : Nat) (code : Nat) : Prop :=
  ∀ i j : Fin q, i.val<j.val → earRow q e spine code i≤earRow q e spine code j

def earEndsPresent {q e : Nat} (code : Nat) (a b : Fin e) : Bool :=
  (List.finRange q).any (fun i => (List.finRange q).any (fun j =>
    decide (i≠j) && packedGraph code (i.castAdd e) (Fin.natAdd q a) &&
      packedGraph code (j.castAdd e) (Fin.natAdd q b)))

theorem earRow_mono {q e spine lo hi : Nat} (inc : packedSubset lo hi) (i : Fin q) :
    earRow q e spine lo i ≤ earRow q e spine hi i := by
  apply subset_le
  apply subset_bits.mpr
  intro k yes
  by_cases h : k<e
  · let j : Fin e := ⟨k,h⟩
    have test (x : Nat) : (earRow q e spine x i).testBit k =
        (decide (j.val<spine) && packedGraph x (i.castAdd e) (Fin.natAdd q j)) := bitWord_bit _ j
    rw [test] at yes ⊢
    obtain ⟨near,edge⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨near,packedGraph_mono inc edge⟩
  · have bound : earRow q e spine lo i < 2^e := bitWord_lt _
    have exp : 2^e ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound exp)] at yes
    contradiction

theorem earEndsPresent_mono {q e lo hi : Nat} {a b : Fin e}
    (inc : packedSubset lo hi) (yes : earEndsPresent (q:=q) lo a b=true) :
    earEndsPresent (q:=q) hi a b=true := by
  obtain ⟨i,hiI,row⟩ := List.any_eq_true.mp yes
  obtain ⟨j,hiJ,test⟩ := List.any_eq_true.mp row
  obtain ⟨⟨ne,first⟩,last⟩ := Bool.and_eq_true_iff.mp test |>.imp Bool.and_eq_true_iff.mp id
  exact List.any_eq_true.mpr ⟨i,hiI,List.any_eq_true.mpr
    ⟨j,hiJ,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ne,packedGraph_mono inc first⟩,packedGraph_mono inc last⟩⟩⟩

structure CliqueEarEncoding {G : Graph n} {q e : Nat} (c : Fin q→Fin n)
    (ext : Fin e→Fin n) (spine : Nat) where
  label : Fin (q+e)→Fin n
  frame : AttachmentFrame label
  core : Nat
  bounded : core<2^(maskPairs (q+e)).length
  correct : ∀ i j, packedGraph core i j=true ↔ G.Adj (label i) (label j)
  perm : Fin q→Fin q
  permInj : Function.Injective perm
  permOnto : ∀ i, ∃ j, perm j=i
  left : ∀ i, label (i.castAdd e)=c (perm i)
  right : ∀ j, label (Fin.natAdd q j)=ext j
  sorted : earRowsOrdered q e spine core

theorem encode_clique_ear {G : Graph n} {q e : Nat} {c : Fin q→Fin n}
    (A : AttachmentFrame c) (ext : Fin e→Fin n) (extInj : Function.Injective ext)
    (extOut : ∀ j, ext j∈A.out) (spine : Nat)
    (slots : ∀ i j : Fin (q+e), i.val<j.val → (maskPairs (q+e))[pairBit i j]? = some (i,j)) :
    Nonempty (CliqueEarEncoding (G:=G) c ext spine) := by
  classical
  let row (i : Fin q) := bitWord e (fun j => decide (j.val<spine) && decide (G.Adj (c i) (ext j)))
  let le (i j : Fin q) := decide (row i≤row j)
  let sorted := (List.finRange q).mergeSort le
  have perm := List.mergeSort_perm (List.finRange q) le
  have len : sorted.length=q := perm.length_eq.trans List.length_finRange
  have nd : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange q)
  let idx (i : Fin q) := inList sorted (i.cast len.symm)
  have injIdx : Function.Injective idx := fun i j eq =>
    Fin.ext (congrArg (fun t : Fin sorted.length => t.val) (inList_injective _ nd eq))
  let f : Fin (q+e) → Fin n := glueLabels (c ∘ idx) ext
  have inject : Function.Injective f := by
    intro i j same
    change Fin (q+e) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
    · exact congrArg _ (injIdx (A.injective same))
    · exact (A.fresh _ (extOut _) _ same.symm).elim
    · exact (A.fresh _ (extOut _) _ same).elim
    · exact congrArg _ (extInj same)
  obtain ⟨F⟩ := exists_attachmentFrame f inject
  let edge (i j : Fin (q+e)) := decide (G.Adj (f i) (f j))
  let code := graphWord (q+e) edge
  have encode (i j : Fin (q+e)) : packedGraph code i j=edge i j :=
    graphWord_correct edge (fun _ _ => Bool.eq_iff_iff.mpr
      ⟨fun e => decide_eq_true (G.symmetric (of_decide_eq_true e)),
        fun e => decide_eq_true (G.symmetric (of_decide_eq_true e))⟩)
      (fun i => decide_eq_false (G.loopless _)) slots i j
  have correct (i j : Fin (q+e)) : packedGraph code i j=true ↔ G.Adj (f i) (f j) := by
    rw [encode]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  have sortedAt : sorted.Pairwise (fun i j => row i≤row j) := by
    simpa [le] using
      (List.pairwise_mergeSort (le:=le)
        (by intro i j k a b; simpa [le] using Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b))
        (by intro i j; rcases Nat.le_total (row i) (row j) with h|h <;> simp [le,h])
        (List.finRange q))
  have rowEq (i : Fin q) : earRow q e spine code i = row (idx i) := by
    unfold earRow row
    congr 1
    funext j
    rw [encode]
    simp only [edge,f,glueLabels,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
  have ordered : earRowsOrdered q e spine code := by
    intro i j lo
    rw [rowEq,rowEq]
    exact List.pairwise_iff_getElem.mp sortedAt i.val j.val (by simp [len]) (by simp [len]) lo
  have onto (i : Fin q) : ∃ j, idx j=i := by
    obtain ⟨k,within,heq⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨k,len ▸ within⟩,heq⟩
  exact ⟨⟨f,F,code,bitWord_lt _,correct,idx,injIdx,onto,
    fun _ => by simp only [f,glueLabels,Fin.addCases_left,Function.comp_apply],
    fun _ => by simp only [f,glueLabels,Fin.addCases_right],ordered⟩⟩

theorem CliqueEarEncoding.clique {G : Graph n} {c : Fin q→Fin n} {ext : Fin e→Fin n}
    {spine : Nat} (E : CliqueEarEncoding (G:=G) c ext spine)
    (complete : ∀ i j, i≠j → G.Adj (c i) (c j)) {i j : Fin q} (different : i≠j) :
    packedGraph E.core (i.castAdd e) (j.castAdd e)=true := by
  apply (E.correct _ _).mpr
  rw [E.left,E.left]
  exact complete _ _ (fun e => different (E.permInj e))

theorem CliqueEarEncoding.ends {G : Graph n} {c : Fin q→Fin n} {ext : Fin e→Fin n}
    {spine : Nat} (E : CliqueEarEncoding (G:=G) c ext spine) {a b : Fin e}
    {x y : Fin q} (different : x≠y) (left : G.Adj (ext a) (c x)) (right : G.Adj (ext b) (c y)) :
    earEndsPresent (q:=q) E.core a b=true := by
  obtain ⟨i,ei⟩ := E.permOnto x
  obtain ⟨j,ej⟩ := E.permOnto y
  have ne : i≠j := fun e => different (ei.symm.trans ((congrArg E.perm e).trans ej))
  have ea : packedGraph E.core (i.castAdd e) (Fin.natAdd q a)=true := by
    apply (E.correct _ _).mpr
    rw [E.left,E.right,ei]
    exact G.symmetric left
  have eb : packedGraph E.core (j.castAdd e) (Fin.natAdd q b)=true := by
    apply (E.correct _ _).mpr
    rw [E.left,E.right,ej]
    exact G.symmetric right
  exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,List.any_eq_true.mpr
    ⟨j,List.mem_finRange _,by simp [ne,ea,eb]⟩⟩

/-- The positive labels of a packed word form a clique when every
distinct selected pair is joined in the lower graph. -/
def recordedClique (m k lo mask : Nat) : Bool :=
  let labels := (List.finRange m).filter (fun i => mask.testBit i.val)
  decide (labels.length=k) &&
    labels.all (fun i => labels.all (fun j => (i==j) || packedGraph lo i j))

theorem recordedClique_sound {G : Graph n} {f : Fin m→Fin n} (F : AttachmentFrame f)
    {k lo mask : Nat} (record : recordedClique m k lo mask=true)
    (keep : ∀ i j, packedGraph lo i j=true → G.Adj (f i) (f j)) : G.ContainsClique k := by
  let labels := (List.finRange m).filter (fun i => mask.testBit i.val)
  obtain ⟨len,pairs⟩ := Bool.and_eq_true_iff.mp record
  have size : labels.length=k := of_decide_eq_true len
  have nd : labels.Nodup := (List.nodup_finRange m).filter _
  let id (i : Fin k) := inList labels (i.cast size.symm)
  have inject : Function.Injective id := fun i j eq =>
    Fin.ext (congrArg (fun p : Fin labels.length => p.val) (inList_injective _ nd eq))
  refine ⟨f ∘ id,fun _ _ eq => inject (F.injective eq),fun i j ne => ?_⟩
  have hi : id i∈labels := inList_mem _ _
  have hj : id j∈labels := inList_mem _ _
  have test := List.all_eq_true.mp (List.all_eq_true.mp pairs _ hi) _ hj
  exact keep _ _ ((Bool.or_eq_true_iff.mp test).resolve_left (fun eq => ne (inject (eq_of_beq eq))))

end RamseyC11.CliqueProfiles
