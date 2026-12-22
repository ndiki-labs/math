module
import all C5SevenRimProfiles

/-! Christian Hissibini, private. Count allowable exterior edges by
splitting the attachment types with one or two actual rim masks. -/
namespace Erdos556External.C5SevenRimMaskCertificate

open C5SevenRimProfiles
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

structure Entry where
  tag : Nat
  weight : Nat
  count : Nat

def entries (tags weights counts : List Nat) : List Entry :=
  (tags.zip (weights.zip counts)).map (fun p=>⟨p.1,p.2.1,p.2.2⟩)

private def filtered (rows : List Entry) (p : Nat→Bool) : List Entry :=
  rows.filter (fun e=>p e.tag)

private def measure (rows : List Entry) (p : Nat→Bool) : Nat :=
  ((filtered rows p).map Entry.count).sum

private def value (rows : List Entry) (p : Nat→Bool) : Nat :=
  ((filtered rows p).map (fun x=>x.weight*x.count)).sum

private def peak (tags weights : List Nat) (p : Nat→Bool) : Nat :=
  maximum (((tags.zip weights).filter (fun x=>p x.1)).map Prod.snd)

private def avoids (m x : Nat) : Bool := (m &&& x)==0

private theorem profile_values (tags weights counts : List Nat)
    (hw : weights.length=counts.length) (ht : tags.length=weights.length) (p : Nat→Bool) :
    ((entries tags weights counts).map Entry.count).sum=counts.sum ∧
    ((entries tags weights counts).map (fun e=>e.weight*e.count)).sum=weighted weights counts ∧
    measure (entries tags weights counts) p=(((tags.zip counts).filter (fun e=>p e.1)).map Prod.snd).sum ∧
    ((filtered (entries tags weights counts) p).map Entry.weight)=
      (((tags.zip weights).filter (fun e=>p e.1)).map Prod.snd) := by
  induction tags generalizing weights counts with
  | nil =>
    have w : weights=[] := List.length_eq_zero_iff.mp ht.symm
    subst weights
    have c : counts=[] := List.length_eq_zero_iff.mp hw.symm
    subst counts
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons t ts ih =>
    cases weights with
    | nil => simp at ht
    | cons w ws =>
      cases counts with
      | nil => simp at hw
      | cons c cs =>
        obtain ⟨sumC,money,marked,markedW⟩ := ih ws cs (Nat.succ.inj hw) (Nat.succ.inj ht)
        simp [entries,weighted,Function.comp_def] at money sumC
        simp [entries,filtered,measure,Function.comp_def] at marked markedW
        cases yes : p t <;>
          simp [entries,filtered,measure,weighted,Function.comp_def,yes,sumC,money,marked,markedW]

private theorem value_bound (rows : List Entry) :
    (rows.map (fun x=>x.weight*x.count)).sum ≤
      maximum (rows.map Entry.weight)*(rows.map Entry.count).sum := by
  induction rows with
  | nil => simp [maximum]
  | cons x xs ih =>
    change x.weight*x.count + (xs.map (fun x=>x.weight*x.count)).sum ≤
      max x.weight (maximum (xs.map Entry.weight))*(x.count+(xs.map Entry.count).sum)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      (Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))

private theorem split (rows : List Entry) (p : Nat→Bool) (f : Entry→Nat) :
    (rows.map f).sum =
      ((filtered rows p).map f).sum+((filtered rows (fun t=>!p t)).map f).sum := by
  induction rows with
  | nil => simp [filtered]
  | cons x xs ih =>
    cases eq : p x.tag <;>
      simp [filtered,eq] at ih ⊢ <;> omega

private theorem price (A B : List Nat) (hA : A.length=15) (hB : B.length=15) (p : Nat→Bool) :
    value (entries labels (allWeights A) B) p ≤
      peak labels (allWeights A) p * measure (entries labels (allWeights A) B) p := by
  have widths : (allWeights A).length=B.length := by simp [allWeights,labels,hB]
  have tags : labels.length=(allWeights A).length := by simp [allWeights]
  have data := profile_values labels (allWeights A) B widths tags p
  have bound := value_bound (filtered (entries labels (allWeights A) B) p)
  change value (entries labels (allWeights A) B) p≤
    maximum ((filtered (entries labels (allWeights A) B) p).map Entry.weight)*
      measure (entries labels (allWeights A) B) p at bound
  rw [data.2.2.2] at bound
  exact bound

private theorem small (B : List Nat) (m : Nat) (eligible : m∈masks)
    (absent : matchOnShore B≠true) : pop m+harmless m B≤8 := by
  have failed : checkedMask m B≠true :=
    fun yes=>absent (List.any_eq_true.mpr ⟨m,eligible,yes⟩)
  have bound : ¬9≤pop m+harmless m B+pop (representatives m B) :=
    fun enough=>failed (decide_eq_true enough)
  omega

def one (weights : List Nat) (count cost m : Nat) : Bool :=
  decide (m∈masks) &&
  (List.range (count+1)).all (fun a=>
    decide (8<pop m+a) ||
    decide (cost+peak labels weights (avoids m)*a+
      peak labels weights (fun t=>!avoids m t)*(count-a)<39))

private def cat (m l : Nat) (x : Nat) : Nat :=
  (if avoids m x then 0 else 1)+(if avoids l x then 0 else 2)

private def inCat (m l j t : Nat) : Bool := cat m l t==j

def two (weights : List Nat) (count cost m l : Nat) : Bool :=
  decide (m∈masks) && decide (l∈masks) &&
  let w₀ := peak labels weights (inCat m l 0)
  let w₁ := peak labels weights (inCat m l 1)
  let w₂ := peak labels weights (inCat m l 2)
  let w₃ := peak labels weights (inCat m l 3)
  (List.range (count+1)).all (fun a=>
    (List.range (count-a+1)).all (fun b=>
      (List.range (count-a-b+1)).all (fun c=>
        decide (8<pop m+a+c) || decide (8<pop l+a+b) ||
          decide (cost+w₀*a+w₁*b+w₂*c+w₃*(count-a-b-c)<39))))

theorem one_sound (A B : List Nat) (hA : A.length=15) (hB : B.length=15)
    (n m : Nat) (mass : B.sum=n)
    (verified : one (allWeights A) n (contacts A) m=true)
    (raw : 39≤contacts A+weighted (allWeights A) B) : matchOnShore B=true := by
  apply Classical.byContradiction
  intro absent
  let rows := entries labels (allWeights A) B
  let a := measure rows (avoids m)
  let b := measure rows (fun t=>!avoids m t)
  have widths : (allWeights A).length=B.length := by simp [allWeights,labels,hB]
  have tags : labels.length=(allWeights A).length := by simp [allWeights]
  have measured := profile_values labels (allWeights A) B widths tags (avoids m)
  have massSplit : B.sum=a+b := (measured.1.symm.trans (split rows (avoids m) Entry.count))
  have paySplit : weighted (allWeights A) B=value rows (avoids m)+value rows (fun t=>!avoids m t) :=
    measured.2.1.symm.trans (split rows (avoids m) (fun e=>e.weight*e.count))
  have isBare : a=harmless m B := measured.2.2.1
  obtain ⟨mm,all⟩ := Bool.and_eq_true_iff.mp verified
  have tight := small B m (of_decide_eq_true mm) absent
  have chosen := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp chosen with bad | cap
  · have bad' := of_decide_eq_true bad
    omega
  have cap' := of_decide_eq_true cap
  have first := price A B hA hB (avoids m)
  have last := price A B hA hB (fun t=>!avoids m t)
  change value rows (avoids m)≤peak labels (allWeights A) (avoids m)*a at first
  change value rows (fun t=>!avoids m t)≤peak labels (allWeights A) (fun t=>!avoids m t)*b at last
  have bEq : b=n-a := by omega
  rw [bEq] at last
  omega

private theorem quadrants (rows : List Entry) (m l : Nat) (f : Entry→Nat) :
    (rows.map f).sum =
      ((filtered rows (inCat m l 0)).map f).sum+
      ((filtered rows (inCat m l 1)).map f).sum+
      ((filtered rows (inCat m l 2)).map f).sum+
      ((filtered rows (inCat m l 3)).map f).sum ∧
    ((filtered rows (avoids m)).map f).sum =
      ((filtered rows (inCat m l 0)).map f).sum+((filtered rows (inCat m l 2)).map f).sum ∧
    ((filtered rows (avoids l)).map f).sum =
      ((filtered rows (inCat m l 0)).map f).sum+((filtered rows (inCat m l 1)).map f).sum := by
  induction rows with
  | nil => simp [filtered]
  | cons x xs ih =>
    obtain ⟨all,ac,ab⟩ := ih
    unfold filtered at all ac ab
    cases h₁ : avoids m x.tag <;> cases h₂ : avoids l x.tag <;>
      simp only [filtered,List.filter_cons,List.map_cons,List.sum_cons,h₁,h₂,inCat,cat,
        Bool.false_eq_true,ite_false,ite_true,Nat.reduceAdd,Nat.reduceBEq] at * <;> omega

theorem two_sound (A B : List Nat) (hA : A.length=15) (hB : B.length=15)
    (n m l : Nat) (mass : B.sum=n)
    (verified : two (allWeights A) n (contacts A) m l=true)
    (raw : 39≤contacts A+weighted (allWeights A) B) : matchOnShore B=true := by
  apply Classical.byContradiction
  intro absent
  let rows := entries labels (allWeights A) B
  let a := measure rows (inCat m l 0)
  let b := measure rows (inCat m l 1)
  let c := measure rows (inCat m l 2)
  let d := measure rows (inCat m l 3)
  have widths : (allWeights A).length=B.length := by simp [allWeights,labels,hB]
  have tags : labels.length=(allWeights A).length := by simp [allWeights]
  have markedM := profile_values labels (allWeights A) B widths tags (avoids m)
  have markedL := profile_values labels (allWeights A) B widths tags (avoids l)
  obtain ⟨measureAll,measureM,measureL⟩ := quadrants rows m l Entry.count
  obtain ⟨fullPrice,_,_⟩ := quadrants rows m l (fun e=>e.weight*e.count)
  have massSplit : B.sum=a+b+c+d := markedM.1.symm.trans measureAll
  have bareM : harmless m B=a+c := markedM.2.2.1.symm.trans measureM
  have bareL : harmless l B=a+b := markedL.2.2.1.symm.trans measureL
  have paySplit : weighted (allWeights A) B =
      value rows (inCat m l 0)+value rows (inCat m l 1)+
      value rows (inCat m l 2)+value rows (inCat m l 3) := markedM.2.1.symm.trans fullPrice
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨mm,lm⟩ := Bool.and_eq_true_iff.mp both
  have cutM := small B m (of_decide_eq_true mm) absent
  have cutL := small B l (of_decide_eq_true lm) absent
  have aOK : a∈List.range (n+1) := List.mem_range.mpr (by omega)
  have bOK : b∈List.range (n-a+1) := List.mem_range.mpr (by omega)
  have cOK : c∈List.range (n-a-b+1) := List.mem_range.mpr (by omega)
  have saved := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all a aOK) b bOK) c cOK
  rcases Bool.or_eq_true_iff.mp saved with rejected | final
  · rcases Bool.or_eq_true_iff.mp rejected with tooM | tooL
    · have impossible := of_decide_eq_true tooM
      omega
    have impossible := of_decide_eq_true tooL
    omega
  have first := price A B hA hB (inCat m l 0)
  have second := price A B hA hB (inCat m l 1)
  have third := price A B hA hB (inCat m l 2)
  have last := price A B hA hB (inCat m l 3)
  change value rows (inCat m l 0)≤peak labels (allWeights A) (inCat m l 0)*a at first
  change value rows (inCat m l 1)≤peak labels (allWeights A) (inCat m l 1)*b at second
  change value rows (inCat m l 2)≤peak labels (allWeights A) (inCat m l 2)*c at third
  change value rows (inCat m l 3)≤peak labels (allWeights A) (inCat m l 3)*d at last
  have dEq : d=n-a-b-c := by omega
  rw [dEq] at last
  have close := of_decide_eq_true final
  omega

#print axioms one_sound
#print axioms two_sound

end Erdos556External.C5SevenRimMaskCertificate
