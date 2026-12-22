module
import all Odd33TaggedAccounting
import all Odd35LowPhysical
import all C32Q3BareKeep

namespace Erdos556External.C14FourCount2
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute Odd35LowData Odd29ContactRoutes
open scoped Classical BigOperators
set_option autoImplicit false
universe u
structure Rule where
  need : Edges 7
  row : Fin 5 → Fin 7
  witnesses : List ((Fin 7×Fin 7)×List (Option (Fin 7)))
  exclusions : List ((Fin 7×Fin 7)×List (Fin 7))

def allowed (W : Rule) (i j : Fin 7) := adjacency W.need i j
def counted (W : Rule) (i j : Fin 7) : Bool :=
  decide (i≠j) && !(W.exclusions.any fun a=>sameEdge i j a.1.1 a.1.2)
def gain (W : Rule) (x y : Fin 7) : Option (Fin 7)→Option (Fin 7)→Prop
  | some i,some j => adjacency W.need i j
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance (W : Rule) (x y : Fin 7) (i j : Option (Fin 7)) : Decidable (gain W x y i j) := by
  cases i <;> cases j <;> unfold gain <;> infer_instance

def Rule.openAt (W : Rule) (i j : Fin 7) : List (Option (Fin 7)) :=
  (W.witnesses.find? (fun e=>sameEdge i j e.1.1 e.1.2)).elim [] Prod.snd

def coreCharge (W : Rule) :=
  ∑ i : Fin 5,Fintype.card {j : Fin 5 // counted W (W.row i) (Fin.castAdd 2 j)=true}
def tagCharge (W : Rule) (j : Fin 2) :=
  Fintype.card {i : Fin 5 // counted W (W.row i) (Fin.natAdd 5 j)=true}

def Verified (W : Rule) (weight : Nat) : Prop :=
  (∀ i j : Fin 5,i≠j → Detour (q:=4) (some (0 : Fin 7)) (some 4)
    (W.openAt (W.row i) (W.row j)) (gain W (W.row i) (W.row j))) ∧
  (W.exclusions.all fun a=>decide (Detour (q:=4) (0 : Fin 7) 4 a.2
    (fun i j=>adjacency W.need i j ∨ sameEdge i j a.1.1 a.1.2=true)))=true ∧
  coreCharge W+(∑ j : Fin 2,tagCharge W j)≤weight

instance (W : Rule) (weight : Nat) : Decidable (Verified W weight) := by
  unfold Verified
  infer_instance

def labels {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (tags : Fin 2 → Exterior P Q apart) : Fin 7 → V :=
  Fin.append Q.vertex (fun k : Fin 2=>(tags k).val.val)

theorem geometry {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (tags : Fin 2 → Exterior P Q apart) (tagsInj : Function.Injective tags) :
    Function.Injective (labels tags) ∧ (∀ i j,P.vertex i≠labels tags j) := by
  let label : Fin 7→V := Fin.append Q.vertex (fun k : Fin 2=>(tags k).val.val)
  have coreLabel (i : Fin 5) : label (Fin.castAdd 2 i)=Q.vertex i := by
    simp [label]
  have extraLabel (i : Fin 2) : label (Fin.natAdd 5 i)=(tags i).val.val := by
    simp [label]
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=5) (n:=2) ?_ ?_ j
      · intro d eq
        rw [coreLabel,coreLabel] at eq
        exact congrArg (Fin.castAdd 2) (Q.injective eq)
      intro d eq
      rw [coreLabel,extraLabel] at eq
      exact ((tags d).property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ j
    · intro d eq
      rw [extraLabel,coreLabel] at eq
      exact ((tags a).property d (Subtype.ext eq.symm)).elim
    intro d eq
    rw [extraLabel,extraLabel] at eq
    exact congrArg (Fin.natAdd 5) (tagsInj (Subtype.ext (Subtype.ext eq)))
  have avoided (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠label j := by
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ j
    · intro d
      rw [coreLabel]
      exact apart i d
    intro d
    rw [extraLabel]
    exact (tags d).val.property i

  exact ⟨once,avoided⟩

theorem exclude {V : Type u} [Fintype V] {p δ surplus weight : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 12≤δ+surplus)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (tags : Fin 2 → Exterior P Q apart) (tagsInj : Function.Injective tags)
    (W : Rule) (verified : Verified W weight)
    (knownSound : ∀ i j,adjacency W.need i j → G.Adj (labels tags i) (labels tags j))
    (payP : (∑ i : Fin 5,contacts P (labels tags (W.row i)))+weight<p+18+2) : False := by
  classical
  let label := labels tags
  obtain ⟨once,avoided⟩ := geometry tags tagsInj
  have coreLabel (i : Fin 5) : label (Fin.castAdd 2 i)=Q.vertex i := by simp [label,labels]
  have tagLabel (i : Fin 2) : label (Fin.natAdd 5 i)=(tags i).val.val := by simp [label,labels]
  have first : label 0=Q.vertex 0 := coreLabel 0
  have last : label 4=Q.vertex 4 := coreLabel 4
  obtain ⟨shares,absent,numerical⟩ := verified
  let row (i : Fin 5) : Outside P := ⟨label (W.row i),fun j=>avoided j _⟩
  change (∑ i : Fin 5,contacts P (row i).val)+weight<p+18+2 at payP
  have blocked (i j : Fin 7) (hit : G.Adj (label i) (label j)) : counted W i j=true := by
    have neq : i≠j := by rintro rfl;exact G.irrefl hit
    unfold counted
    rw [decide_eq_true neq,Bool.true_and]
    cases h : W.exclusions.any (fun a=>sameEdge i j a.1.1 a.1.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a,mem,pair⟩ := List.any_eq_true.mp h
      have extra := of_decide_eq_true pair
      have valid := of_decide_eq_true (List.all_eq_true.mp absent a mem)
      apply detour
      apply Odd35LocalRoute.extend G P Q label once avoided (0 : Fin 7) 4
        first last a.2 _ valid
      intro x y edge
      rcases edge with edge|edge
      · exact knownSound x y edge
      rcases of_decide_eq_true edge with ⟨ab,cd⟩|⟨ab,cd⟩ <;>
        rcases extra with ⟨iEq,jEq⟩|⟨iEq,jEq⟩
      · simpa [ab,cd,iEq,jEq] using hit
      · simpa [ab,cd,iEq,jEq] using hit.symm
      · simpa [ab,cd,iEq,jEq] using hit.symm
      · simpa [ab,cd,iEq,jEq] using hit
  have shared (i j : Fin 5) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 7)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 7) : label x≠w.val.val := by
      refine Fin.addCases (m:=5) (n:=2) ?_ ?_ x
      · intro a
        rw [coreLabel]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      rw [tagLabel]
      intro eq
      exact awayTags a (Subtype.ext (Subtype.ext eq.symm))
    have named : Function.Injective withZ := by
      intro a d equal
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (avoidsZ d equal.symm).elim
      | some a =>
        cases d with
        | none => exact (avoidsZ a equal).elim
        | some d => exact congrArg some (once equal)
    have safe (a : Fin (p+1)) (x : Option (Fin 7)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
      | some x => exact avoided a x
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some (0 : Fin 7)) (some 4) first last
      (W.openAt (W.row i) (W.row j)) (gain W (W.row i) (W.row j)) (shares i j differentRows) ?_
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y =>
        rcases edge with rfl|rfl
        · exact left.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        rcases edge with rfl|rfl
        · exact left
        exact right
      | some y => exact knownSound x y edge
  have countQ (i : Fin 5) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 5 // counted W (W.row i) (Fin.castAdd 2 j)=true} := by
    let embed (j : {j : Fin 5 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 5 // counted W (W.row i) (Fin.castAdd 2 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,coreLabel] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>countQ i)
  change _≤coreCharge W at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin 5 // G.Adj (row i).val (tags j).val.val}≤tagCharge W j := by
    let embed (i : {i : Fin 5 // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin 5 // counted W (W.row i) (Fin.natAdd 5 j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,tagLabel] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 2))) (fun j _=>countExt j)

  have charge := Odd33TaggedAccounting.charge G minimum P Q apart row tags tagsInj shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  omega

#print axioms exclude
end Erdos556External.C14FourCount2

namespace Erdos556External.C14FourCount4
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute Odd35LowData Odd29ContactRoutes
open scoped Classical BigOperators
set_option autoImplicit false
universe u
structure Rule where
  need : Edges 9
  row : Fin 5 → Fin 9
  witnesses : List ((Fin 9×Fin 9)×List (Option (Fin 9)))
  exclusions : List ((Fin 9×Fin 9)×List (Fin 9))

def allowed (W : Rule) (i j : Fin 9) := adjacency W.need i j
def counted (W : Rule) (i j : Fin 9) : Bool :=
  decide (i≠j) && !(W.exclusions.any fun a=>sameEdge i j a.1.1 a.1.2)
def gain (W : Rule) (x y : Fin 9) : Option (Fin 9)→Option (Fin 9)→Prop
  | some i,some j => adjacency W.need i j
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance (W : Rule) (x y : Fin 9) (i j : Option (Fin 9)) : Decidable (gain W x y i j) := by
  cases i <;> cases j <;> unfold gain <;> infer_instance

def Rule.openAt (W : Rule) (i j : Fin 9) : List (Option (Fin 9)) :=
  (W.witnesses.find? (fun e=>sameEdge i j e.1.1 e.1.2)).elim [] Prod.snd

def coreCharge (W : Rule) :=
  ∑ i : Fin 5,Fintype.card {j : Fin 5 // counted W (W.row i) (Fin.castAdd 4 j)=true}
def tagCharge (W : Rule) (j : Fin 4) :=
  Fintype.card {i : Fin 5 // counted W (W.row i) (Fin.natAdd 5 j)=true}

def Verified (W : Rule) (weight : Nat) : Prop :=
  (∀ i j : Fin 5,i≠j → Detour (q:=4) (some (0 : Fin 9)) (some 4)
    (W.openAt (W.row i) (W.row j)) (gain W (W.row i) (W.row j))) ∧
  (W.exclusions.all fun a=>decide (Detour (q:=4) (0 : Fin 9) 4 a.2
    (fun i j=>adjacency W.need i j ∨ sameEdge i j a.1.1 a.1.2=true)))=true ∧
  coreCharge W+(∑ j : Fin 4,tagCharge W j)≤weight

instance (W : Rule) (weight : Nat) : Decidable (Verified W weight) := by
  unfold Verified
  infer_instance

def labels {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (tags : Fin 4 → Exterior P Q apart) : Fin 9 → V :=
  Fin.append Q.vertex (fun k : Fin 4=>(tags k).val.val)

theorem geometry {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (tags : Fin 4 → Exterior P Q apart) (tagsInj : Function.Injective tags) :
    Function.Injective (labels tags) ∧ (∀ i j,P.vertex i≠labels tags j) := by
  let label : Fin 9→V := Fin.append Q.vertex (fun k : Fin 4=>(tags k).val.val)
  have coreLabel (i : Fin 5) : label (Fin.castAdd 4 i)=Q.vertex i := by
    simp [label]
  have extraLabel (i : Fin 4) : label (Fin.natAdd 5 i)=(tags i).val.val := by
    simp [label]
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
      · intro d eq
        rw [coreLabel,coreLabel] at eq
        exact congrArg (Fin.castAdd 4) (Q.injective eq)
      intro d eq
      rw [coreLabel,extraLabel] at eq
      exact ((tags d).property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
    · intro d eq
      rw [extraLabel,coreLabel] at eq
      exact ((tags a).property d (Subtype.ext eq.symm)).elim
    intro d eq
    rw [extraLabel,extraLabel] at eq
    exact congrArg (Fin.natAdd 5) (tagsInj (Subtype.ext (Subtype.ext eq)))
  have avoided (i : Fin (p+1)) (j : Fin 9) : P.vertex i≠label j := by
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
    · intro d
      rw [coreLabel]
      exact apart i d
    intro d
    rw [extraLabel]
    exact (tags d).val.property i

  exact ⟨once,avoided⟩

theorem exclude {V : Type u} [Fintype V] {p δ surplus weight : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 12≤δ+surplus)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (tags : Fin 4 → Exterior P Q apart) (tagsInj : Function.Injective tags)
    (W : Rule) (verified : Verified W weight)
    (knownSound : ∀ i j,adjacency W.need i j → G.Adj (labels tags i) (labels tags j))
    (payP : (∑ i : Fin 5,contacts P (labels tags (W.row i)))+weight<p+18+4) : False := by
  classical
  let label := labels tags
  obtain ⟨once,avoided⟩ := geometry tags tagsInj
  have coreLabel (i : Fin 5) : label (Fin.castAdd 4 i)=Q.vertex i := by simp [label,labels]
  have tagLabel (i : Fin 4) : label (Fin.natAdd 5 i)=(tags i).val.val := by simp [label,labels]
  have first : label 0=Q.vertex 0 := coreLabel 0
  have last : label 4=Q.vertex 4 := coreLabel 4
  obtain ⟨shares,absent,numerical⟩ := verified
  let row (i : Fin 5) : Outside P := ⟨label (W.row i),fun j=>avoided j _⟩
  change (∑ i : Fin 5,contacts P (row i).val)+weight<p+18+4 at payP
  have blocked (i j : Fin 9) (hit : G.Adj (label i) (label j)) : counted W i j=true := by
    have neq : i≠j := by rintro rfl;exact G.irrefl hit
    unfold counted
    rw [decide_eq_true neq,Bool.true_and]
    cases h : W.exclusions.any (fun a=>sameEdge i j a.1.1 a.1.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a,mem,pair⟩ := List.any_eq_true.mp h
      have extra := of_decide_eq_true pair
      have valid := of_decide_eq_true (List.all_eq_true.mp absent a mem)
      apply detour
      apply Odd35LocalRoute.extend G P Q label once avoided (0 : Fin 9) 4
        first last a.2 _ valid
      intro x y edge
      rcases edge with edge|edge
      · exact knownSound x y edge
      rcases of_decide_eq_true edge with ⟨ab,cd⟩|⟨ab,cd⟩ <;>
        rcases extra with ⟨iEq,jEq⟩|⟨iEq,jEq⟩
      · simpa [ab,cd,iEq,jEq] using hit
      · simpa [ab,cd,iEq,jEq] using hit.symm
      · simpa [ab,cd,iEq,jEq] using hit.symm
      · simpa [ab,cd,iEq,jEq] using hit
  have shared (i j : Fin 5) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 9)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 9) : label x≠w.val.val := by
      refine Fin.addCases (m:=5) (n:=4) ?_ ?_ x
      · intro a
        rw [coreLabel]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      rw [tagLabel]
      intro eq
      exact awayTags a (Subtype.ext (Subtype.ext eq.symm))
    have named : Function.Injective withZ := by
      intro a d equal
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (avoidsZ d equal.symm).elim
      | some a =>
        cases d with
        | none => exact (avoidsZ a equal).elim
        | some d => exact congrArg some (once equal)
    have safe (a : Fin (p+1)) (x : Option (Fin 9)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
      | some x => exact avoided a x
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some (0 : Fin 9)) (some 4) first last
      (W.openAt (W.row i) (W.row j)) (gain W (W.row i) (W.row j)) (shares i j differentRows) ?_
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y =>
        rcases edge with rfl|rfl
        · exact left.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        rcases edge with rfl|rfl
        · exact left
        exact right
      | some y => exact knownSound x y edge
  have countQ (i : Fin 5) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 5 // counted W (W.row i) (Fin.castAdd 4 j)=true} := by
    let embed (j : {j : Fin 5 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 5 // counted W (W.row i) (Fin.castAdd 4 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,coreLabel] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>countQ i)
  change _≤coreCharge W at sumQ
  have countExt (j : Fin 4) :
      Fintype.card {i : Fin 5 // G.Adj (row i).val (tags j).val.val}≤tagCharge W j := by
    let embed (i : {i : Fin 5 // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin 5 // counted W (W.row i) (Fin.natAdd 5 j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,tagLabel] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun j _=>countExt j)

  have charge := Odd33TaggedAccounting.charge G minimum P Q apart row tags tagsInj shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  omega

#print axioms exclude
end Erdos556External.C14FourCount4
