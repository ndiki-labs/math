module
import all Erdos556External.CompatibleForestCycle

/-! Private #556, Christian Hissibini. r85 uniform-tail absent-seed
branch: full compatible class A, the second clique P and the remaining
class Q. No clique or missing-attachment bound is assumed. This module
does not yet recruit the prescribed-length path from these classes. -/
namespace Erdos556External.AbsentSeedStructure
open Erdos556 Erdos556Splices
set_option autoImplicit false

def TwoAttachments {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A : List (Fin N)) (x : Fin N) : Prop :=
  ∃ a∈A,∃ b∈A,a≠b ∧ colour x a=c ∧ colour x b=c

/-- The source's normalized seed: an internal edge, or a three-edge
simple path whose two interior vertices lie outside the FULL class A. -/
def Seed {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A host : List (Fin N)) : Prop :=
  (∃ a∈A,∃ b∈A,a≠b ∧ colour a b=c) ∨
  (∃ a∈A,∃ b∈A,∃ x∈host,∃ y∈host,
    x∉A ∧ y∉A ∧ Simple (fun u v => colour u v=c) [a,x,y,b])

noncomputable def P {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A host : List (Fin N)) : List (Fin N) := by
  classical
  exact host.filter (fun x => decide (x∉A ∧ TwoAttachments colour c A x))

noncomputable def Q {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A host : List (Fin N)) : List (Fin N) := by
  classical
  exact host.filter (fun x => decide (x∉A ∧ ¬TwoAttachments colour c A x))

theorem mem_P {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A host : List (Fin N)) (x : Fin N) :
    x∈P colour c A host ↔ x∈host ∧ x∉A ∧ TwoAttachments colour c A x := by
  classical
  simp [P]

theorem mem_Q {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A host : List (Fin N)) (x : Fin N) :
    x∈Q colour c A host ↔ x∈host ∧ x∉A ∧ ¬TwoAttachments colour c A x := by
  classical
  simp [Q]

theorem contacts_le_one {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (A : List (Fin N)) (distinct : A.Nodup) (x : Fin N)
    (absent : ¬TwoAttachments colour c A x) :
    (A.filter (fun a => decide (colour x a=c))).length≤1 := by
  classical
  let contacts := A.filter (fun a => decide (colour x a=c))
  have cd : contacts.Nodup := distinct.filter _
  by_contra small
  change ¬contacts.length≤1 at small
  have many : 2≤contacts.length := by omega
  let a := contacts[0]'(by omega)
  let b := contacts[1]'(by omega)
  have ha : a∈contacts := List.getElem_mem _
  have hb : b∈contacts := List.getElem_mem _
  have aData := List.mem_filter.mp ha
  have bData := List.mem_filter.mp hb
  apply absent
  refine ⟨a,aData.1,b,bData.1,?_,of_decide_eq_true aData.2,of_decide_eq_true bData.2⟩
  intro same
  have indices : (0 : Nat)=1 := cd.eq_of_getElem_eq (by omega) (by omega) same
  omega

/-- Absence of the normalized seed forces BOTH actual cliques, bounds
the bad attachments of Q and supplies the partition budget. -/
theorem from_absent_seed {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c other : Fin 3)
    (A host : List (Fin N)) (aDistinct : A.Nodup) (hostDistinct : host.Nodup)
    (inside : A⊆host)
    (palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=c ∨ colour x y=other)
    (absent : ¬Seed colour c A host) :
    (∀ a∈A,∀ b∈A,a≠b → colour a b=other) ∧
    (∀ x∈P colour c A host,∀ y∈P colour c A host,x≠y → colour x y=other) ∧
    (∀ x∈Q colour c A host,(A.filter (fun a => decide (colour x a≠other))).length≤1) ∧
    host.length≤A.length+(P colour c A host).length+(Q colour c A host).length := by
  classical
  have aClique : ∀ a∈A,∀ b∈A,a≠b → colour a b=other := by
    intro a ha b hb different
    rcases palette a (inside ha) b (inside hb) different with wanted|good
    · exact False.elim (absent (Or.inl ⟨a,ha,b,hb,different,wanted⟩))
    · exact good
  have pClique : ∀ x∈P colour c A host,∀ y∈P colour c A host,x≠y → colour x y=other := by
    intro x hx y hy different
    obtain ⟨xIn,xOut,a1,ha1,a2,ha2,aa,xa1,xa2⟩ := (mem_P colour c A host x).mp hx
    obtain ⟨yIn,yOut,b1,hb1,b2,hb2,bb,yb1,yb2⟩ := (mem_P colour c A host y).mp hy
    have chooseEnd : ∃ b∈A,a1≠b ∧ colour y b=c := by
      by_cases equal : a1=b1
      · exact ⟨b2,hb2,by simpa [equal] using bb,yb2⟩
      · exact ⟨b1,hb1,equal,yb1⟩
    obtain ⟨b,hb,ab,yb⟩ := chooseEnd
    rcases palette x xIn y yIn different with wanted|good
    · apply False.elim
      apply absent
      apply Or.inr
      have ax : a1≠x := fun equal => xOut (equal ▸ ha1)
      have ay : a1≠y := fun equal => yOut (equal ▸ ha1)
      have xb : x≠b := fun equal => xOut (equal.symm ▸ hb)
      have ybNe : y≠b := fun equal => yOut (equal.symm ▸ hb)
      refine ⟨a1,ha1,b,hb,x,xIn,y,yIn,xOut,yOut,?_,?_⟩
      · simp [ax,ay,ab,different,xb,ybNe]
      · exact .cons ((symmetric _ _).trans xa1) (.cons wanted (.cons yb (.single b)))
    · exact good
  have qBound : ∀ x∈Q colour c A host,(A.filter (fun a => decide (colour x a≠other))).length≤1 := by
    intro x hx
    obtain ⟨xIn,xOut,noTwo⟩ := (mem_Q colour c A host x).mp hx
    have bound := contacts_le_one colour c A aDistinct x noTwo
    have subset : A.filter (fun a => decide (colour x a≠other)) ⊆
        A.filter (fun a => decide (colour x a=c)) := by
      intro a ha
      obtain ⟨aIn,notOther⟩ := List.mem_filter.mp ha
      have ne : x≠a := fun equal => xOut (equal.symm ▸ aIn)
      have good : colour x a=c := by
        rcases palette x xIn a (inside aIn) ne with good|bad
        · exact good
        · exact False.elim ((of_decide_eq_true notOther) bad)
      exact List.mem_filter.mpr ⟨aIn,by simpa using good⟩
    have count := (List.Nodup.length_le_of_subset (aDistinct.filter (fun a => decide (colour x a≠other)))) subset
    omega
  have covered : host⊆A++P colour c A host++Q colour c A host := by
    intro x hx
    by_cases inA : x∈A
    · exact List.mem_append_left _ (List.mem_append_left _ inA)
    by_cases two : TwoAttachments colour c A x
    · exact List.mem_append_left _ (List.mem_append_right _ ((mem_P colour c A host x).mpr ⟨hx,inA,two⟩))
    · exact List.mem_append_right _ ((mem_Q colour c A host x).mpr ⟨hx,inA,two⟩)
  have count := hostDistinct.length_le_of_subset covered
  simp only [List.length_append] at count
  exact ⟨aClique,pClique,qBound,count⟩

#print axioms Erdos556External.AbsentSeedStructure.from_absent_seed
end Erdos556External.AbsentSeedStructure
