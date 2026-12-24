module
import all Erdos556External.CoupledWindowRounds291
import all Erdos556External.ActualFullClasses

/-! Private R70, Christian Hissibini. r85 requires the FULL real compatible
classes in both seed branches. Selected endpoint families certify their
stocks but do not replace them. Prove defect bounds and global class
disjointness from the actual palette and common witness set.
-/
namespace Erdos556External.CoupledFullClasses291
open Erdos556 FanPathReturns ActualFullClasses CoupledFirstWindow291
open CoupledWindowRounds291
open CoupledRecruitmentProfiles291 (g)
set_option autoImplicit false

theorem contacts_le_missing {N k : Nat} (colour : EdgeColouring N) (c other : Fin 3)
    (different : c≠other) (W : Fin k → Fin N) (x : Fin N) :
    (contacts colour other W x).length≤(missing colour c W x).length := by
  classical
  have subset : contacts colour other W x⊆missing colour c W x := by
    intro j hj
    apply (mem_missing colour c W x j).mpr
    intro equal
    exact different (equal.symm.trans ((mem_contacts colour other W x j).mp hj))
  exact (List.Nodup.length_le_of_subset ((List.nodup_finRange k).filter _)) subset

theorem from_rounds {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (different : wanted≠other)
    (sixWitness : 6≤g m p) (rounds : StageFamilies colour wanted other W supports 3) :
    (∀ side,CoupledReturnProfiles291.margin m p side≤(lowContacts colour other W 2 (supports side)).length ∧
      CoupledReturnProfiles291.margin m p side≤(lowContacts colour wanted W 3 (supports side)).length) ∧
    (∀ side,∀ x∈lowContacts colour other W 2 (supports side),(missing colour wanted W x).length≤2) ∧
    (∀ side,∀ x∈lowContacts colour wanted W 3 (supports side),(missing colour other W x).length≤3) ∧
    (∀ s t,∀ x∈lowContacts colour other W 2 (supports s),
      ∀ y∈lowContacts colour wanted W 3 (supports t),x≠y) := by
  have fDefects : ∀ side,∀ x∈lowContacts colour other W 2 (supports side),(missing colour wanted W x).length≤2 := by
    intro side x hx
    have data:=(mem_lowContacts colour other W 2 (supports side) x).mp hx
    exact defects_from_contacts colour other wanted W x (fun j=>(C.cutPalette side x data.1 j).symm) data.2
  have uDefects : ∀ side,∀ x∈lowContacts colour wanted W 3 (supports side),(missing colour other W x).length≤3 := by
    intro side x hx
    have data:=(mem_lowContacts colour wanted W 3 (supports side) x).mp hx
    exact defects_from_contacts colour wanted other W x (C.cutPalette side x data.1) data.2
  refine ⟨?_,fDefects,uDefects,?_⟩
  · intro side
    have fLower:=family_lower colour other W 2 (supports side) (rounds.red.labels side)
      (rounds.red.injective side) (rounds.red.inside side)
      (fun i=>Nat.le_trans (contacts_le_missing colour wanted other different W _) (rounds.red.defects side i))
    have uLower:=family_lower colour wanted W 3 (supports side) (rounds.green.labels side)
      (rounds.green.injective side) (rounds.green.inside side)
      (fun i=>Nat.le_trans (contacts_le_missing colour other wanted (Ne.symm different) W _) (rounds.green.defects side i))
    exact ⟨Nat.le_trans (Nat.min_le_left _ _) fLower,Nat.le_trans (Nat.min_le_right _ _) uLower⟩
  · intro s t x hx y hy equal
    have missingBound:=fDefects s x hx
    have contactsBound:=((mem_lowContacts colour wanted W 3 (supports t) y).mp hy).2
    rw [←equal] at contactsBound
    have total:=ActualTailFourWindows.contacts_missing_total colour wanted W x
    omega

#print axioms contacts_le_missing
#print axioms from_rounds
end Erdos556External.CoupledFullClasses291
