module
import all Erdos556External.CoupledWindowIterations798

/-! Private necessary coupled seed/forest support. Christian Hissibini.
Full compatible classes are actual filters, never mere selected witnesses.
The final real families certify their stocks; all endpoint defects and
full-class disjointness are proved. Candidate, no admission claimed.
-/
namespace Erdos556External.CoupledFullClasses798
open Erdos556 DominantBudgetRecruitment ReserveWindow798 FanPathReturns
open ActualFullClasses ActualTailFourWindows
set_option autoImplicit false

/-- The selected F2/U2 families certify stocks of the full classes.
Their actual definitions give all endpoint defects and global F/U
disjointness; no full-class stock or disjointness premise is supplied. -/
theorem from_iterations {N m : Nat} (lowerM : 798≤m) (upperM : m≤1322)
    (colour : EdgeColouring N) (red green blue : Fin 3)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (first : CoupledFirstWindow798.FirstData F)
    (windows : CoupledWindowIterations798.Data first) :
    (∀ side,CoupledWindowProfiles798.margin m≤(lowContacts colour first.other F.W 2 (frame.clean side)).length ∧
      CoupledWindowProfiles798.margin m≤(lowContacts colour F.chosen F.W 3 (frame.clean side)).length) ∧
    (∀ side,∀ x∈lowContacts colour first.other F.W 2 (frame.clean side),
      (missing colour F.chosen F.W x).length≤2) ∧
    (∀ side,∀ x∈lowContacts colour F.chosen F.W 3 (frame.clean side),
      (missing colour first.other F.W x).length≤3) ∧
    (∀ s t,∀ x∈lowContacts colour first.other F.W 2 (frame.clean s),
      ∀ y∈lowContacts colour F.chosen F.W 3 (frame.clean t),x≠y) := by
  have palette : ∀ side,∀ x∈frame.clean side,∀ j,
      colour x (F.W j)=F.chosen ∨ colour x (F.W j)=first.other := by
    intro side x hx j
    obtain ⟨a,equal⟩ := F.inJ j
    rw [equal]
    have colours := frame.cutPalette side x hx a
    rcases first.choice with ⟨chosen,other⟩|⟨chosen,other⟩
    · simpa [chosen,other] using colours
    · simpa [chosen,other] using colours.symm
  have fDefects : ∀ side,∀ x∈lowContacts colour first.other F.W 2 (frame.clean side),
      (missing colour F.chosen F.W x).length≤2 := by
    intro side x hx
    have data := (mem_lowContacts colour first.other F.W 2 (frame.clean side) x).mp hx
    exact defects_from_contacts colour first.other F.chosen F.W x
      (fun j => (palette side x data.1 j).symm) data.2
  have uDefects : ∀ side,∀ x∈lowContacts colour F.chosen F.W 3 (frame.clean side),
      (missing colour first.other F.W x).length≤3 := by
    intro side x hx
    have data := (mem_lowContacts colour F.chosen F.W 3 (frame.clean side) x).mp hx
    exact defects_from_contacts colour F.chosen first.other F.W x
      (palette side x data.1) data.2
  refine ⟨?_,fDefects,uDefects,?_⟩
  · intro side
    have fLower := family_lower colour first.other F.W 2 (frame.clean side)
      (windows.finalRound.redFamily.vertex side) (windows.finalRound.redFamily.injective side) (windows.finalRound.redFamily.inside side) (windows.finalRound.redFamily.contactCap side)
    have uLower := family_lower colour F.chosen F.W 3 (frame.clean side)
      (windows.finalRound.greenFamily.vertex side) (windows.finalRound.greenFamily.injective side) (windows.finalRound.greenFamily.inside side) (windows.finalRound.greenFamily.contactCap side)
    unfold CoupledWindowProfiles798.margin
    exact ⟨le_trans (Nat.min_le_left _ _) fLower,le_trans (Nat.min_le_right _ _) uLower⟩
  · intro s t x hx y hy equal
    have missingBound := fDefects s x hx
    have contactsBound := ((mem_lowContacts colour F.chosen F.W 3 (frame.clean t) y).mp hy).2
    rw [←equal] at contactsBound
    have total := contacts_missing_total colour F.chosen F.W x
    have large : 9≤witnessOrder m := windows.exactProfile.1
    omega


#check from_iterations
#print axioms from_iterations
end Erdos556External.CoupledFullClasses798
