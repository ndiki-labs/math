module
import all Erdos556External.ActualTailFourWindows

/-! Private #556, Christian Hissibini. Source r85 uniform-tail forest
and absent-seed branches use the FULL compatible classes, not merely
selected endpoint families. The exact filter matters for admissibility
of endpoints outside A in the absent-seed branch. -/
namespace Erdos556External.ActualFullClasses
open Erdos556 DominantBudgetRecruitment ActualTailReturnFactory ActualTailFirstWindow
open ActualTailFourWindows TailRedGreenWindows ReserveWindow798 FanPathReturns
set_option autoImplicit false

noncomputable def lowContacts {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (cap : Nat) (stock : List (Fin N)) : List (Fin N) := by
  classical
  exact stock.filter (fun x => decide ((contacts colour c W x).length≤cap))

theorem mem_lowContacts {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (cap : Nat) (stock : List (Fin N)) (x : Fin N) :
    x∈lowContacts colour c W cap stock ↔ x∈stock ∧ (contacts colour c W x).length≤cap := by
  classical
  simp [lowContacts]

theorem outside_full_class {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (cap : Nat) (stock : List (Fin N)) (x : Fin N)
    (member : x∈stock) (outside : x∉lowContacts colour c W cap stock) :
    cap+1≤(contacts colour c W x).length := by
  have greater : ¬(contacts colour c W x).length≤cap := fun small =>
    outside ((mem_lowContacts colour c W cap stock x).mpr ⟨member,small⟩)
  omega

theorem defects_from_contacts {N g cap : Nat} (colour : EdgeColouring N) (c other : Fin 3)
    (W : Fin g → Fin N) (x : Fin N)
    (palette : ∀ j,colour x (W j)=c ∨ colour x (W j)=other)
    (bound : (contacts colour c W x).length≤cap) :
    (missing colour other W x).length≤cap := by
  classical
  have subset : missing colour other W x ⊆ contacts colour c W x := by
    intro j hj
    have absent := (mem_missing colour other W x j).mp hj
    apply (mem_contacts colour c W x j).mpr
    rcases palette j with good|bad
    · exact good
    · exact False.elim (absent bad)
  have count := ((List.nodup_finRange g).filter
    (fun j => decide (colour x (W j)≠other))).length_le_of_subset subset
  have exactCount : (missing colour other W x).length≤(contacts colour c W x).length := by
    simpa [missing] using count
  omega

theorem family_lower {N g k : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (cap : Nat) (stock : List (Fin N))
    (family : Fin k → Fin N) (injective : Function.Injective family)
    (inside : ∀ i,family i∈stock) (bound : ∀ i,(contacts colour c W (family i)).length≤cap) :
    k≤(lowContacts colour c W cap stock).length := by
  classical
  have subset : List.ofFn family ⊆ lowContacts colour c W cap stock := by
    intro x hx
    obtain ⟨i,equal⟩ := List.mem_ofFn.mp hx
    rw [←equal]
    exact (mem_lowContacts colour c W cap stock (family i)).mpr ⟨inside i,bound i⟩
  simpa using (List.nodup_ofFn.mpr injective).length_le_of_subset subset

/-- The selected F1/U1 families certify stocks of the full classes.
Their actual definitions give all endpoint defects and global F/U
disjointness; no full-class stock or disjointness premise is supplied. -/
theorem from_four_windows {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (red green blue : Fin 3)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F) (four : FourWindowData first) :
    (∀ side,marginOrder m≤(lowContacts colour first.other F.W 2 (frame.clean side)).length ∧
      marginOrder m≤(lowContacts colour F.chosen F.W 3 (frame.clean side)).length) ∧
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
      (four.late.redFamily side) (four.late.redInjective side) (four.late.redInside side) (four.late.redContacts side)
    have uLower := family_lower colour F.chosen F.W 3 (frame.clean side)
      (four.late.greenFamily side) (four.late.greenInjective side) (four.late.greenInside side) (four.late.greenContacts side)
    unfold marginOrder
    exact ⟨le_trans (Nat.min_le_left _ _) fLower,le_trans (Nat.min_le_right _ _) uLower⟩
  · intro s t x hx y hy equal
    have missingBound := fDefects s x hx
    have contactsBound := ((mem_lowContacts colour F.chosen F.W 3 (frame.clean t) y).mp hy).2
    rw [←equal] at contactsBound
    have total := contacts_missing_total colour F.chosen F.W x
    have large : 7≤witnessOrder m := by unfold witnessOrder;omega
    omega

#print axioms Erdos556External.ActualFullClasses.from_four_windows
end Erdos556External.ActualFullClasses
