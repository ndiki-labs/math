module
import all C41TriangleAdvance

namespace Erdos556External.C41TriangleModes
open Odd22TriangleAdvance (Mode)
open C41TriangleAdvance (check)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Table where
  mode : Mode
  roof : Nat

def pathChecks (entry : Table) : Bool :=
  (List.range (entry.roof-2)).all fun p=>check entry.mode (p+3)

theorem at_path (entry : Table) (checks : pathChecks entry=true) {p : Nat} (lo : 3≤p)
    (hi : p≤entry.roof) : check entry.mode p=true := by
  have result := List.all_eq_true.mp checks (p-3) (List.mem_range.mpr (by omega))
  simpa only [show p-3+3=p by omega] using result

def catalogue : List Table :=
  [⟨⟨18,28,7⟩,37⟩, ⟨⟨12,27,14⟩,37⟩, ⟨⟨19,30,6⟩,37⟩, ⟨⟨20,32,5⟩,37⟩, ⟨⟨17,28,8⟩,37⟩, ⟨⟨14,30,9⟩,37⟩, ⟨⟨13,25,15⟩,36⟩, ⟨⟨14,25,15⟩,37⟩, ⟨⟨13,27,12⟩,36⟩, ⟨⟨14,28,11⟩,37⟩, ⟨⟨14,26,13⟩,37⟩, ⟨⟨13,29,10⟩,36⟩, ⟨⟨14,27,12⟩,37⟩, ⟨⟨14,29,10⟩,37⟩, ⟨⟨15,28,9⟩,36⟩, ⟨⟨9,25,25⟩,36⟩, ⟨⟨13,26,14⟩,36⟩, ⟨⟨16,27,10⟩,37⟩, ⟨⟨16,28,9⟩,37⟩]

def Fits (actual : Mode) (needed : Nat) (candidate : Table) : Prop :=
  candidate.mode.routes≤actual.routes ∧ candidate.mode.stock≤actual.stock ∧
    candidate.mode.margin≤actual.margin ∧ needed≤candidate.roof

instance (actual : Mode) (needed : Nat) (candidate : Table) :
    Decidable (Fits actual needed candidate) := by
  unfold Fits
  infer_instance

def possible (actual : Mode) (needed : Nat) : Bool :=
  catalogue.any fun e=>decide (Fits actual needed e)

private theorem every (i : Fin 19) :
    let entry := catalogue.get ⟨i.val,by change i.val<19;exact i.isLt⟩
    (pathChecks entry && decide (25≤entry.mode.stock))=true := by
  fin_cases i <;> decide +kernel

def Supported (actual : Mode) (needed : Nat) : Prop :=
  ∃ e, Fits actual needed e ∧ 25≤e.mode.stock ∧ ∀ p : Nat, 3≤p → p≤needed → check e.mode p=true

theorem supported (actual : Mode) (needed : Nat) (found : possible actual needed=true) :
    Supported actual needed := by
  obtain ⟨m,listed,fit⟩ := List.any_eq_true.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp listed
  let i : Fin 19 := ⟨j.val,by have h:=j.isLt; change j.val<19 at h;exact h⟩
  have proof := every i
  change (pathChecks (catalogue.get j) && decide (25≤(catalogue.get j).mode.stock))=true at proof
  rw [same] at proof
  have fits : Fits actual needed m := of_decide_eq_true fit
  obtain ⟨coverage,floor⟩ := Bool.and_eq_true_iff.mp proof
  exact ⟨m,fits,of_decide_eq_true floor,fun p lo hi=>at_path m coverage lo (hi.trans fits.2.2.2)⟩

#print axioms supported
end Erdos556External.C41TriangleModes
