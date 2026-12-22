module
import all C37TriangleAdvance

namespace Erdos556External.C37TriangleModes
open Odd22TriangleAdvance (Mode)
open C37TriangleAdvance (check)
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
  [⟨⟨10,26,36⟩,32⟩, ⟨⟨11,26,33⟩,32⟩, ⟨⟨12,25,31⟩,32⟩, ⟨⟨12,26,34⟩,33⟩, ⟨⟨13,24,14⟩,32⟩, ⟨⟨13,26,13⟩,32⟩, ⟨⟨13,26,31⟩,33⟩, ⟨⟨13,27,10⟩,32⟩, ⟨⟨14,25,29⟩,33⟩, ⟨⟨14,26,12⟩,33⟩, ⟨⟨14,27,9⟩,33⟩, ⟨⟨15,24,12⟩,33⟩, ⟨⟨17,27,8⟩,33⟩, ⟨⟨18,28,7⟩,33⟩, ⟨⟨19,30,6⟩,33⟩, ⟨⟨20,30,5⟩,33⟩]

def Fits (actual : Mode) (needed : Nat) (candidate : Table) : Prop :=
  candidate.mode.routes≤actual.routes ∧ candidate.mode.stock≤actual.stock ∧
    candidate.mode.margin≤actual.margin ∧ needed≤candidate.roof

instance (actual : Mode) (needed : Nat) (candidate : Table) :
    Decidable (Fits actual needed candidate) := by
  unfold Fits
  infer_instance

def possible (actual : Mode) (needed : Nat) : Bool :=
  catalogue.any fun e=>decide (Fits actual needed e)

private theorem every (i : Fin 16) :
    let entry := catalogue.get ⟨i.val,by change i.val<16;exact i.isLt⟩
    (pathChecks entry && decide (24≤entry.mode.stock))=true := by
  fin_cases i <;> decide +kernel

def Supported (actual : Mode) (needed : Nat) : Prop :=
  ∃ e, Fits actual needed e ∧ 24≤e.mode.stock ∧ ∀ p : Nat, 3≤p → p≤needed → check e.mode p=true

theorem supported (actual : Mode) (needed : Nat) (found : possible actual needed=true) :
    Supported actual needed := by
  obtain ⟨m,listed,fit⟩ := List.any_eq_true.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp listed
  let i : Fin 16 := ⟨j.val,by have h:=j.isLt; change j.val<16 at h;exact h⟩
  have proof := every i
  change (pathChecks (catalogue.get j) && decide (24≤(catalogue.get j).mode.stock))=true at proof
  rw [same] at proof
  have fits : Fits actual needed m := of_decide_eq_true fit
  obtain ⟨coverage,floor⟩ := Bool.and_eq_true_iff.mp proof
  exact ⟨m,fits,of_decide_eq_true floor,fun p lo hi=>at_path m coverage lo (hi.trans fits.2.2.2)⟩

#print axioms supported
end Erdos556External.C37TriangleModes
