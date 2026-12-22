module
import all Odd22TriangleAdvance

namespace Erdos556External.Odd22TriangleModes
open Odd22TriangleAdvance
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
  [⟨⟨18,33,7⟩,41⟩, ⟨⟨14,28,16⟩,41⟩, ⟨⟨20,37,5⟩,41⟩, ⟨⟨15,32,10⟩,41⟩, ⟨⟨13,28,16⟩,40⟩, ⟨⟨13,31,12⟩,40⟩, ⟨⟨17,33,8⟩,41⟩, ⟨⟨10,31,17⟩,41⟩, ⟨⟨14,29,14⟩,41⟩, ⟨⟨15,30,12⟩,41⟩, ⟨⟨16,29,11⟩,41⟩, ⟨⟨16,31,9⟩,41⟩, ⟨⟨13,29,14⟩,40⟩, ⟨⟨13,33,10⟩,40⟩, ⟨⟨17,29,9⟩,41⟩, ⟨⟨14,29,13⟩,40⟩, ⟨⟨14,31,11⟩,40⟩, ⟨⟨14,34,9⟩,41⟩, ⟨⟨16,28,13⟩,41⟩, ⟨⟨19,33,6⟩,41⟩, ⟨⟨15,28,12⟩,40⟩, ⟨⟨15,30,10⟩,40⟩, ⟨⟨14,31,12⟩,41⟩, ⟨⟨14,33,10⟩,41⟩, ⟨⟨14,28,15⟩,40⟩]

def Fits (actual : Mode) (needed : Nat) (candidate : Table) : Prop :=
  candidate.mode.routes≤actual.routes ∧ candidate.mode.stock≤actual.stock ∧
    candidate.mode.margin≤actual.margin ∧ needed≤candidate.roof

instance (actual : Mode) (needed : Nat) (candidate : Table) :
    Decidable (Fits actual needed candidate) := by
  unfold Fits
  infer_instance

def possible (actual : Mode) (needed : Nat) : Bool :=
  catalogue.any fun e=>decide (Fits actual needed e)

private theorem every (i : Fin 25) :
    let entry := catalogue.get ⟨i.val,by change i.val<25;exact i.isLt⟩
    (pathChecks entry && decide (28≤entry.mode.stock))=true := by
  fin_cases i <;> decide +kernel

def Supported (actual : Mode) (needed : Nat) : Prop :=
  ∃ e, Fits actual needed e ∧ 28≤e.mode.stock ∧ ∀ p : Nat, 3≤p → p≤needed → check e.mode p=true

theorem supported (actual : Mode) (needed : Nat) (found : possible actual needed=true) :
    Supported actual needed := by
  obtain ⟨m,listed,fit⟩ := List.any_eq_true.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp listed
  let i : Fin 25 := ⟨j.val,by have h:=j.isLt; change j.val<25 at h;exact h⟩
  have proof := every i
  change (pathChecks (catalogue.get j) && decide (28≤(catalogue.get j).mode.stock))=true at proof
  rw [same] at proof
  have fits : Fits actual needed m := of_decide_eq_true fit
  obtain ⟨coverage,floor⟩ := Bool.and_eq_true_iff.mp proof
  exact ⟨m,fits,of_decide_eq_true floor,fun p lo hi=>at_path m coverage lo (hi.trans fits.2.2.2)⟩

#print axioms supported
end Erdos556External.Odd22TriangleModes
