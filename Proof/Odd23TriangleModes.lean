module
import all Odd23TriangleNumbers

namespace Erdos556External.Odd23TriangleModes
open Odd23TriangleAdvance Odd23TriangleNumbers
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def catalogue : List Mode :=
  [⟨19,33,6⟩,
   ⟨17,29,9⟩,
   ⟨20,38,5⟩,
   ⟨14,34,10⟩,
   ⟨14,32,12⟩,
   ⟨16,29,14⟩,
   ⟨16,33,9⟩,
   ⟨12,35,12⟩,
   ⟨14,29,19⟩,
   ⟨17,33,8⟩,
   ⟨14,31,14⟩,
   ⟨13,33,13⟩,
   ⟨10,34,16⟩,
   ⟨16,31,11⟩,
   ⟨13,32,15⟩,
   ⟨12,30,21⟩]

def Fits (actual candidate : Mode) : Prop :=
  candidate.routes≤actual.routes ∧ candidate.stock≤actual.stock ∧ candidate.margin≤actual.margin

instance (actual candidate : Mode) : Decidable (Fits actual candidate) := by
  unfold Fits
  infer_instance

def possible (actual : Mode) : Bool := catalogue.any fun m=>decide (Fits actual m)

-- Audit one mode at a time, reusing its verification for every row dominated by it.
private theorem every (i : Fin 16) :
    let m := catalogue[i.val]'(by change i.val<16; exact i.isLt)
    (pathChecks m && decide (29≤m.stock))=true := by
  fin_cases i <;> decide +kernel

def Supported (actual : Mode) : Prop :=
  ∃ m, Fits actual m ∧ 29≤m.stock ∧ ∀ p : Nat, 3≤p → p≤43 → check m p=true

theorem supported (actual : Mode) (found : possible actual=true) : Supported actual := by
  obtain ⟨m,listed,fit⟩ := List.any_eq_true.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp listed
  let i : Fin 16 := ⟨j.val,by have h:=j.isLt; change j.val<16 at h;exact h⟩
  have proof := every i
  change (pathChecks (catalogue.get j) && decide (29≤(catalogue.get j).stock))=true at proof
  rw [same] at proof
  exact ⟨m,of_decide_eq_true fit,of_decide_eq_true (Bool.and_eq_true_iff.mp proof).2,
    fun p lo hi=>at_path m (Bool.and_eq_true_iff.mp proof).1 lo hi⟩

end Erdos556External.Odd23TriangleModes
