module
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.FiniteBooleanRows

set_option autoImplicit false

/-- A width-eight row certificate follows from two adjacent width-four checks. -/
theorem join_four {rows i : Nat} {check : Nat → Bool}
    (first : slice rows 4 check (2*i)=true)
    (last : slice rows 4 check (2*i+1)=true) :
    slice rows 8 check i=true := by
  unfold slice at first last ⊢
  apply List.all_eq_true.mpr
  intro j member
  have room := List.mem_range.mp member
  by_cases early : j<4
  · have proof := List.all_eq_true.mp first j (List.mem_range.mpr early)
    dsimp only at proof ⊢
    rwa [show 4*(2*i)+j=8*i+j by omega] at proof
  have proof := List.all_eq_true.mp last (j-4) (List.mem_range.mpr (by omega))
  dsimp only at proof ⊢
  rwa [show 4*(2*i+1)+(j-4)=8*i+j by omega] at proof

end Erdos556External.FiniteBooleanRows
