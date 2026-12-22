module
import all Erdos556External.EvenVariableCycle291
import all Erdos556External.CoupledOddBand291

/-! Private selected composed domain, Christian Hissibini.
The qualified odd583 object is reused unchanged. DRAFT until all new bodies,
exact types, standard axioms, admission and dependency selection pass.
The original foralln>=4 master remains open below this proposed domain. -/
namespace Erdos556External.MasterTail582
open Erdos556
set_option autoImplicit false

theorem annexA_all_from582 (n : Nat) (lower : 582≤n) : AnnexA n (4*n-3) := by
  by_cases odd : n%2=1
  · exact CoupledOddBand291.annexA_all_odd_from583 n (by omega) odd
  · exact EvenVariableCycle291.annexA_all_even_from582 n lower (by omega)

theorem ramseyProperty_all_from582 (n : Nat) (lower : 582≤n) : RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_all_from582 n lower)

#check annexA_all_from582
#print axioms annexA_all_from582
#check ramseyProperty_all_from582
#print axioms ramseyProperty_all_from582
end Erdos556External.MasterTail582
