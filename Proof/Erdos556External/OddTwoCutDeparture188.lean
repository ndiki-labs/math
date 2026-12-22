module
import all Erdos556External.OddTwoCutCommon188
import all Erdos556External.OddNucleusAtStop188

/-! Christian Hissibini, private. The single remaining graph premise is
the bipartite departure at fixed ramp 22 in the range 188..290. -/
namespace Erdos556External.OddTwoCutDeparture188

open Erdos556
set_option autoImplicit false

def Departure (m : Nat) : Prop :=
  ∀ (colour : EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬ MonochromaticCycle (2*m+1) colour →
    VariableHereditaryCore.Core m 22 colour sym c →
      VariableInitialPaths.InitialData (m:=m) colour c

theorem ramsey_of_departure {m : Nat} (large : 188≤m) (depart : Departure m) :
    RamseyProperty (2*m+1) (8*m+1) :=
  OddTwoCutCommon188.ramsey_of_departure_and_shore_caps large depart
    (OddNucleusAtStop188.shore_caps (by omega))

theorem annexA_extension (n : Nat) (lower : 377≤n) (upper : n≤581) (odd : n%2=1)
    (depart : ∀ m,188≤m → m≤290 → Departure m) : AnnexA n (4*n-3) := by
  let m := n/2
  have exactLength : n=2*m+1 := by dsimp only [m];omega
  have large : 188≤m := by dsimp only [m];omega
  have small : m≤290 := by dsimp only [m];omega
  have exactOrder : 4*n-3=8*m+1 := by omega
  rw [exactOrder,exactLength]
  exact (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_of_departure large (depart m large small))

#print axioms ramsey_of_departure
#print axioms annexA_extension

end Erdos556External.OddTwoCutDeparture188
