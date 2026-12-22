module
import all Erdos556External.EvenDepartureSelection
import all Erdos556External.Even47DetourMargins

/-! Christian Hissibini, private. The fixed twenty-five departures
are the case of the shared residue and span bound with d = min 25 (p+1). -/
namespace Erdos556External.Even47DeparturePairs

set_option autoImplicit false

abbrev upper := Even47DetourMargins.upper

theorem select {p : Nat} (long : 17≤p)
    (f : Fin (min 25 (p+1)) → Fin (p+1)) (injective : Function.Injective f) :
    ∃ i j, (f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+upper p := by
  apply EvenDepartureSelection.select (by omega) ?_ ?_ f injective
  · unfold upper Even47DetourMargins.upper
    split
    · decide
    exact (by decide : 8≤14).trans (le_max_left _ _)
  by_cases small : p≤47
  · simp only [EvenDepartureSpan.Enough,upper,Even47DetourMargins.upper,ite_eq_left small,
      show (8 : Nat)<14 by decide,ite_true,EvenDepartureSpan.shortCapacity]
    apply Nat.lt_min.mpr
    have digit : min 8 (p%16+1)≤8 := min_le_left _ _
    exact ⟨by omega,by omega⟩
  have wide : 14≤max 14 ((p-24)/3+1) := le_max_left _ _
  have plenty : min 25 (p+1)=25 := Nat.min_eq_left (by omega)
  simp only [EvenDepartureSpan.Enough,upper,Even47DetourMargins.upper,ite_eq_right small,
    ite_eq_right (Nat.not_lt.mpr wide),plenty]
  have cap : (p-24)/3+1≤max 14 ((p-24)/3+1) := le_max_right _ _
  omega

#print axioms select

end Erdos556External.Even47DeparturePairs
