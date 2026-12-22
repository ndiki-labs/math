module
import all Erdos556.RamseyBridge
import all Erdos556External.OddFinite155_77_covers
import all Erdos556External.OddFinite155_77_detours
import all Erdos556External.OddFinite155_77_pairs
import all Erdos556External.OddFinite155_77_triples
import all Erdos556External.OddFinite155_78_covers
import all Erdos556External.OddFinite155_78_detours
import all Erdos556External.OddFinite155_78_pairs
import all Erdos556External.OddFinite155_78_triples
import all Erdos556External.OddFinite155_79_covers
import all Erdos556External.OddFinite155_79_detours
import all Erdos556External.OddFinite155_79_pairs
import all Erdos556External.OddFinite155_79_triples
import all Erdos556External.OddFinite155_80_covers
import all Erdos556External.OddFinite155_80_detours
import all Erdos556External.OddFinite155_80_pairs
import all Erdos556External.OddFinite155_80_triples
import all Erdos556External.OddFinite155_81_covers
import all Erdos556External.OddFinite155_81_detours
import all Erdos556External.OddFinite155_81_pairs
import all Erdos556External.OddFinite155_81_triples
import all Erdos556External.OddFinite155_82_covers
import all Erdos556External.OddFinite155_82_detours
import all Erdos556External.OddFinite155_82_pairs
import all Erdos556External.OddFinite155_82_triples
import all Erdos556External.OddRamp76HeadConnectivity
import all Erdos556External.OddRamp76CutNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. The six configurations use the
reflected head separators, late separators, and three sizes of detours. -/
namespace Erdos556External.OddRange155

open Erdos556 OddRamp76Cuts OddRamp76CutNumbers FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem late_77 : OddRamp76CutNumbers.verify 77=true := OddFinite155_77_covers.covers_77

private theorem pairs_77 : OddRamp76HeadTwoNumbers.verify 77=true := OddFinite155_77_pairs.pairs_77

private theorem triples_77 : OddRamp76HeadTriple.verify 77=true := OddFinite155_77_triples.triples_77

private theorem detours_77 :
    OddRamp76LateAdvance.verify 77 3=true ∧ OddRamp76LateAdvance.verify 77 4=true ∧
    OddRamp76LateAdvance.verify 77 5=true := OddFinite155_77_detours.detours_77

private theorem late_78 : OddRamp76CutNumbers.verify 78=true := OddFinite155_78_covers.covers_78

private theorem pairs_78 : OddRamp76HeadTwoNumbers.verify 78=true := OddFinite155_78_pairs.pairs_78

private theorem triples_78 : OddRamp76HeadTriple.verify 78=true := OddFinite155_78_triples.triples_78

private theorem detours_78 :
    OddRamp76LateAdvance.verify 78 3=true ∧ OddRamp76LateAdvance.verify 78 4=true ∧
    OddRamp76LateAdvance.verify 78 5=true := OddFinite155_78_detours.detours_78

private theorem late_79 : OddRamp76CutNumbers.verify 79=true := OddFinite155_79_covers.covers_79

private theorem pairs_79 : OddRamp76HeadTwoNumbers.verify 79=true := OddFinite155_79_pairs.pairs_79

private theorem triples_79 : OddRamp76HeadTriple.verify 79=true := OddFinite155_79_triples.triples_79

private theorem detours_79 :
    OddRamp76LateAdvance.verify 79 3=true ∧ OddRamp76LateAdvance.verify 79 4=true ∧
    OddRamp76LateAdvance.verify 79 5=true := OddFinite155_79_detours.detours_79

private theorem late_80 : OddRamp76CutNumbers.verify 80=true := OddFinite155_80_covers.covers_80

private theorem pairs_80 : OddRamp76HeadTwoNumbers.verify 80=true := OddFinite155_80_pairs.pairs_80

private theorem triples_80 : OddRamp76HeadTriple.verify 80=true := OddFinite155_80_triples.triples_80

private theorem detours_80 :
    OddRamp76LateAdvance.verify 80 3=true ∧ OddRamp76LateAdvance.verify 80 4=true ∧
    OddRamp76LateAdvance.verify 80 5=true := OddFinite155_80_detours.detours_80

private theorem late_81 : OddRamp76CutNumbers.verify 81=true := OddFinite155_81_covers.covers_81

private theorem pairs_81 : OddRamp76HeadTwoNumbers.verify 81=true := OddFinite155_81_pairs.pairs_81

private theorem triples_81 : OddRamp76HeadTriple.verify 81=true := OddFinite155_81_triples.triples_81

private theorem detours_81 :
    OddRamp76LateAdvance.verify 81 3=true ∧ OddRamp76LateAdvance.verify 81 4=true ∧
    OddRamp76LateAdvance.verify 81 5=true := OddFinite155_81_detours.detours_81

private theorem late_82 : OddRamp76CutNumbers.verify 82=true := OddFinite155_82_covers.covers_82

private theorem pairs_82 : OddRamp76HeadTwoNumbers.verify 82=true := OddFinite155_82_pairs.pairs_82

private theorem triples_82 : OddRamp76HeadTriple.verify 82=true := OddFinite155_82_triples.triples_82

private theorem detours_82 :
    OddRamp76LateAdvance.verify 82 3=true ∧ OddRamp76LateAdvance.verify 82 4=true ∧
    OddRamp76LateAdvance.verify 82 5=true := OddFinite155_82_detours.detours_82

private theorem checked (m : Nat) (lower : 77≤m) (upper : m≤82) :
    OddRamp76HeadTwoNumbers.verify m=true ∧ OddRamp76HeadTriple.verify m=true ∧
    CutCertificate m ∧ OddRamp76LateAdvance.verify m 3=true ∧
    OddRamp76LateAdvance.verify m 4=true ∧ OddRamp76LateAdvance.verify m 5=true := by
  have cases : m=77 ∨ m=78 ∨ m=79 ∨ m=80 ∨ m=81 ∨ m=82 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pairs_77,triples_77,checked_cut_certificate (by decide) late_77,detours_77⟩
  · exact ⟨pairs_78,triples_78,checked_cut_certificate (by decide) late_78,detours_78⟩
  · exact ⟨pairs_79,triples_79,checked_cut_certificate (by decide) late_79,detours_79⟩
  · exact ⟨pairs_80,triples_80,checked_cut_certificate (by decide) late_80,detours_80⟩
  · exact ⟨pairs_81,triples_81,checked_cut_certificate (by decide) late_81,detours_81⟩
  · exact ⟨pairs_82,triples_82,checked_cut_certificate (by decide) late_82,detours_82⟩

theorem annexA_extension (n : Nat) (lower : 155≤n) (upper : n≤165) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  obtain ⟨pairs,triples,cuts,three,four,five⟩ := checked (n/2) (by omega) (by omega)
  exact OddRamp76HeadConnectivity.annexA_from_certificates n lower upper odd pairs triples cuts three four five

theorem ramsey_extension (n : Nat) (lower : 155≤n) (upper : n≤165) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 155≤n) (upper : n≤165) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRange155
