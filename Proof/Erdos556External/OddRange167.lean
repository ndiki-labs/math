module
import all Erdos556.RamseyBridge
import all Erdos556External.OddFinite167_86_detours
import all Erdos556External.OddFinite167_86_triples
import all Erdos556External.OddFinite167_86_pairs
import all Erdos556External.OddFinite167_86_covers
import all Erdos556External.OddFinite167_85_detours
import all Erdos556External.OddFinite167_85_triples
import all Erdos556External.OddFinite167_85_pairs
import all Erdos556External.OddFinite167_85_covers
import all Erdos556External.OddFinite167_84_detours
import all Erdos556External.OddFinite167_84_triples
import all Erdos556External.OddFinite167_84_pairs
import all Erdos556External.OddFinite167_84_covers
import all Erdos556External.OddFinite167_83_detours
import all Erdos556External.OddFinite167_83_triples
import all Erdos556External.OddFinite167_83_pairs
import all Erdos556External.OddFinite167_83_covers
import all Erdos556External.OddRamp83HeadConnectivity
import all Erdos556External.OddRamp83CutNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Close the four odd lengths by
kernel-computed head, late-separator, and detour certificates. -/
namespace Erdos556External.OddRange167

open Erdos556 OddRamp83Cuts OddRamp83CutNumbers FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem covers_83 : OddRamp83CutNumbers.verify 83=true := OddFinite167_83_covers.covers_83

private theorem covers_84 : OddRamp83CutNumbers.verify 84=true := OddFinite167_84_covers.covers_84

private theorem covers_85 : OddRamp83CutNumbers.verify 85=true := OddFinite167_85_covers.covers_85

private theorem covers_86 : OddRamp83CutNumbers.verify 86=true := OddFinite167_86_covers.covers_86

private theorem late_certificate (m : Nat) (lower : 83≤m) (upper : m≤86) : CutCertificate m := by
  have cases : m=83 ∨ m=84 ∨ m=85 ∨ m=86 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact checked_cut_certificate (by decide) covers_83
  · exact checked_cut_certificate (by decide) covers_84
  · exact checked_cut_certificate (by decide) covers_85
  · exact checked_cut_certificate (by decide) covers_86

private theorem pairs_83 : OddRamp83HeadTwoNumbers.verify 83=true := OddFinite167_83_pairs.pairs_83
private theorem triples_83 : OddRamp83HeadTriple.verify 83=true := OddFinite167_83_triples.triples_83
private theorem detours_83 : OddRamp83LateAdvance.verify 83 3=true ∧
    OddRamp83LateAdvance.verify 83 4=true ∧ OddRamp83LateAdvance.verify 83 5=true := OddFinite167_83_detours.detours_83

private theorem pairs_84 : OddRamp83HeadTwoNumbers.verify 84=true := OddFinite167_84_pairs.pairs_84
private theorem triples_84 : OddRamp83HeadTriple.verify 84=true := OddFinite167_84_triples.triples_84
private theorem detours_84 : OddRamp83LateAdvance.verify 84 3=true ∧
    OddRamp83LateAdvance.verify 84 4=true ∧ OddRamp83LateAdvance.verify 84 5=true := OddFinite167_84_detours.detours_84

private theorem pairs_85 : OddRamp83HeadTwoNumbers.verify 85=true := OddFinite167_85_pairs.pairs_85
private theorem triples_85 : OddRamp83HeadTriple.verify 85=true := OddFinite167_85_triples.triples_85
private theorem detours_85 : OddRamp83LateAdvance.verify 85 3=true ∧
    OddRamp83LateAdvance.verify 85 4=true ∧ OddRamp83LateAdvance.verify 85 5=true := OddFinite167_85_detours.detours_85

private theorem pairs_86 : OddRamp83HeadTwoNumbers.verify 86=true := OddFinite167_86_pairs.pairs_86
private theorem triples_86 : OddRamp83HeadTriple.verify 86=true := OddFinite167_86_triples.triples_86
private theorem detours_86 : OddRamp83LateAdvance.verify 86 3=true ∧
    OddRamp83LateAdvance.verify 86 4=true ∧ OddRamp83LateAdvance.verify 86 5=true := OddFinite167_86_detours.detours_86

private theorem head_checks (m : Nat) (lower : 83≤m) (upper : m≤86) :
    OddRamp83HeadTwoNumbers.verify m=true ∧ OddRamp83HeadTriple.verify m=true ∧
    OddRamp83LateAdvance.verify m 3=true ∧ OddRamp83LateAdvance.verify m 4=true ∧
    OddRamp83LateAdvance.verify m 5=true := by
  have cases : m=83 ∨ m=84 ∨ m=85 ∨ m=86 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨pairs_83,triples_83,detours_83⟩
  · exact ⟨pairs_84,triples_84,detours_84⟩
  · exact ⟨pairs_85,triples_85,detours_85⟩
  exact ⟨pairs_86,triples_86,detours_86⟩

theorem annexA_extension (n : Nat) (lower : 167≤n) (upper : n≤173) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  obtain ⟨pairs,triples,three,four,five⟩ := head_checks (n/2) (by omega) (by omega)
  exact OddRamp83HeadConnectivity.annexA_from_certificates n lower upper odd pairs triples
    (late_certificate (n/2) (by omega) (by omega)) three four five

theorem ramsey_extension (n : Nat) (lower : 167≤n) (upper : n≤173) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 167≤n) (upper : n≤173) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRange167
