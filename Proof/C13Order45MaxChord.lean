module
import all C13Order45AnchorProfile

/-! Christian Hissibini, private. Extract an actual maximal-skip chord
of the minimal return and pay for the remaining chords in its presence. -/
namespace Erdos556External.C13Order45MaxChord

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (threshold)
open C13SmallCliqueChordCap (present pathSet possible crosses)
open C13Order45AnchorProfile (Chord vertex Position)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def skip (code : Nat) : Nat := code/8+code%8

structure Pick {n : Nat} {G : Graph n} (T : Triangular G) where
  code : Nat
  exists_edge : code∈present T
  maximal : ∀ x∈present T,skip x≤skip code

theorem recruit {n : Nat} {G : Graph n} (T : Triangular G) :
    present T=∅ ∨ Nonempty (Pick T) := by
  classical
  by_cases empty : present T=∅
  · exact .inl empty
  obtain ⟨c,hit,top⟩ := Finset.exists_max_image (present T) skip (Finset.nonempty_iff_ne_empty.mpr empty)
  exact .inr ⟨⟨c,hit,top⟩⟩

theorem small {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) :
    skip P.code≤threshold T.a-2 :=
  of_decide_eq_true (Finset.mem_filter.mp P.exists_edge).2.1

def actual {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) : Chord T :=
  ⟨(earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.left) T P.code,
    (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.right) T P.code,
    (Finset.mem_filter.mp P.exists_edge).2.2⟩

theorem actualLeft {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) :
    (actual P).a.val=P.code/8 := by
  have long := T.long
  have w := small P
  have bound : threshold T.a≤9 := by
    unfold threshold C13SmallCliqueMarkedBlocks.base
    have := T.a.isLt
    omega
  change (P.code/8)%(T.route.length+1)=P.code/8
  apply Nat.mod_eq_of_lt
  unfold skip at w
  omega

theorem actualRight {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) :
    (actual P).b.val=T.route.length-P.code%8 := rfl

def candidates (t p code : Nat) : List Nat :=
  (List.range 64).filter (fun x=>
    possible t x && decide (skip x≤skip code ∧ ¬crosses t p code x ∧ ¬crosses t p x code))

theorem allCandidates {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) {x : Nat}
    (hit : x∈present T) : x∈candidates (threshold T.a) T.route.length P.code := by
  obtain ⟨range,fit,_⟩ := Finset.mem_filter.mp hit
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Finset.mem_range.mp range), Bool.and_eq_true_iff.mpr ⟨fit,?_⟩⟩
  exact decide_eq_true ⟨P.maximal x hit,C13SmallCliqueChordCap.compatible T P.exists_edge hit,
    C13SmallCliqueChordCap.compatible T hit P.exists_edge⟩

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (P : Pick T) :
    G.edgeCountIn (pathSet T).toList≤T.route.length+
      (candidates (threshold T.a) T.route.length P.code).toFinset.card := by
  apply C13SmallCliqueChordCap.paidWith
  apply Finset.card_le_card
  exact fun _ hx=>List.mem_toFinset.mpr (allCandidates P hx)

theorem straight {n : Nat} {G : Graph n} (T : Triangular G) (empty : present T=∅) :
    G.edgeCountIn (pathSet T).toList≤T.route.length := by
  have h := C13SmallCliqueChordCap.paidWith T 0 (by rw [empty];simp)
  simpa only [Nat.add_zero] using h

#print axioms recruit
#print axioms paid
end Erdos556External.C13Order45MaxChord
