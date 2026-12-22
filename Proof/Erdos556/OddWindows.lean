module
import Std

/-!
Private work directed by Christian Hissibini.
Source r85: IMPAIRS-HALL-FERMETURE-UNIFORME.md, section
« Les quatre fenêtres à longueur variable »; transported by
IMPAIRS-BLOC2-COUPLAGE-DES-ORDRES.md, section
« Accorder la longueur du retour aux ancres disponibles ».

This module constructs windows and distinct failed-end anchors on an ACTUAL
simple path. It does not recruit the path (FLPS), prove failure of all returns,
or identify a bad endpoint with B, F, or U. Those are explicit caller premises.
-/
namespace Erdos556.OddWindows

variable {V : Type u} {q D g : Nat} {edge pathEdge green : V → V → Prop}

/-- A path with q vertices, hence q-1 edges. Endpoints may have chords. -/
structure Path (edge : V → V → Prop) (q : Nat) where
  vertex : Fin q → V
  injective : Function.Injective vertex
  step : ∀ j : Fin (q-1),
    edge (vertex ⟨j.val, by omega⟩) (vertex ⟨j.val+1, by omega⟩)

def left (i : Fin (q-D)) : Fin q := ⟨i.val, by omega⟩
def right (i : Fin (q-D)) : Fin q := ⟨i.val+D, by omega⟩

/-- All 2(q-D) endpoints are distinct across distinct windows.
The upper bound q ≤ 2D is indispensable. -/
theorem endpointPairs_disjoint (hshort : q ≤ 2*D)
    {i j : Fin (q-D)} (different : i ≠ j) :
    left (D := D) i ≠ left j ∧ left i ≠ right j ∧
      right i ≠ left j ∧ right (D := D) i ≠ right j := by
  have hij : i.val ≠ j.val := fun h => different (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have e := congrArg Fin.val h <;> simp only [left, right] at e <;> omega

/-- Every window is itself a simple path with exactly D edges. -/
def Path.window (p : Path edge q) (i : Fin (q-D)) : Path edge (D+1) where
  vertex j := p.vertex ⟨i.val+j.val, by omega⟩
  injective := by
    intro j k equal
    have e := congrArg Fin.val (p.injective equal)
    apply Fin.ext
    simpa using Nat.add_left_cancel e
  step := by
    intro j
    have h := p.step ⟨i.val+j.val, by omega⟩
    simpa [Nat.add_assoc] using h

theorem Path.window_ends (p : Path edge q) (i : Fin (q-D)) :
    (p.window (D := D) i).vertex ⟨0, by omega⟩ = p.vertex (left i) ∧
    (p.window (D := D) i).vertex ⟨D, by omega⟩ = p.vertex (right i) := by
  simp [Path.window, left, right]

/-- Pick one bad endpoint, with no enumeration of graphs or colourings. -/
def badIndex (good : V → Prop) [DecidablePred good] (v : Fin q → V)
    (i : Fin (q-D)) : Fin q :=
  if good (v (left i)) then right i else left i

/-- The graph-theoretic charge of failed windows. Every failed window
provides a distinct actual vertex, attached to the prescribed anchor b by
the opposite relation and outside every caller-reserved set.

`bad_attach` is the unproved recruitment/classification interface: failure
of endpoint admissibility must imply the asserted opposite-colour edge.
It must be instantiated from the return construction, never assumed silently.
-/
theorem failedWindows_oppositeAnchors
    (p : Path pathEdge q) (hwindow : D < q) (hshort : q ≤ 2*D)
    (good : V → Prop) [DecidablePred good]
    (failed : ∀ i : Fin (q-D),
      ¬ (good (p.vertex (left i)) ∧ good (p.vertex (right i))))
    (oppositeEdge : V → V → Prop) (b : V)
    (bad_attach : ∀ j, ¬ good (p.vertex j) → oppositeEdge b (p.vertex j))
    (reserved : V → Prop) (fresh : ∀ j, ¬ reserved (p.vertex j)) :
    ∃ anchors : Fin (q-D) → V,
      Function.Injective anchors ∧
      (∀ i, ¬ good (anchors i)) ∧
      (∀ i, oppositeEdge b (anchors i)) ∧
      (∀ i, ¬ reserved (anchors i)) ∧
      (∀ i, anchors i = (p.window (D := D) i).vertex ⟨0, by omega⟩ ∨
        anchors i = (p.window (D := D) i).vertex ⟨D, by omega⟩) ∧
      0 < q-D := by
  let index := badIndex good p.vertex (D := D)
  have bad (i) : ¬ good (p.vertex (index i)) := by
    dsimp [index, badIndex]
    split
    · intro hr
      exact failed i ⟨by assumption, hr⟩
    · assumption
  refine ⟨fun i => p.vertex (index i), ?_, bad, ?_, ?_, ?_, by omega⟩
  · intro i j equal
    have same := p.injective equal
    by_cases eqIJ : i = j
    · exact eqIJ
    have different : i ≠ j := eqIJ
    obtain ⟨ll, lr, rl, rr⟩ := endpointPairs_disjoint hshort different
    dsimp [index, badIndex] at same
    split at same <;> split at same
    · exact False.elim (rr same)
    · exact False.elim (rl same)
    · exact False.elim (lr same)
    · exact False.elim (ll same)
  · intro i
    exact bad_attach (index i) (bad i)
  · intro i
    exact fresh (index i)
  · intro i
    have ends := p.window_ends i
    dsimp [index, badIndex]
    split
    · exact Or.inr ends.2.symm
    · exact Or.inl ends.1.symm

/-- The initial B-class in the source: at least two green attachments is
the sufficient endpoint condition used by the dominant return. -/
def TwoAttachments (green : V → V → Prop) (w : Fin g → V) (x : V) : Prop :=
  ∃ j k, j ≠ k ∧ green x (w j) ∧ green x (w k)

/-- At most one green attachment in a red-green cut leaves a red fan
to all witnesses except at most one. No degree count is postulated. -/
theorem redFan_of_not_two (hg : 0 < g)
    (red green : V → V → Prop) (w : Fin g → V) (x : V)
    (cut : ∀ j, red x (w j) ∨ green x (w j))
    (bad : ¬ TwoAttachments green w x) :
    ∃ exceptional : Fin g, ∀ j, j ≠ exceptional → red x (w j) := by
  by_cases anyGreen : ∃ k, green x (w k)
  · obtain ⟨k, hk⟩ := anyGreen
    refine ⟨k, ?_⟩
    intro j different
    rcases cut j with r | gr
    · exact r
    · exact False.elim (bad ⟨j, k, different, gr, hk⟩)
  · refine ⟨⟨0, hg⟩, ?_⟩
    intro j _
    rcases cut j with r | gr
    · exact r
    · exact False.elim (anyGreen ⟨j, gr⟩)

/-- Concrete first-window transfer in the J-return: failed dominant
windows on a supplied green path recruit q-D DISTINCT B-anchors, and
derive their red fans to W from the red-green cut.

Unproved source premise: `failed` must follow from an actual green
return with prescribed ends, disjoint reserves and no target odd cycle.
The existence of the green path remains the FLPS obligation.
-/
theorem failedDominantWindows_redFans
    (p : Path green q) (hwindow : D < q) (hshort : q ≤ 2*D)
    (hg : 0 < g) (red : V → V → Prop) (w : Fin g → V)
    (cut : ∀ j k, red (p.vertex j) (w k) ∨ green (p.vertex j) (w k))
    (failed : ∀ i : Fin (q-D),
      ¬ (TwoAttachments green w (p.vertex (left i)) ∧
        TwoAttachments green w (p.vertex (right i))))
    (reserved : V → Prop) (fresh : ∀ j, ¬ reserved (p.vertex j)) :
    ∃ anchors : Fin (q-D) → V,
      Function.Injective anchors ∧
      (∀ i, ¬ TwoAttachments green w (anchors i)) ∧
      (∀ i, ∃ exceptional : Fin g, ∀ k, k ≠ exceptional → red (anchors i) (w k)) ∧
      (∀ i, ¬ reserved (anchors i)) ∧
      (∀ i, anchors i = (p.window (D := D) i).vertex ⟨0, by omega⟩ ∨
        anchors i = (p.window (D := D) i).vertex ⟨D, by omega⟩) := by
  classical
  let good := TwoAttachments green w
  let fan : V → V → Prop := fun _ x =>
    ∃ exceptional : Fin g, ∀ k, k ≠ exceptional → red x (w k)
  obtain ⟨anchors, inj, bad, fans, unused, ends, _⟩ :=
    failedWindows_oppositeAnchors p hwindow hshort good failed fan (p.vertex ⟨0, by omega⟩)
      (fun j bad => redFan_of_not_two hg red green w (p.vertex j) (cut j) bad)
      reserved fresh
  exact ⟨anchors, inj, bad, fans, unused, ends⟩

end Erdos556.OddWindows
