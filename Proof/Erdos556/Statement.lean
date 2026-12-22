module
import Std

namespace Erdos556

abbrev EdgeColouring (N : Nat) := Fin N → Fin N → Fin 3

def next (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- An exact simple cycle; the last index requires the closing edge.
No condition forbids chords. -/
def MonochromaticCycle (n : Nat) (colour : EdgeColouring N) : Prop :=
  ∃ vertices : Fin n → Fin N, Function.Injective vertices ∧
    ∃ c : Fin 3, ∀ i, colour (vertices i) (vertices (next i)) = c

def RamseyProperty (n N : Nat) : Prop :=
  ∀ colour : EdgeColouring N,
    (∀ u v, colour u v = colour v u) → MonochromaticCycle n colour

/-- Goal only: there is deliberately no theorem or axiom asserting this. -/
def MasterStatement : Prop := ∀ n : Nat, 4 ≤ n → RamseyProperty n (4*n-3)

/-- A two-element subset of Fin N is represented uniquely in increasing order. -/
abbrev Edge (N : Nat) := {p : Fin N × Fin N // p.1 < p.2}

def edgeColour (chi : Edge N → Fin 3) (u v : Fin N) : Fin 3 :=
  if h : u < v then chi ⟨(u,v), h⟩
  else if h' : v < u then chi ⟨(v,u), h'⟩ else 0

theorem edgeColour_symmetric (chi : Edge N → Fin 3) (u v : Fin N) :
    edgeColour chi u v = edgeColour chi v u := by
  by_cases h : u < v
  · have h' : ¬ v < u := by omega
    simp [edgeColour, h, h']
  · by_cases h' : v < u
    · simp [edgeColour, h, h']
    · simp [edgeColour, h, h']

/-- Appendix A's quantified statement, using canonical two-element subsets. -/
def AnnexA (n N : Nat) : Prop :=
  ∀ chi : Edge N → Fin 3, MonochromaticCycle n (edgeColour chi)

theorem next_ne (hn : 2 ≤ n) (i : Fin n) : i ≠ next i := by
  intro h
  have e := congrArg Fin.val h
  dsimp [next] at e
  have hi := i.isLt
  by_cases last : i.val+1 = n
  · rw [last, Nat.mod_self] at e
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- Proved semantic conformance; it supplies no Ramsey upper bound. -/
theorem annexA_iff_ramseyProperty (hn : 2 ≤ n) : AnnexA n N ↔ RamseyProperty n N := by
  constructor
  · intro annex colour symmetric
    let chi : Edge N → Fin 3 := fun e => colour e.val.1 e.val.2
    obtain ⟨v, inj, c, hc⟩ := annex chi
    refine ⟨v, inj, c, ?_⟩
    intro i
    have different : v i ≠ v (next i) := fun h => next_ne hn i (inj h)
    have eqc : edgeColour chi (v i) (v (next i)) = colour (v i) (v (next i)) := by
      unfold edgeColour
      split
      · rfl
      · split
        · exact symmetric _ _
        · omega
    exact eqc.symm.trans (hc i)
  · intro ramsey chi
    exact ramsey (edgeColour chi) (edgeColour_symmetric chi)

end Erdos556
