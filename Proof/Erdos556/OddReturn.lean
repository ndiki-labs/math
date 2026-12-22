module
import all Erdos556.OddWindows
import all Erdos556.Statement

namespace Erdos556.OddReturn

open OddWindows (Path TwoAttachments)

variable {V : Type u} {g : Nat}

def alternatingVertex (witness : Fin g → V) (anchor : Fin (g - 1) → V)
    (i : Fin (2*g-1)) : V :=
  if even : i.val % 2 = 0 then witness ⟨i.val/2, by omega⟩
  else anchor ⟨i.val/2, by omega⟩

/-- An order with real anchors and real edges. All capacities and the
    choice of the order are established by the caller. -/
structure ReservedChain (edge : V → V → Prop) (g : Nat) where
  witness : Fin g → V
  anchor : Fin (g-1) → V
  witnessesDistinct : Function.Injective witness
  anchorsDistinct : Function.Injective anchor
  disjoint : ∀ i j, witness i ≠ anchor j
  enter : ∀ i : Fin (g-1), edge (witness ⟨i.val, by omega⟩) (anchor i)
  leave : ∀ i : Fin (g-1), edge (anchor i) (witness ⟨i.val+1, by omega⟩)

def ReservedChain.path {edge : V → V → Prop} (chain : ReservedChain edge g) :
    Path edge (2*g-1) where
  vertex := alternatingVertex chain.witness chain.anchor
  injective := by
    intro i j same
    unfold alternatingVertex at same
    split at same <;> split at same
    · have e := congrArg Fin.val (chain.witnessesDistinct same)
      exact Fin.ext (by simp at e; omega)
    · exact False.elim (chain.disjoint _ _ same)
    · exact False.elim (chain.disjoint _ _ same.symm)
    · have e := congrArg Fin.val (chain.anchorsDistinct same)
      exact Fin.ext (by simp at e; omega)
  step := by
    intro i
    have hi := i.isLt
    by_cases even : i.val % 2 = 0
    · have nextOdd : (i.val+1) % 2 ≠ 0 := by omega
      have half : (i.val+1)/2 = i.val/2 := by omega
      simpa [alternatingVertex, even, nextOdd, half] using
        chain.enter ⟨i.val/2, by omega⟩
    · have nextEven : (i.val+1) % 2 = 0 := by omega
      have half : (i.val+1)/2 = i.val/2+1 := by omega
      simpa [alternatingVertex, even, nextEven, half] using
        chain.leave ⟨i.val/2, by omega⟩

theorem ReservedChain.first {edge : V → V → Prop} (chain : ReservedChain edge g)
    (positive : 0 < g) :
    chain.path.vertex ⟨0, by omega⟩ = chain.witness ⟨0, positive⟩ := by
  simp [ReservedChain.path, alternatingVertex]

theorem ReservedChain.last {edge : V → V → Prop} (chain : ReservedChain edge g)
    (positive : 0 < g) :
    chain.path.vertex ⟨2*g-2, by omega⟩ = chain.witness ⟨g-1, by omega⟩ := by
  have even : (2*g-2)%2 = 0 := by omega
  have half : (2*g-2)/2 = g-1 := by omega
  simp [ReservedChain.path, alternatingVertex, even, half]

def joinedVertex {q r : Nat} (left : Fin q → V) (right : Fin r → V)
    (i : Fin (q+r)) : V :=
  if before : i.val < q then left ⟨i.val, before⟩
  else right ⟨i.val-q, by omega⟩

/-- Close the two given simple paths with the two given edges, in the
    cyclic vertex convention of the master statement. -/
theorem closePaths {N q r : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (positiveLeft : 0 < q) (positiveRight : 0 < r)
    (left : Path (fun u v => colour u v = c) q)
    (right : Path (fun u v => colour u v = c) r)
    (disjoint : ∀ i j, left.vertex i ≠ right.vertex j)
    (exit : colour (left.vertex ⟨q-1, by omega⟩) (right.vertex ⟨0, positiveRight⟩) = c)
    (enter : colour (right.vertex ⟨r-1, by omega⟩) (left.vertex ⟨0, positiveLeft⟩) = c) :
    MonochromaticCycle (q+r) colour := by
  refine ⟨joinedVertex left.vertex right.vertex, ?_, c, ?_⟩
  · intro i j same
    unfold joinedVertex at same
    split at same <;> split at same
    · have eq := congrArg (fun x : Fin q => x.val) (left.injective same)
      exact Fin.ext eq
    · exact False.elim (disjoint _ _ same)
    · exact False.elim (disjoint _ _ same.symm)
    · have eq := congrArg Fin.val (right.injective same)
      exact Fin.ext (by simp at eq; omega)
  · intro i
    have hi := i.isLt
    by_cases inLeft : i.val < q
    · have modulo : (i.val+1) % (q+r) = i.val+1 := Nat.mod_eq_of_lt (by omega)
      by_cases nextLeft : i.val+1 < q
      · simpa [joinedVertex, next, modulo, inLeft, nextLeft] using
          left.step ⟨i.val, by omega⟩
      · have iLast : i.val = q-1 := by omega
        have rightFirst : i.val+1-q = 0 := by omega
        have leftIndex : (⟨i.val, inLeft⟩ : Fin q) = ⟨q-1, by omega⟩ := Fin.ext iLast
        have rightIndex : (⟨i.val+1-q, by omega⟩ : Fin r) = ⟨0, positiveRight⟩ :=
          Fin.ext rightFirst
        simpa only [joinedVertex, next, modulo, dite_eq_left inLeft, dite_eq_right nextLeft,
          leftIndex, rightIndex] using exit
    · by_cases wraps : i.val+1 = q+r
      · have zero : (i.val+1) % (q+r) = 0 := by rw [wraps, Nat.mod_self]
        have tail : i.val-q = r-1 := by omega
        simpa [joinedVertex, next, zero, inLeft, positiveLeft, tail] using enter
      · have modulo : (i.val+1) % (q+r) = i.val+1 := Nat.mod_eq_of_lt (by omega)
        have nextRight : ¬ i.val+1 < q := by omega
        have step : i.val+1-q = (i.val-q)+1 := by omega
        simpa [joinedVertex, next, modulo, inLeft, nextRight, step] using
          right.step ⟨i.val-q, by omega⟩

/-- A projected return still uses witnesses in the same family W and
    consumes actual anchors disjoint from the internal path. -/
structure ReturnFor {N q g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (inside : Path (fun u v => colour u v = c) q) (W : Fin g → Fin N) where
  chain : ReservedChain (fun u v => colour u v = c) g
  witnessesInFamily : ∀ i, ∃ j, chain.witness i = W j
  positiveWitnesses : 0 < g
  positivePath : 0 < q
  witnessFresh : ∀ i j, inside.vertex i ≠ chain.witness j
  anchorFresh : ∀ i j, inside.vertex i ≠ chain.anchor j
  exit : colour (inside.vertex ⟨q-1, by omega⟩)
    (chain.witness ⟨0, positiveWitnesses⟩) = c
  enter : colour (chain.witness ⟨g-1, by omega⟩)
    (inside.vertex ⟨0, positivePath⟩) = c

/-- A path of D edges and a realised return with g witnesses give
    the exact odd cycle. Both end edges are part of the data. -/
theorem ReturnFor.closeOdd {N D g m : Nat} {colour : EdgeColouring N} {c : Fin 3}
    {inside : Path (fun u v => colour u v = c) (D+1)} {W : Fin g → Fin N}
    (back : ReturnFor colour c inside W) (exactLength : D+2*g = 2*m+1) :
    MonochromaticCycle (2*m+1) colour := by
  have positive : 0 < g := back.positiveWitnesses
  have disjoint : ∀ i j, inside.vertex i ≠ back.chain.path.vertex j := by
    intro i j
    change inside.vertex i ≠ alternatingVertex back.chain.witness back.chain.anchor j
    unfold alternatingVertex
    split
    · exact back.witnessFresh _ _
    · exact back.anchorFresh _ _
  have exit : colour (inside.vertex ⟨D, by omega⟩)
      (back.chain.path.vertex ⟨0, by omega⟩) = c := by
    rw [back.chain.first positive]
    exact back.exit
  have enter : colour (back.chain.path.vertex ⟨2*g-2, by omega⟩)
      (inside.vertex ⟨0, by omega⟩) = c := by
    rw [back.chain.last positive]
    exact back.enter
  have size : (D+1)+(2*g-1) = 2*m+1 := by omega
  have tail : 2*g-1-1 = 2*g-2 := by omega
  rw [← size]
  exact closePaths colour c (by omega) (by omega) inside back.chain.path disjoint
    (by simpa using exit) (by simpa only [tail] using enter)

/-- Discharge the failed-window premise from actual available returns
    and the absence of the target cycle. The caller supplies those
    returns for the windows whose ends are both admissible. -/
theorem failedWindowsOfReturns {N q D g m : Nat} {colour : EdgeColouring N}
    (c : Fin 3) (p : Path (fun u v => colour u v = c) q) (W : Fin g → Fin N)
    (exactLength : D+2*g = 2*m+1)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (returns : ∀ i : Fin (q-D),
      TwoAttachments (fun u v => colour u v = c) W (p.vertex (OddWindows.left i)) →
      TwoAttachments (fun u v => colour u v = c) W (p.vertex (OddWindows.right i)) →
      Nonempty (ReturnFor colour c (p.window (D := D) i) W)) :
    ∀ i : Fin (q-D),
      ¬ (TwoAttachments (fun u v => colour u v = c) W (p.vertex (OddWindows.left i)) ∧
        TwoAttachments (fun u v => colour u v = c) W (p.vertex (OddWindows.right i))) := by
  intro i both
  obtain ⟨back⟩ := returns i both.1 both.2
  exact cycleFree (back.closeOdd exactLength)

theorem redAnchorsOfCycleFree {N q D g m : Nat} {colour : EdgeColouring N}
    (red green : Fin 3) (p : Path (fun u v => colour u v = green) q) (W : Fin g → Fin N)
    (window : D < q) (short : q ≤ 2*D) (witnesses : 0 < g)
    (exactLength : D+2*g = 2*m+1)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (returns : ∀ i : Fin (q-D),
      TwoAttachments (fun u v => colour u v = green) W (p.vertex (OddWindows.left i)) →
      TwoAttachments (fun u v => colour u v = green) W (p.vertex (OddWindows.right i)) →
      Nonempty (ReturnFor colour green (p.window (D := D) i) W))
    (cut : ∀ j k, colour (p.vertex j) (W k) = red ∨ colour (p.vertex j) (W k) = green)
    (reserved : Fin N → Prop) (fresh : ∀ j, ¬ reserved (p.vertex j)) :
    ∃ anchors : Fin (q-D) → Fin N,
      Function.Injective anchors ∧
      (∀ i, ¬ TwoAttachments (fun u v => colour u v = green) W (anchors i)) ∧
      (∀ i, ∃ exceptional : Fin g, ∀ k, k ≠ exceptional → colour (anchors i) (W k) = red) ∧
      (∀ i, ¬ reserved (anchors i)) ∧
      (∀ i, anchors i = (p.window (D := D) i).vertex ⟨0, by omega⟩ ∨
        anchors i = (p.window (D := D) i).vertex ⟨D, by omega⟩) :=
  OddWindows.failedDominantWindows_redFans p window short witnesses
    (fun u v => colour u v = red) W cut
    (failedWindowsOfReturns green p W exactLength cycleFree returns) reserved fresh

end Erdos556.OddReturn
