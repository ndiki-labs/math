module
import all Erdos556.CyclicOpening
import all Erdos556.Statement

/-! Christian Hissibini, private #556 formalization.
Source r85 / threshold 798: a block of seven consecutive pivots suffices
to open a cyclic witness order at arbitrary prescribed distinct witnesses.
Five interior pivots avoid the four ends of the cut paths. The bypass is
derived from the two actual neighbouring pivots, not assumed separately.
-/
namespace Erdos556.SevenPivotOrder

open Erdos556Splices
open OddWindows (Path)

def cycleRelation {g : Nat} (W : Fin g → V) (x y : V) : Prop :=
  ∃ i, W i=x ∧ W (next i)=y

theorem next_injective (g : Nat) : Function.Injective (@next g) := by
  intro i j equal
  apply Fin.ext
  have eq := congrArg Fin.val equal
  have hi := i.isLt
  have hj := j.isLt
  dsimp [next] at eq
  by_cases lastI : i.val+1=g
  · rw [lastI, Nat.mod_self] at eq
    by_cases lastJ : j.val+1=g
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)] at eq
      omega
  · rw [Nat.mod_eq_of_lt (by omega)] at eq
    by_cases lastJ : j.val+1=g
    · rw [lastJ, Nat.mod_self] at eq
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at eq
      omega

theorem next_of_not_last {g i : Nat} (room : i+1 < g) :
    next (⟨i, by omega⟩ : Fin g) = ⟨i+1, room⟩ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt room

theorem chain_of_steps {edge : V → V → Prop} (xs : List V)
    (steps : ∀ i (hi : i+1 < xs.length),
      edge (xs[i]'(by omega)) (xs[i+1]'hi)) : Chain edge xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .single x
    | cons y ys =>
      refine .cons (steps 0 (by simp)) (ih ?_)
      intro i hi
      have step := steps (i+1) (by simpa using hi)
      simpa using step

theorem cycleList_simple {g : Nat} (W : Fin g → V) (injective : Function.Injective W) :
    Simple (cycleRelation W) (List.ofFn W) := by
  constructor
  · apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have same : (⟨i, by simpa using hi⟩ : Fin g) = ⟨j, by simpa using hj⟩ :=
      injective (by simpa using eq)
    exact congrArg Fin.val same
  · apply chain_of_steps
    intro i hi
    have room : i+1 < g := by simpa using hi
    refine ⟨⟨i, by omega⟩, ?_, ?_⟩
    · simp
    · rw [next_of_not_last room]
      simp

theorem cycleList_ends {g : Nat} (W : Fin g → V) (positive : 0 < g) :
    (List.ofFn W).head?=some (W ⟨0, positive⟩) ∧
    (List.ofFn W).getLast?=some (W ⟨g-1, by omega⟩) ∧
    cycleRelation W (W ⟨g-1, by omega⟩) (W ⟨0, positive⟩) := by
  refine ⟨?_, ?_, ⟨⟨g-1, by omega⟩, rfl, ?_⟩⟩
  · rw [List.head?_eq_getElem?]
    simp [positive]
  · rw [List.getLast?_eq_getElem?]
    simp [show g-1<g by omega]
  · congr 1
    apply Fin.ext
    simp [next, show g-1+1=g by omega]

/-- A genuine seven-pivot block, with the actual cyclic transition links,
constructs a simple indexed order at any prescribed distinct witnesses.
There is no supplied cut decomposition and no supplied bypass edge.
-/
theorem openSevenBlock {g : Nat} (edge : V → V → Prop)
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (W : Fin g → V) (injective : Function.Injective W)
    (transitions : ∀ i, edge (W i) (W (next i)))
    (k : Nat) (blockRoom : k+7 ≤ g)
    (pivots : ∀ (i j : Fin g), k ≤ i.val → i.val < k+7 → i ≠ j → edge (W i) (W j))
    (u v : Fin g) (different : u ≠ v) :
    ∃ order : Path edge g,
      order.vertex ⟨0, by omega⟩=W u ∧ order.vertex ⟨g-1, by omega⟩=W v ∧
      (∀ i, ∃ j, order.vertex i=W j) := by
  have positive : 0 < g := by omega
  let candidateIndex : Fin 5 → Fin g := fun i => ⟨k+1+i.val, by have := i.isLt; omega⟩
  let candidates := List.ofFn (W ∘ candidateIndex)
  have candidateInjective : Function.Injective (W ∘ candidateIndex) := by
    intro i j equal
    have eq := congrArg Fin.val (injective equal)
    exact Fin.ext (by dsimp [candidateIndex] at eq; omega)
  have candidateDistinct : candidates.Nodup := by
    exact (cycleList_simple (W ∘ candidateIndex) candidateInjective).1
  have candidateMember : candidates ⊆ List.ofFn W := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact List.mem_ofFn.mpr ⟨candidateIndex i, rfl⟩
  have links : ∀ z ∈ candidates, ∀ x ∈ List.ofFn W, z ≠ x → edge z x := by
    intro z hz x hx different
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact pivots (candidateIndex i) j (by dsimp [candidateIndex]; omega)
      (by dsimp [candidateIndex]; have := i.isLt; omega)
      (by intro eq; exact different (congrArg W eq))
  have bypass : ∀ z ∈ candidates, ∀ x y,
      cycleRelation W x z → cycleRelation W z y → x ≠ y → edge x y := by
    intro z hz x y into out different
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    let before : Fin g := ⟨k+i.val, by have := i.isLt; omega⟩
    let after : Fin g := ⟨k+i.val+2, by have := i.isLt; omega⟩
    have nextBefore : next before=candidateIndex i := by
      apply Fin.ext
      dsimp [next, before, candidateIndex]
      rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    have nextPivot : next (candidateIndex i)=after := by
      apply Fin.ext
      dsimp [next, after, candidateIndex]
      rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    obtain ⟨r, rx, rp⟩ := into
    obtain ⟨s, ps, sy⟩ := out
    have rEq : r=before := next_injective g ((injective rp).trans nextBefore.symm)
    have sEq : s=candidateIndex i := injective ps
    have xEq : x=W before := by simpa [rEq] using rx.symm
    have yEq : y=W after := by simpa [sEq, nextPivot] using sy.symm
    rw [xEq, yEq]
    exact pivots before after (by dsimp [before]; omega)
      (by dsimp [before]; have := i.isLt; omega)
      (by intro same; exact different (xEq.trans ((congrArg W same).trans yEq.symm)))
  have ends := cycleList_ends W positive
  have preserve : ∀ {x y}, cycleRelation W x y → edge x y := by
    rintro x y ⟨i, rfl, rfl⟩
    exact transitions i
  obtain ⟨opened, simple, first, last, family⟩ := CyclicOpening.openCycle
    symmetric preserve (List.ofFn W) candidates (W ⟨0, positive⟩) (W ⟨g-1, by omega⟩)
    (W u) (W v) (cycleList_simple W injective) ends.1 ends.2.1 ends.2.2
    (List.mem_ofFn.mpr ⟨u, rfl⟩) (List.mem_ofFn.mpr ⟨v, rfl⟩)
    (fun eq => different (injective eq)) candidateDistinct (by simp [candidates])
    candidateMember links bypass
  have size : opened.length=g := by simpa using family.length_eq
  exact ⟨IndexedPaths.ofList opened simple size,
    IndexedPaths.ofList_first _ _ _ positive _ first,
    IndexedPaths.ofList_last _ _ _ positive _ last,
    IndexedPaths.ofList_inFamily _ _ _ W family⟩

def pivotIndex {g : Nat} (k : Nat) (room : k+7 ≤ g) (i : Fin 3) : Fin g :=
  ⟨k+1+2*i.val, by have := i.isLt; omega⟩

def beforeIndex {g : Nat} (k : Nat) (room : k+7 ≤ g) (i : Fin 3) : Fin g :=
  ⟨k+2*i.val, by have := i.isLt; omega⟩

def afterIndex {g : Nat} (k : Nat) (room : k+7 ≤ g) (i : Fin 3) : Fin g :=
  ⟨k+2+2*i.val, by have := i.isLt; omega⟩

/-- The three spaced interior positions avoid two incoming cut pairs.
Their successors cannot wrap around, since they stay inside the seven block.
-/
theorem threeSpacedAvoidCuts {g : Nat} (k : Nat) (room : k+7 ≤ g) (a b : Nat) :
    ∃ i : Fin 3,
      (pivotIndex k room i).val ≠ a ∧ (pivotIndex k room i).val+1 ≠ a ∧
      (pivotIndex k room i).val ≠ b ∧ (pivotIndex k room i).val+1 ≠ b := by
  by_cases h0 : k+1 ≠ a ∧ k+2 ≠ a ∧ k+1 ≠ b ∧ k+2 ≠ b
  · exact ⟨0, by simpa [pivotIndex] using h0⟩
  by_cases h1 : k+3 ≠ a ∧ k+4 ≠ a ∧ k+3 ≠ b ∧ k+4 ≠ b
  · exact ⟨1, by simpa [pivotIndex] using h1⟩
  exact ⟨2, by dsimp [pivotIndex]; omega⟩

/-- Source-exact reserve interface: only the THREE spaced pivots need links
to all other witnesses; only their THREE old-neighbour bypass pairs need
additional links. This matches 3(g-1) ordinary and 3 pivot-pair bad events.
No five-pivot reserve enlargement is used.
-/
theorem openThreeSpacedPivots {g : Nat} (edge : V → V → Prop)
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (W : Fin g → V) (injective : Function.Injective W)
    (transitions : ∀ i, edge (W i) (W (next i)))
    (k : Nat) (room : k+7 ≤ g)
    (pivotLinks : ∀ (i : Fin 3) (j : Fin g), pivotIndex k room i ≠ j →
      edge (W (pivotIndex k room i)) (W j))
    (bypassLinks : ∀ i : Fin 3, edge (W (beforeIndex k room i)) (W (afterIndex k room i)))
    (u v : Fin g) (different : u ≠ v) :
    ∃ order : Path edge g,
      order.vertex ⟨0, by omega⟩=W u ∧ order.vertex ⟨g-1, by omega⟩=W v ∧
      (∀ i, ∃ j, order.vertex i=W j) := by
  have positive : 0 < g := by omega
  obtain ⟨i, notU, notNextU, notV, notNextV⟩ := threeSpacedAvoidCuts k room u.val v.val
  let pivot := pivotIndex k room i
  let before := beforeIndex k room i
  let after := afterIndex k room i
  have nextBefore : next before=pivot := by
    apply Fin.ext
    dsimp [next, before, pivot, beforeIndex, pivotIndex]
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have nextPivot : next pivot=after := by
    apply Fin.ext
    dsimp [next, after, pivot, afterIndex, pivotIndex]
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have incomingFresh (t : Fin g) (avoid : pivot.val+1 ≠ t.val) :
      ∀ x, cycleRelation W x (W t) → W pivot ≠ x := by
    rintro x ⟨r, rx, rt⟩ equal
    have rEq : r=pivot := injective (rx.trans equal.symm)
    have nextEq : next pivot=t := by simpa [rEq] using injective rt
    have value := congrArg Fin.val (nextPivot.symm.trans nextEq)
    dsimp [after, afterIndex] at value
    apply avoid
    dsimp [pivot, pivotIndex]
    omega
  have bypass : ∀ x y, cycleRelation W x (W pivot) → cycleRelation W (W pivot) y →
      x ≠ y → edge x y := by
    rintro x y ⟨r, rx, rp⟩ ⟨s, ps, sy⟩ _
    have rEq : r=before := next_injective g ((injective rp).trans nextBefore.symm)
    have sEq : s=pivot := injective ps
    have xEq : x=W before := by simpa [rEq] using rx.symm
    have yEq : y=W after := by simpa [sEq, nextPivot] using sy.symm
    rw [xEq, yEq]
    exact bypassLinks i
  have links : ∀ x ∈ List.ofFn W, W pivot ≠ x → edge (W pivot) x := by
    intro x hx ne
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact pivotLinks i j (fun eq => ne (congrArg W eq))
  have preserve : ∀ {x y}, cycleRelation W x y → edge x y := by
    rintro x y ⟨j, rfl, rfl⟩
    exact transitions j
  have ends := cycleList_ends W positive
  obtain ⟨opened, simple, first, last, family⟩ := CyclicOpening.openCycleAtPivot
    symmetric preserve (List.ofFn W) (W ⟨0, positive⟩) (W ⟨g-1, by omega⟩)
    (W u) (W v) (W pivot) (cycleList_simple W injective) ends.1 ends.2.1 ends.2.2
    (List.mem_ofFn.mpr ⟨u, rfl⟩) (List.mem_ofFn.mpr ⟨v, rfl⟩)
    (fun eq => different (injective eq)) (List.mem_ofFn.mpr ⟨pivot, rfl⟩)
    (fun eq => notU (congrArg Fin.val (injective eq)))
    (fun eq => notV (congrArg Fin.val (injective eq)))
    (incomingFresh u notNextU) (incomingFresh v notNextV) links bypass
  have size : opened.length=g := by simpa using family.length_eq
  exact ⟨IndexedPaths.ofList opened simple size,
    IndexedPaths.ofList_first _ _ _ positive _ first,
    IndexedPaths.ofList_last _ _ _ positive _ last,
    IndexedPaths.ofList_inFamily _ _ _ W family⟩

end Erdos556.SevenPivotOrder
