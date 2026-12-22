module
import all Erdos556.TracedOpening

/-! Private #556, Christian Hissibini.
The source-exact three spaced candidates and the actual cyclic order produce
a trace with exactly three replacement pairs. Cut ends are recruited from
the cycle; no cut decomposition or transition anchors are assumed here.
-/
namespace Erdos556.ThreePivotTrace

open OddWindows SevenPivotOrder TracedOpening

theorem open_three_traced {V : Type u} {g : Nat}
    (W : Fin g → V) (injective : Function.Injective W)
    (k : Nat) (room : k+7 ≤ g) (u v : Fin g) (different : u ≠ v) :
    ∃ (i : Fin 3) (a b : Fin g)
      (order : Path (Trace (cycleRelation W) (W a) (W b)
        (W (pivotIndex k room i)) (W (beforeIndex k room i))
        (W (afterIndex k room i))) g),
      pivotIndex k room i ≠ a ∧ pivotIndex k room i ≠ b ∧ a ≠ b ∧
      cycleRelation W (W a) (W v) ∧ cycleRelation W (W b) (W u) ∧
      order.vertex ⟨0, by omega⟩=W u ∧
      order.vertex ⟨g-1, by omega⟩=W v ∧
      (∀ j, ∃ l, order.vertex j=W l) := by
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
  have neighbours : ∀ x y, cycleRelation W x (W pivot) →
      cycleRelation W (W pivot) y → x=W before ∧ y=W after := by
    rintro x y ⟨r, rx, rp⟩ ⟨s, ps, sy⟩
    have rEq : r=before := next_injective g ((injective rp).trans nextBefore.symm)
    have sEq : s=pivot := injective ps
    exact ⟨by simpa [rEq] using rx.symm,
      by simpa [sEq, nextPivot] using sy.symm⟩
  have ends := cycleList_ends W positive
  obtain ⟨a, b, opened, incomingV, incomingU, notA, notB, ab,
    simple, first, last, family⟩ := openCycleTraced (List.ofFn W)
      (W ⟨0, positive⟩) (W ⟨g-1, by omega⟩) (W u) (W v)
      (W pivot) (W before) (W after) (cycleList_simple W injective)
      ends.1 ends.2.1 ends.2.2 (List.mem_ofFn.mpr ⟨u, rfl⟩)
      (List.mem_ofFn.mpr ⟨v, rfl⟩) (fun eq => different (injective eq))
      (List.mem_ofFn.mpr ⟨pivot, rfl⟩)
      (fun eq => notU (congrArg Fin.val (injective eq)))
      (fun eq => notV (congrArg Fin.val (injective eq)))
      (incomingFresh u notNextU) (incomingFresh v notNextV) neighbours
  obtain ⟨aIndex, aEq, av⟩ := incomingV
  obtain ⟨bIndex, bEq, bu⟩ := incomingU
  subst a
  subst b
  have size : opened.length=g := by simpa using family.length_eq
  refine ⟨i, aIndex, bIndex, IndexedPaths.ofList opened simple size,
    (fun eq => notA (congrArg W eq)), (fun eq => notB (congrArg W eq)),
    (fun eq => ab (congrArg W eq)), ⟨aIndex, rfl, av⟩, ⟨bIndex, rfl, bu⟩,
    IndexedPaths.ofList_first _ _ _ positive _ first,
    IndexedPaths.ofList_last _ _ _ positive _ last,
    IndexedPaths.ofList_inFamily _ _ _ W family⟩

end Erdos556.ThreePivotTrace
