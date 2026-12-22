module
import all Erdos556.CommonNeighbourPools
import all Erdos556.SevenPivotOrder

/-! Private #556, Christian Hissibini.
Recruit the old weak-transition anchors BEFORE the common reserve/path.
Only a bounded injective family covering all weak steps is supplied. Actual
codegrees come from high-degree endpoints on the full real cut, not from a
restricted witness view. The weak-family/path-cover recruitment remains open.
-/
namespace Erdos556.OldAnchorRecruitment

open CommonNeighbourPools SevenPivotOrder

theorem allocate_indexed {V : Type u} {g t : Nat}
    (indices : Fin t → Fin g) (_indexDistinct : Function.Injective indices)
    (choices : Fin t → List V) (distinct : ∀ i, (choices i).Nodup)
    (enough : ∀ i, t ≤ (choices i).length) :
    ∃ (banned : List V) (base : Fin g → Option V),
      banned.Nodup ∧ banned.length=t ∧
      (∀ i j x, base i=some x → base j=some x → i=j) ∧
      (∀ i x, base i=some x → x ∈ banned) ∧
      (∀ i x, base i=some x → ∃ j, indices j=i ∧ x ∈ choices j) ∧
      (∀ i, base i=none ↔ ∀ j, indices j ≠ i) := by
  classical
  obtain ⟨anchors, anchorDistinct, chosen⟩ := DistinctRepresentatives.select t choices distinct enough
  let base : Fin g → Option V := fun i =>
    if found : ∃ j, indices j=i then some (anchors found.choose) else none
  let banned := List.ofFn anchors
  have sound (i : Fin g) (x : V) (h : base i=some x) :
      ∃ j, indices j=i ∧ anchors j=x := by
    dsimp [base] at h
    split at h
    · rename_i found
      exact ⟨found.choose, found.choose_spec, Option.some.inj h⟩
    · contradiction
  refine ⟨banned, base, (cycleList_simple anchors anchorDistinct).1,
    List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · intro i j x hi hj
    obtain ⟨r, ri, rx⟩ := sound i x hi
    obtain ⟨s, sj, sx⟩ := sound j x hj
    have same := anchorDistinct (rx.trans sx.symm)
    exact ri.symm.trans ((congrArg indices same).trans sj)
  · intro i x h
    obtain ⟨j, _, equal⟩ := sound i x h
    exact List.mem_ofFn.mpr ⟨j, equal⟩
  · intro i x h
    obtain ⟨j, member, equal⟩ := sound i x h
    exact ⟨j, member, by simpa [equal] using chosen j⟩
  · intro i
    constructor
    · intro h j equal
      dsimp [base] at h
      have found : ∃ j, indices j=i := ⟨j, equal⟩
      rw [dite_eq_left found] at h
      contradiction
    · intro absent
      dsimp [base]
      rw [dite_eq_right (by intro found; obtain ⟨j, equal⟩ := found; exact absent j equal)]

theorem recruit_old_anchors {N g t : Nat} (m q : Nat) (lower : 798 ≤ m)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (W : Fin g → Fin N)
    (majority : ∀ i, vertices.length ≤ 2*(neighbours vertices colour c (W i)).length)
    (high : Fin g → Prop)
    (highDegree : ∀ i, high i → 2000*(neighbours vertices colour c (W i)).length >
      1000*vertices.length+740*m)
    (weak : Fin t → Fin g) (weakDistinct : Function.Injective weak) (budget : t ≤ 134)
    (incident : ∀ j, high (weak j) ∨ high (next (weak j)))
    (coverage : ∀ i, (common vertices colour c (W i) (W (next i))).length < q+(g-1) →
      ∃ j, weak j=i) :
    ∃ (banned : List (Fin N)) (base : Fin g → Option (Fin N)),
      banned.Nodup ∧ banned.length ≤ 134 ∧
      (∀ i j x, base i=some x → base j=some x → i=j) ∧
      (∀ i x, base i=some x → x ∈ banned) ∧
      (∀ i x, base i=some x → x ∈ common vertices colour c (W i) (W (next i))) ∧
      (∀ i, base i=none → q+(g-1) ≤ (common vertices colour c (W i) (W (next i))).length) := by
  let choices := fun j : Fin t => common vertices colour c (W (weak j)) (W (next (weak j)))
  have enough : ∀ j, t ≤ (choices j).length := by
    intro j
    have codegree : 370*m/1000+1 ≤ (choices j).length := by
      rcases incident j with left | right
      · have h := one_pivot_codegree vertices colour c (W (weak j)) (W (next (weak j)))
          370 m (by have h := highDegree _ left; omega) (majority _)
        simpa [choices] using h
      · have h := one_pivot_codegree vertices colour c (W (next (weak j))) (W (weak j))
          370 m (by have h := highDegree _ right; omega) (majority _)
        have same : common vertices colour c (W (next (weak j))) (W (weak j))=
            common vertices colour c (W (weak j)) (W (next (weak j))) := by
          apply List.filter_congr
          intro x _
          exact Bool.and_comm _ _
        rw [same] at h
        exact h
    omega
  obtain ⟨banned, base, bannedDistinct, size, baseDistinct, baseBanned, members, absent⟩ :=
    allocate_indexed weak weakDistinct choices
      (fun j => common_distinct vertices colour c _ _ distinct) enough
  refine ⟨banned, base, bannedDistinct, by omega, baseDistinct, baseBanned, ?_, ?_⟩
  · intro i x hi
    obtain ⟨j, equal, member⟩ := members i x hi
    simpa [choices, equal] using member
  · intro i hi
    have notWeak := (absent i).mp hi
    apply Nat.le_of_not_lt
    intro small
    obtain ⟨j, equal⟩ := coverage i small
    exact notWeak j equal

end Erdos556.OldAnchorRecruitment
