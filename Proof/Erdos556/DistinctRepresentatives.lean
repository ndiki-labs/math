module
import all Erdos556.ThreeTransitions

/-! Private proof work directed by Christian Hissibini.
Finite greedy choice, used for the strong transitions of the odd return.
This constructs distinct vertices, rather than postulating their existence
from a numeric budget. Lists describe actual available vertices.
-/
namespace Erdos556.DistinctRepresentatives

variable {V : Type u}

noncomputable def available (candidates banned : List V) : List V := by
  classical
  exact candidates.filter (fun x => decide (x ∉ banned))

theorem mem_available (x : V) (candidates banned : List V) :
    x ∈ available candidates banned ↔ x ∈ candidates ∧ x ∉ banned := by
  classical
  simp [available]

/-- Removing actual reserved vertices loses at most their number, with
no distinctness assumption needed on the reservation list. -/
theorem available_budget (candidates banned : List V) (distinct : candidates.Nodup) :
    candidates.length ≤ (available candidates banned).length + banned.length := by
  classical
  let removed := candidates.filter (fun x => decide (x ∈ banned))
  have removedDistinct : removed.Nodup := distinct.filter _
  have subset : removed ⊆ banned := by
    intro x hx
    have hx' := (List.mem_filter.mp hx).2
    simpa using hx'
  have count := removedDistinct.length_le_of_subset subset
  have split : candidates.length = removed.length + (available candidates banned).length := by
    simpa [removed, available, List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (fun x => decide (x ∈ banned)) (l := candidates))
  omega

/-- n actual lists, each with at least n distinct choices, admit distinct
representatives. No graph or colouring enumeration is involved. -/
theorem select (n : Nat) (choices : Fin n → List V)
    (distinct : ∀ i, (choices i).Nodup) (enough : ∀ i, n ≤ (choices i).length) :
    ∃ chosen : Fin n → V, Function.Injective chosen ∧ ∀ i, chosen i ∈ choices i := by
  classical
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, (by intro i; exact Fin.elim0 i),
      (by intro i; exact Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨a, ha, _⟩ := ThreeTransitions.chooseFresh (choices 0) [] (distinct 0)
      (by have h := enough 0; simp; omega)
    let reduced : Fin n → List V := fun i => (choices i.succ).erase a
    have reducedDistinct : ∀ i, (reduced i).Nodup := by
      intro i
      exact List.Nodup.erase a (distinct i.succ)
    have reducedEnough : ∀ i, n ≤ (reduced i).length := by
      intro i
      have h := enough i.succ
      have er := List.le_length_erase (l := choices i.succ) (a := a)
      dsimp [reduced]
      omega
    obtain ⟨tail, tailInj, tailMem⟩ := ih reduced reducedDistinct reducedEnough
    have tailFresh (i : Fin n) : tail i ≠ a := by
      exact ((distinct i.succ).mem_erase_iff.mp (tailMem i)).1
    refine ⟨Fin.cases a tail, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro; rfl
        · intro equal
          exact False.elim (tailFresh j (by simpa using equal.symm))
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro equal
          exact False.elim (tailFresh i (by simpa using equal))
        · intro equal
          exact congrArg Fin.succ (tailInj (by simpa using equal))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact List.mem_of_mem_erase (tailMem j)

/-- Simultaneous selection outside an explicitly counted forbidden set. -/
theorem selectAvoiding (n : Nat) (choices : Fin n → List V) (banned : List V)
    (distinct : ∀ i, (choices i).Nodup)
    (enough : ∀ i, n+banned.length ≤ (choices i).length) :
    ∃ chosen : Fin n → V, Function.Injective chosen ∧
      ∀ i, chosen i ∈ choices i ∧ chosen i ∉ banned := by
  classical
  have distinctAvailable : ∀ i, (available (choices i) banned).Nodup := by
    intro i
    exact (distinct i).filter _
  have enoughAvailable : ∀ i, n ≤ (available (choices i) banned).length := by
    intro i
    have first := enough i
    have second := available_budget (choices i) banned (distinct i)
    omega
  obtain ⟨chosen, inj, mem⟩ := select n (fun i => available (choices i) banned)
    distinctAvailable enoughAvailable
  exact ⟨chosen, inj, fun i => (mem_available _ _ _).mp (mem i)⟩

/-- Complete a partial injective allocation. Fixed slots may have singleton
lists; only the unfixed lists require n choices. This is the mixture of
preallocated pivot transitions and strong transitions in the source.
-/
theorem selectWithFixed (n : Nat) (choices : Fin n → List V) (fixed : Fin n → Option V)
    (distinct : ∀ i, (choices i).Nodup)
    (fixedDistinct : ∀ i j a, fixed i = some a → fixed j = some a → i = j)
    (fixedMember : ∀ i a, fixed i = some a → a ∈ choices i)
    (enough : ∀ i, fixed i = none → n ≤ (choices i).length) :
    ∃ chosen : Fin n → V, Function.Injective chosen ∧
      (∀ i, chosen i ∈ choices i) ∧
      (∀ i a, fixed i = some a → chosen i = a) := by
  classical
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, (by intro i; exact Fin.elim0 i),
      (by intro i; exact Fin.elim0 i), (by intro i; exact Fin.elim0 i)⟩
  | succ n ih =>
    have first : ∃ a, a ∈ choices 0 ∧
        (∀ v, fixed 0 = some v → a = v) ∧
        (∀ i : Fin n, ∀ v, fixed i.succ = some v → v ≠ a) := by
      cases head : fixed 0 with
      | some a =>
        refine ⟨a, fixedMember 0 a head, ?_, ?_⟩
        · intro v hv
          exact Option.some.inj hv
        · intro i v hv equal
          subst v
          have impossible := congrArg Fin.val (fixedDistinct i.succ 0 a hv head)
          simp at impossible
      | none =>
        let blocked := (List.ofFn (fun i : Fin n => fixed i.succ)).filterMap id
        have blockedSize : blocked.length ≤ n := by
          have h := List.length_filterMap_le id (List.ofFn (fun i : Fin n => fixed i.succ))
          simpa [blocked] using h
        obtain ⟨a, ha, fresh⟩ := ThreeTransitions.chooseFresh (choices 0) blocked
          (distinct 0) (by have h := enough 0 head; omega)
        refine ⟨a, ha, ?_, ?_⟩
        · intro v hv
          simp at hv
        · intro i v hv equal
          apply fresh
          have member : v ∈ blocked := by
            apply List.mem_filterMap.mpr
            exact ⟨some v, List.mem_ofFn.mpr ⟨i, hv⟩, rfl⟩
          simpa [equal] using member
    obtain ⟨a, ha, respectsHead, freshFixed⟩ := first
    let reduced := fun i : Fin n => (choices i.succ).erase a
    have reducedDistinct : ∀ i, (reduced i).Nodup := by
      intro i
      exact List.Nodup.erase a (distinct i.succ)
    have reducedFixedDistinct : ∀ (i j : Fin n) (v : V),
        fixed i.succ = some v → fixed j.succ = some v → i = j := by
      intro i j v hi hj
      have eq := congrArg Fin.val (fixedDistinct i.succ j.succ v hi hj)
      apply Fin.ext
      simpa using eq
    have reducedFixedMember : ∀ (i : Fin n) (v : V), fixed i.succ = some v → v ∈ reduced i := by
      intro i v hv
      exact (distinct i.succ).mem_erase_iff.mpr
        ⟨freshFixed i v hv, fixedMember i.succ v hv⟩
    have reducedEnough : ∀ i : Fin n, fixed i.succ = none → n ≤ (reduced i).length := by
      intro i hi
      have h := enough i.succ hi
      have er := List.le_length_erase (l := choices i.succ) (a := a)
      dsimp [reduced]
      omega
    obtain ⟨tail, tailInj, tailMem, tailFixed⟩ := ih reduced (fun i => fixed i.succ)
      reducedDistinct reducedFixedDistinct reducedFixedMember reducedEnough
    have tailFresh (i : Fin n) : tail i ≠ a :=
      ((distinct i.succ).mem_erase_iff.mp (tailMem i)).1
    refine ⟨Fin.cases a tail, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro; rfl
        · intro equal; exact False.elim (tailFresh j (by simpa using equal.symm))
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro equal; exact False.elim (tailFresh i (by simpa using equal))
        · intro equal; exact congrArg Fin.succ (tailInj (by simpa using equal))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact List.mem_of_mem_erase (tailMem j)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact respectsHead
      · exact tailFixed j

theorem selectWithFixedAvoiding (n : Nat) (choices : Fin n → List V)
    (fixed : Fin n → Option V) (banned : List V)
    (distinct : ∀ i, (choices i).Nodup)
    (fixedDistinct : ∀ i j a, fixed i = some a → fixed j = some a → i = j)
    (fixedMember : ∀ i a, fixed i = some a → a ∈ choices i)
    (fixedFresh : ∀ i a, fixed i = some a → a ∉ banned)
    (enough : ∀ i, fixed i = none → n+banned.length ≤ (choices i).length) :
    ∃ chosen : Fin n → V, Function.Injective chosen ∧
      (∀ i, chosen i ∈ choices i ∧ chosen i ∉ banned) ∧
      (∀ i a, fixed i = some a → chosen i = a) := by
  classical
  have filteredDistinct : ∀ i, (available (choices i) banned).Nodup := by
    intro i
    exact (distinct i).filter _
  have filteredMember : ∀ i a, fixed i = some a → a ∈ available (choices i) banned := by
    intro i a hi
    exact (mem_available _ _ _).mpr ⟨fixedMember i a hi, fixedFresh i a hi⟩
  have filteredEnough : ∀ i, fixed i = none → n ≤ (available (choices i) banned).length := by
    intro i hi
    have first := enough i hi
    have second := available_budget (choices i) banned (distinct i)
    omega
  obtain ⟨chosen, inj, mem, agrees⟩ := selectWithFixed n
    (fun i => available (choices i) banned) fixed filteredDistinct fixedDistinct
    filteredMember filteredEnough
  exact ⟨chosen, inj, fun i => (mem_available _ _ _).mp (mem i), agrees⟩

end Erdos556.DistinctRepresentatives
