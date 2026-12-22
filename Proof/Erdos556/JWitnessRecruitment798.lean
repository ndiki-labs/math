module
import all Erdos556.WitnessSelection
import all Erdos556.PreparedReturns798

/-! Private #556, Christian Hissibini.
Source r85, threshold798: choose a majority colour in J and recruit g
witnesses including70 high pivots. The low-family cap is an OPEN graph
premise (the separation/recruitment argument), not a numerical fact or axiom.
The selection and every subsequent order/reserve allocation are constructed.
-/
namespace Erdos556.JWitnessRecruitment798

open CommonNeighbourPools ReserveWindow798

def LowFamilyCap {N : Nat} (vertices witnesses : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (m : Nat) : Prop :=
  ∀ xs : List (Fin N), xs.Nodup → xs ⊆ witnesses →
    (∀ u ∈ xs, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+740*m) →
    xs.length ≤ m+4

theorem degree_partition {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d) (u : Fin N)
    (bicolour : ∀ x ∈ vertices, colour u x=c ∨ colour u x=d) :
    (neighbours vertices colour c u).length+(neighbours vertices colour d u).length=vertices.length := by
  induction vertices with
  | nil => simp [neighbours]
  | cons x xs ih =>
    have tail := ih (fun y hy => bicolour y (List.mem_cons_of_mem x hy))
    rcases bicolour x (by simp) with hc | hd
    · have notD : colour u x ≠ d := fun equal => different (hc.symm.trans equal)
      simpa [neighbours, hc, notD, different, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using congrArg Nat.succ tail
    · have notC : colour u x ≠ c := fun equal => different (equal.symm.trans hd)
      simpa [neighbours, hd, notC, different.symm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using congrArg Nat.succ tail

theorem high_count {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : LowFamilyCap vertices witnesses colour d m) (many : m+74 ≤ witnesses.length) :
    70 ≤ (witnesses.filter (fun u => decide
      (2000*(neighbours vertices colour c u).length > 1000*vertices.length+740*m))).length := by
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+740*m)
  let low := witnesses.filter (fun u => !(high u))
  have lowSubset : low ⊆ witnesses := fun _ hx => (List.mem_filter.mp hx).1
  have lowBound : low.length ≤ m+4 := by
    apply cap low (witnessDistinct.filter _) lowSubset
    intro u hu
    have test := (List.mem_filter.mp hu).2
    have notHigh : ¬ (2000*(neighbours vertices colour c u).length > 1000*vertices.length+740*m) := by
      intro large
      simp [high, large] at test
    have partition := degree_partition vertices colour c d different u (bicolour u (lowSubset hu))
    omega
  have split : witnesses.length=(witnesses.filter high).length+low.length := by
    simpa [low, List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP high (l := witnesses)
  change 70 ≤ (witnesses.filter high).length
  omega

theorem choose_in_colour {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (witnessDistinct : witnesses.Nodup) (colour : EdgeColouring N)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (cap : LowFamilyCap vertices witnesses colour d m)
    (g : Nat) (pivotRoom : 70 ≤ g) (manyJ : m+74 ≤ witnesses.length)
    (majorityMany : g ≤ (witnesses.filter (fun u => decide
      (vertices.length ≤ 2*(neighbours vertices colour c u).length))).length) :
    ∃ pivots remaining : List (Fin N),
      pivots.length=70 ∧ (pivots++remaining).length=g ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour c u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour c u).length > 1000*vertices.length+740*m) := by
  let majority := fun u => decide (vertices.length ≤ 2*(neighbours vertices colour c u).length)
  let high := fun u => decide (2000*(neighbours vertices colour c u).length > 1000*vertices.length+740*m)
  let candidates := witnesses.filter majority
  have highImplies (u : Fin N) (hu : high u=true) : majority u=true := by
    have large : 2000*(neighbours vertices colour c u).length > 1000*vertices.length+740*m :=
      of_decide_eq_true hu
    apply decide_eq_true
    omega
  have equality : candidates.filter high=witnesses.filter high := by
    dsimp [candidates]
    rw [List.filter_filter]
    apply List.filter_congr
    intro u _
    cases test : high u
    · simp
    · simp [highImplies u test]
  have highMany : 70 ≤ (candidates.filter high).length := by
    rw [equality]
    exact high_count m vertices witnesses witnessDistinct colour c d different bicolour cap manyJ
  obtain ⟨pivots, remaining, pivotSize, size, distinct, subset, highPivots⟩ :=
    WitnessSelection.select_with_high_pivots candidates (witnessDistinct.filter _) high g 70
      pivotRoom majorityMany highMany
  refine ⟨pivots, remaining, pivotSize, size, distinct, ?_, ?_, ?_⟩
  · intro u hu
    exact (List.mem_filter.mp (subset hu)).1
  · intro u hu
    exact of_decide_eq_true (List.mem_filter.mp (subset hu)).2
  · intro u hu
    exact of_decide_eq_true (highPivots u hu)

theorem recruit_witnesses {N : Nat} (m : Nat) (lower : 798 ≤ m)
    (vertices witnesses : List (Fin N)) (witnessDistinct : witnesses.Nodup)
    (colour : EdgeColouring N) (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (capC : LowFamilyCap vertices witnesses colour c m)
    (capD : LowFamilyCap vertices witnesses colour d m)
    (many : 2*witnessOrder m-1 ≤ witnesses.length) :
    ∃ (chosen : Fin 3) (pivots remaining : List (Fin N)),
      (chosen=c ∨ chosen=d) ∧ pivots.length=70 ∧
      (pivots++remaining).length=witnessOrder m ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ witnesses ∧
      (∀ u ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour chosen u).length) ∧
      (∀ u ∈ pivots, 2000*(neighbours vertices colour chosen u).length > 1000*vertices.length+740*m) := by
  have pivotRoom : 70 ≤ witnessOrder m := by unfold witnessOrder; omega
  have manyJ : m+74 ≤ witnesses.length := by unfold witnessOrder at many; omega
  have cover : ∀ u ∈ witnesses,
      (decide (vertices.length ≤ 2*(neighbours vertices colour c u).length) ||
       decide (vertices.length ≤ 2*(neighbours vertices colour d u).length))=true := by
    intro u hu
    have partition := degree_partition vertices colour c d different u (bicolour u hu)
    have cases : vertices.length ≤ 2*(neighbours vertices colour c u).length ∨
        vertices.length ≤ 2*(neighbours vertices colour d u).length := by omega
    simpa using cases
  have majorityCases := WitnessSelection.two_large_filters witnesses _ _ (witnessOrder m)
    (by omega) many cover
  rcases majorityCases with left | right
  · obtain ⟨pivots, remaining, rest⟩ := choose_in_colour m vertices witnesses witnessDistinct colour c d
      different bicolour capD (witnessOrder m) pivotRoom manyJ left
    exact ⟨c, pivots, remaining, Or.inl rfl, rest⟩
  · obtain ⟨pivots, remaining, rest⟩ := choose_in_colour m vertices witnesses witnessDistinct colour d c
      different.symm (fun u hu x hx => (bicolour u hu x hx).symm) capC
      (witnessOrder m) pivotRoom manyJ right
    exact ⟨d, pivots, remaining, Or.inr rfl, rest⟩

end Erdos556.JWitnessRecruitment798
