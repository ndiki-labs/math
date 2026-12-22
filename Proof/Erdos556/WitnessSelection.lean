module
import all Erdos556.RealReserveContext798

/-! Private #556, Christian Hissibini.
Finite witness recruitment without sorting or graph enumeration. A large
majority family and enough high vertices produce an exact witness family
containing the required pivots, with disjoint remaining witnesses.
-/
namespace Erdos556.WitnessSelection

theorem two_large_filters (vertices : List V) (left right : V → Bool) (g : Nat)
    (positive : 0 < g) (many : 2*g-1 ≤ vertices.length)
    (cover : ∀ x ∈ vertices, (left x || right x)=true) :
    g ≤ (vertices.filter left).length ∨ g ≤ (vertices.filter right).length := by
  have all : vertices.filter (fun x => left x || right x)=vertices := List.filter_eq_self.mpr cover
  have bound := FiniteReserves.filter_or_bound vertices left right
  rw [all] at bound
  omega

theorem select_with_high_pivots (candidates : List V) (distinct : candidates.Nodup)
    (high : V → Bool) (g p : Nat) (room : p ≤ g) (many : g ≤ candidates.length)
    (highMany : p ≤ (candidates.filter high).length) :
    ∃ pivots remaining : List V,
      pivots.length=p ∧ (pivots++remaining).length=g ∧
      (pivots++remaining).Nodup ∧ (pivots++remaining) ⊆ candidates ∧
      (∀ x ∈ pivots, high x=true) := by
  classical
  let pivots := (candidates.filter high).take p
  have pivotSize : pivots.length=p := by simp [pivots]; omega
  have pivotDistinct : pivots.Nodup :=
    (List.take_sublist p (candidates.filter high)).nodup (distinct.filter _)
  have pivotSubset : pivots ⊆ candidates := by
    intro x hx
    exact (List.mem_filter.mp (List.mem_of_mem_take hx)).1
  let available := DistinctRepresentatives.available candidates pivots
  have availableSize : available.length=candidates.length-p := by
    have h := RealReserveContext798.available_length_exact candidates pivots distinct pivotDistinct pivotSubset
    simpa [available, pivotSize] using h
  let remaining := available.take (g-p)
  have remainingSize : remaining.length=g-p := by simp [remaining]; omega
  have remainingDistinct : remaining.Nodup :=
    (List.take_sublist (g-p) available).nodup (distinct.filter _)
  have apart : (pivots++remaining).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨pivotDistinct, remainingDistinct, ?_⟩
    intro a ha b hb equal
    have fresh := ((DistinctRepresentatives.mem_available b candidates pivots).mp
      (List.mem_of_mem_take hb)).2
    exact fresh (by simpa [equal] using ha)
  refine ⟨pivots, remaining, pivotSize, ?_, apart, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with inPivot | inRemaining
    · exact pivotSubset inPivot
    · exact ((DistinctRepresentatives.mem_available x candidates pivots).mp
        (List.mem_of_mem_take inRemaining)).1
  · intro x hx
    exact (List.mem_filter.mp (List.mem_of_mem_take hx)).2

end Erdos556.WitnessSelection
