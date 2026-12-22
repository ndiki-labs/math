module
public meta import Lean.PrivateName

import all Odd62DensePaths
import all OddFlexibleGreedyRoutes
import all Odd62ActualLayerStop

/-! Use the verified alternating path argument at the even starting order,
where the missing-edge budget allows deletion of one vertex. -/
namespace Erdos556External.Odd34FirstPaths

open SimpleGraph BipartiteLayerTransport RamseyC9 Erdos556.OddWindows
open Odd62GreedyRoutes Odd62DensePaths Odd62FirstBipartiteClean
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

macro "oddFlexibleHistoricalPath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62DensePaths name.getId))
private def smaller_bad {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool) (s : Bool) : Finset V :=
  (shore part s).filter fun v =>
    11 < ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card

private theorem smaller_bad_card {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (dense : defect G part≤66) (s : Bool) :
    (smaller_bad G part s).card≤5 := by
  have spend : 12*(smaller_bad G part s).card≤defect G part := by
    calc
      _ = ∑ _v ∈ smaller_bad G part s,12 := by simp [Finset.sum_const,Nat.mul_comm]
      _ ≤ ∑ v ∈ smaller_bad G part s,((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card := by
        apply Finset.sum_le_sum
        intro v hv
        exact (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ shore part s,((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        simp
      _ = _ := (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.sum_omitted) G part proper s
  omega

theorem exact_path {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    {capacity : Nat} (shores : ∀ s,capacity+23≤(shore part s).card) (minimum : ∀ x,13≤G.degree x)
    (dense : defect G part≤66) (x y : V) (different : x≠y)
    (k : Nat) (low : 6≤k) (fits : (k-1)/2+2≤capacity) (p : parity (part x) (part y) k) :
    ∃ P : Path G.Adj (k+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨k,by omega⟩=y := by
  let good := fun v => ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card≤11
  have fewBad := smaller_bad_card G part proper dense
  have avail (v w : V) (a : G.Adj v w) : part w = !part v := by
    have h := proper v w a
    cases hv : part v <;> cases hw : part w <;> simp_all
  have forbiddenSize (z : V) (F : List V) :
      ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z)).card ≤ used part F (!part z) :=
    List.toFinset_card_le _
  have enter (z : V) (F : List V) (small : F.length≤3) :
      ∃ w,good w ∧ w∉F ∧ G.Adj z w := by
    let L := F.toFinset ∪ (smaller_bad G part (!part z))
    have stock := minimum z
    have enough : L.card<(G.neighborFinset z).card := by
      have bound := Finset.card_union_le F.toFinset (smaller_bad G part (!part z))
      have fewListed := F.toFinset_card_le
      have rare := fewBad (!part z)
      rw [card_neighborFinset_eq_degree]
      dsimp only [L]
      omega
    obtain ⟨w,has,unused⟩ := (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.exists_outside) enough
    have adjacent := (mem_neighborFinset G z w).mp has
    have side := avail z w adjacent
    simp only [L,Finset.mem_union,not_or] at unused
    refine ⟨w,?_,by simpa using unused.1,adjacent⟩
    have h := unused.2
    change w ∉ (shore part (!part z)).filter
      (fun v => 11 < ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card) at h
    simp [mem_shore,side,good] at h ⊢
    exact h
  have single (z : V) (gz : good z) (F : List V) (small : used part F (!part z)≤capacity) :
      ∃ w,good w ∧ w∉F ∧ G.Adj z w := by
    let L := ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z) ∪ (smaller_bad G part (!part z))) ∪ (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part z
    have enough : L.card<(shore part (!part z)).card := by
      have bound := Finset.card_union_le ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z) ∪ (smaller_bad G part (!part z))) ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part z)
      have first := Finset.card_union_le ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z)) (smaller_bad G part (!part z))
      have restricted := forbiddenSize z F
      have rare := fewBad (!part z)
      have stock := shores (!part z)
      change ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part z).card≤11 at gz
      dsimp only [L]
      omega
    obtain ⟨w,side,unused⟩ := (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.exists_outside) enough
    have shade := (mem_shore part (!part z) w).mp side
    simp only [L,Finset.mem_union,not_or] at unused
    have fresh := unused.1.1
    rw [(oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.member_forbidden)] at fresh
    have healthy := unused.1.2
    change w ∉ (shore part (!part z)).filter
      (fun v => 11 < ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card) at healthy
    simp [mem_shore,shade] at healthy
    have edge := unused.2
    rw [(oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.member_omitted)] at edge
    exact ⟨w,healthy,fun h=>fresh ⟨h,shade⟩,by simpa [shade] using edge⟩
  have common (a b : V) (ga : good a) (gb : good b) (same : part a=part b)
      (F : List V) (small : used part F (!part a)≤capacity) :
      ∃ w,w∉F ∧ G.Adj a w ∧ G.Adj b w := by
    let L := ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part a) ∪ (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part a) ∪ (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part b
    have enough : L.card<(shore part (!part a)).card := by
      have bound := Finset.card_union_le ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part a) ∪ (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part a) ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part b)
      have first := Finset.card_union_le ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part a)) ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part a)
      have restricted := forbiddenSize a F
      have stock := shores (!part a)
      change ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part a).card≤11 at ga
      change ((oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.omitted) G part b).card≤11 at gb
      dsimp only [L]
      omega
    obtain ⟨w,side,unused⟩ := (oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.exists_outside) enough
    have shade := (mem_shore part (!part a) w).mp side
    simp only [L,Finset.mem_union,not_or] at unused
    have fresh := unused.1.1
    rw [(oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.member_forbidden)] at fresh
    have first := unused.1.2
    have second := unused.2
    rw [(oddFlexibleHistoricalPath% Erdos556External.Odd62DensePaths.member_omitted)] at first second
    exact ⟨w,fun h=>fresh ⟨h,shade⟩,by simpa [shade] using first,by simpa [shade,same] using second⟩
  exact OddFlexibleGreedyRoutes.exact_path G part proper good enter single common x y different k low fits p

#print axioms exact_path
end
end Erdos556External.Odd34FirstPaths
