module
import all Odd62FirstBipartiteClean
import all Odd62GreedyRoutes

/-! The order 4m+1 departure has at most 2m-2 missing edges between
its shores. After cleaning, all endpoints can enter a core whose
vertices have at most twelve missing neighbours each. -/
namespace Erdos556External.Odd62DensePaths

open SimpleGraph BipartiteLayerTransport Odd62FirstBipartiteClean
open Odd62GreedyRoutes
open Erdos556.OddWindows
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

def shore {V : Type u} [Fintype V] (part : V → Bool) (s : Bool) : Finset V :=
  Finset.univ.filter fun v => part v=s

theorem mem_shore {V : Type u} [Fintype V] (part : V → Bool) (s : Bool) (v : V) :
    v∈shore part s ↔ part v=s := by simp [shore]

theorem card_shore {V : Type u} [Fintype V] (part : V → Bool) (s : Bool) :
    (shore part s).card=Nat.card (BipartiteDisconnectedGRS.Part part s) := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (shore part s) (mem_shore part s)).symm

private theorem bipartite {V : Type u} [Fintype V] (G : SimpleGraph V) (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (s : Bool) :
    G.IsBipartiteWith (shore part s : Set V) (shore part (!s) : Set V) := by
  constructor
  · rw [Set.disjoint_left]
    intro v h h'
    have vs := (mem_shore part s v).mp (Finset.mem_coe.mp h)
    have vo := (mem_shore part (!s) v).mp (Finset.mem_coe.mp h')
    cases s <;> simp_all
  · intro x y edge
    have opp := proper x y edge
    cases h : s <;> cases hx : part x <;> cases hy : part y <;> simp_all [shore]

private def omitted {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool) (x : V) : Finset V :=
  shore part (!part x) \ G.neighborFinset x

private theorem member_omitted {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool) (x y : V) :
    y ∈ omitted G part x ↔ part y = !part x ∧ ¬G.Adj x y := by
  simp [omitted,mem_shore,mem_neighborFinset]

private theorem card_omitted_add_degree {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (x : V) :
    (omitted G part x).card + G.degree x = (shore part (!part x)).card := by
  have inc : G.neighborFinset x ⊆ shore part (!part x) := by
    intro y mem
    have opp := proper x y ((mem_neighborFinset G x y).mp mem)
    rw [mem_shore]
    cases hx : part x <;> cases hy : part y <;> simp_all
  simpa only [omitted,card_neighborFinset_eq_degree] using Finset.card_sdiff_add_card_eq_card inc

private theorem sum_omitted {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (s : Bool) :
    (∑ x ∈ shore part s,(omitted G part x).card) = defect G part := by
  have rows := isBipartiteWith_sum_degrees_eq_card_edges (bipartite G part proper s)
  have sums : (∑ x ∈ shore part s, ((omitted G part x).card+G.degree x)) =
      (shore part s).card*(shore part (!s)).card := by
    calc
      _ = ∑ _x ∈ shore part s,(shore part (!s)).card := by
        apply Finset.sum_congr rfl
        intro x h
        rw [card_omitted_add_degree G part proper x,(mem_shore part s x).mp h]
      _ = _ := by simp [Finset.sum_const]
  rw [Finset.sum_add_distrib,rows] at sums
  rw [defect_eq]
  change _ = Nat.card (BipartiteDisconnectedGRS.Part part false) *
    Nat.card (BipartiteDisconnectedGRS.Part part true) - G.edgeFinset.card
  rw [←card_shore,←card_shore]
  cases s
  · simp only [Bool.not_false] at sums
    omega
  · simp only [Bool.not_true,Nat.mul_comm (shore part true).card (shore part false).card] at sums
    omega

private def bad {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool) (s : Bool) : Finset V :=
  (shore part s).filter fun v => 12 < (omitted G part v).card

private theorem bad_card {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (dense : defect G part≤124) (s : Bool) :
    (bad G part s).card≤9 := by
  have spend : 13*(bad G part s).card≤defect G part := by
    calc
      _ = ∑ _v ∈ bad G part s,13 := by simp [Finset.sum_const,Nat.mul_comm]
      _ ≤ ∑ v ∈ bad G part s,(omitted G part v).card := by
        apply Finset.sum_le_sum
        intro v hv
        exact (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ shore part s,(omitted G part v).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        simp
      _ = _ := sum_omitted G part proper s
  omega

private def forbidden {V : Type u} (part : V → Bool) (F : List V) (s : Bool) : Finset V :=
  (F.filter fun x => part x == s).toFinset

private theorem member_forbidden {V : Type u} (part : V → Bool) (F : List V)
    (s : Bool) (x : V) : x∈forbidden part F s ↔ x∈F ∧ part x=s := by
  simp [forbidden]

private theorem exists_outside {V : Type u} {S T : Finset V} (many : T.card<S.card) :
    ∃ v∈S,v∉T := by
  by_contra! all
  exact (Nat.not_le_of_gt many) (Finset.card_le_card all)

theorem exact_path {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (shores : ∀ s,112≤(shore part s).card) (minimum : ∀ x,65≤G.degree x)
    (dense : defect G part≤124) (x y : V) (different : x≠y)
    (k : Nat) (low : 6≤k) (high : k≤125) (p : parity (part x) (part y) k) :
    ∃ P : Path G.Adj (k+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨k,by omega⟩=y := by
  let good := fun v => (omitted G part v).card≤12
  have fewBad := bad_card G part proper dense
  have avail (v w : V) (a : G.Adj v w) : part w = !part v := by
    have h := proper v w a
    cases hv : part v <;> cases hw : part w <;> simp_all
  have forbiddenSize (z : V) (F : List V) :
      (forbidden part F (!part z)).card ≤ used part F (!part z) :=
    List.toFinset_card_le _
  have enter (z : V) (F : List V) (small : F.length≤3) :
      ∃ w,good w ∧ w∉F ∧ G.Adj z w := by
    let L := F.toFinset ∪ bad G part (!part z)
    have stock := minimum z
    have enough : L.card<(G.neighborFinset z).card := by
      have bound := Finset.card_union_le F.toFinset (bad G part (!part z))
      have fewListed := F.toFinset_card_le
      have rare := fewBad (!part z)
      rw [card_neighborFinset_eq_degree]
      dsimp only [L]
      omega
    obtain ⟨w,has,unused⟩ := exists_outside enough
    have adjacent := (mem_neighborFinset G z w).mp has
    have side := avail z w adjacent
    simp only [L,Finset.mem_union,not_or] at unused
    refine ⟨w,?_,by simpa using unused.1,adjacent⟩
    have h := unused.2
    simp [bad,mem_shore,side,good] at h ⊢
    exact h
  have single (z : V) (gz : good z) (F : List V) (small : used part F (!part z)≤72) :
      ∃ w,good w ∧ w∉F ∧ G.Adj z w := by
    let L := (forbidden part F (!part z) ∪ bad G part (!part z)) ∪ omitted G part z
    have enough : L.card<(shore part (!part z)).card := by
      have bound := Finset.card_union_le (forbidden part F (!part z) ∪ bad G part (!part z)) (omitted G part z)
      have first := Finset.card_union_le (forbidden part F (!part z)) (bad G part (!part z))
      have restricted := forbiddenSize z F
      have rare := fewBad (!part z)
      have stock := shores (!part z)
      change (omitted G part z).card≤12 at gz
      dsimp only [L]
      omega
    obtain ⟨w,side,unused⟩ := exists_outside enough
    have shade := (mem_shore part (!part z) w).mp side
    simp only [L,Finset.mem_union,not_or] at unused
    have fresh := unused.1.1
    rw [member_forbidden] at fresh
    have healthy := unused.1.2
    simp [bad,mem_shore,shade] at healthy
    have edge := unused.2
    rw [member_omitted] at edge
    exact ⟨w,healthy,fun h=>fresh ⟨h,shade⟩,by simpa [shade] using edge⟩
  have common (a b : V) (ga : good a) (gb : good b) (same : part a=part b)
      (F : List V) (small : used part F (!part a)≤72) :
      ∃ w,w∉F ∧ G.Adj a w ∧ G.Adj b w := by
    let L := (forbidden part F (!part a) ∪ omitted G part a) ∪ omitted G part b
    have enough : L.card<(shore part (!part a)).card := by
      have bound := Finset.card_union_le (forbidden part F (!part a) ∪ omitted G part a) (omitted G part b)
      have first := Finset.card_union_le (forbidden part F (!part a)) (omitted G part a)
      have restricted := forbiddenSize a F
      have stock := shores (!part a)
      change (omitted G part a).card≤12 at ga
      change (omitted G part b).card≤12 at gb
      dsimp only [L]
      omega
    obtain ⟨w,side,unused⟩ := exists_outside enough
    have shade := (mem_shore part (!part a) w).mp side
    simp only [L,Finset.mem_union,not_or] at unused
    have fresh := unused.1.1
    rw [member_forbidden] at fresh
    have first := unused.1.2
    have second := unused.2
    rw [member_omitted] at first second
    exact ⟨w,fun h=>fresh ⟨h,shade⟩,by simpa [shade] using first,by simpa [shade,same] using second⟩
  exact Odd62GreedyRoutes.exact_path G part proper good enter single common x y different k low high p

/-- The full admissible path interval on the actual cleaned first-order
block, for every pair of distinct vertices. -/
theorem cleaned_exact_paths {V : Type u} (G : SimpleGraph V) (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) {m : Nat} (lo : 62≤m) (hi : m≤63)
    (budget : defect G part≤2*m-2)
    (C : Cleaned G part (4*m-1) (2*m-12) (m+3)) (x y : C.carrier)
    (different : x≠y) (k : Nat) (low : 6≤k) (high : k≤2*m-1)
    (p : parity (part (C.included x)) (part (C.included y)) k) :
    ∃ P : Path (G.comap C.included).Adj (k+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨k,by omega⟩=y := by
  let : Fintype C.carrier := C.finite
  let H := G.comap C.included
  let side := part ∘ C.included
  have roofs (s : Bool) : 112≤(shore side s).card := by
    rw [card_shore]
    have h := C.shores s
    change 2*m-12≤Nat.card (BipartiteDisconnectedGRS.Part side s) at h
    omega
  have floor (x : C.carrier) : 65≤H.degree x := by
    have h := C.minimum x
    change m+3≤Nat.card (H.neighborSet x) at h
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at h
    omega
  have few : defect H side≤2*m-2 := C.defect_le.trans budget
  exact exact_path H side (fun x y e=>proper _ _ e) roofs floor (by omega) x y
    different k low (by omega) p

#print axioms cleaned_exact_paths
end
end Erdos556External.Odd62DensePaths
