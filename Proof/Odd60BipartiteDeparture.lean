module
public meta import Lean.PrivateName

import all Odd62DensePaths
import all Odd62ActualLayerStop

/-! Use the verified alternating path argument at the even starting order,
where the missing-edge budget allows deletion of one vertex. -/
namespace Erdos556External.Odd60BipartiteDeparture

open SimpleGraph BipartiteLayerTransport RamseyC9 Erdos556.OddWindows
open Odd62GreedyRoutes Odd62DensePaths Odd62FirstBipartiteClean
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

macro "historicalPath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62DensePaths name.getId))
macro "historicalClean%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean name.getId))
macro "historicalTrim%" steps:term:max shore:term:max degree:term:max room:term:max
    vertices:term:max graph:term:max part:term:max cross:term:max stock:term:max
    budget:term:max : term => do
  let decl := Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean
    `Erdos556External.Odd62FirstBipartiteClean.trim)
  `(@$decl $steps $shore $degree $room $vertices _ _ $graph _ $part $cross $stock $budget)

theorem exact_path {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (shores : ∀ s,97≤(shore part s).card) (minimum : ∀ x,13≤G.degree x)
    (dense : defect G part≤124) (x y : V) (different : x≠y)
    (k : Nat) (low : 6≤k) (high : k≤125) (p : parity (part x) (part y) k) :
    ∃ P : Path G.Adj (k+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨k,by omega⟩=y := by
  let good := fun v => ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card≤12
  have fewBad := (historicalPath% Erdos556External.Odd62DensePaths.bad_card) G part proper dense
  have avail (v w : V) (a : G.Adj v w) : part w = !part v := by
    have h := proper v w a
    cases hv : part v <;> cases hw : part w <;> simp_all
  have forbiddenSize (z : V) (F : List V) :
      ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z)).card ≤ used part F (!part z) :=
    List.toFinset_card_le _
  have enter (z : V) (F : List V) (small : F.length≤3) :
      ∃ w,good w ∧ w∉F ∧ G.Adj z w := by
    let L := F.toFinset ∪ (historicalPath% Erdos556External.Odd62DensePaths.bad) G part (!part z)
    have stock := minimum z
    have enough : L.card<(G.neighborFinset z).card := by
      have bound := Finset.card_union_le F.toFinset ((historicalPath% Erdos556External.Odd62DensePaths.bad) G part (!part z))
      have fewListed := F.toFinset_card_le
      have rare := fewBad (!part z)
      rw [card_neighborFinset_eq_degree]
      dsimp only [L]
      omega
    obtain ⟨w,has,unused⟩ := (historicalPath% Erdos556External.Odd62DensePaths.exists_outside) enough
    have adjacent := (mem_neighborFinset G z w).mp has
    have side := avail z w adjacent
    simp only [L,Finset.mem_union,not_or] at unused
    refine ⟨w,?_,by simpa using unused.1,adjacent⟩
    have h := unused.2
    change w ∉ (shore part (!part z)).filter
      (fun v => 12 < ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card) at h
    simp [mem_shore,side,good] at h ⊢
    exact h
  have single (z : V) (gz : good z) (F : List V) (small : used part F (!part z)≤72) :
      ∃ w,good w ∧ w∉F ∧ G.Adj z w := by
    let L := ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z) ∪ (historicalPath% Erdos556External.Odd62DensePaths.bad) G part (!part z)) ∪ (historicalPath% Erdos556External.Odd62DensePaths.omitted) G part z
    have enough : L.card<(shore part (!part z)).card := by
      have bound := Finset.card_union_le ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z) ∪ (historicalPath% Erdos556External.Odd62DensePaths.bad) G part (!part z)) ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part z)
      have first := Finset.card_union_le ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part z)) ((historicalPath% Erdos556External.Odd62DensePaths.bad) G part (!part z))
      have restricted := forbiddenSize z F
      have rare := fewBad (!part z)
      have stock := shores (!part z)
      change ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part z).card≤12 at gz
      dsimp only [L]
      omega
    obtain ⟨w,side,unused⟩ := (historicalPath% Erdos556External.Odd62DensePaths.exists_outside) enough
    have shade := (mem_shore part (!part z) w).mp side
    simp only [L,Finset.mem_union,not_or] at unused
    have fresh := unused.1.1
    rw [(historicalPath% Erdos556External.Odd62DensePaths.member_forbidden)] at fresh
    have healthy := unused.1.2
    change w ∉ (shore part (!part z)).filter
      (fun v => 12 < ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part v).card) at healthy
    simp [mem_shore,shade] at healthy
    have edge := unused.2
    rw [(historicalPath% Erdos556External.Odd62DensePaths.member_omitted)] at edge
    exact ⟨w,healthy,fun h=>fresh ⟨h,shade⟩,by simpa [shade] using edge⟩
  have common (a b : V) (ga : good a) (gb : good b) (same : part a=part b)
      (F : List V) (small : used part F (!part a)≤72) :
      ∃ w,w∉F ∧ G.Adj a w ∧ G.Adj b w := by
    let L := ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part a) ∪ (historicalPath% Erdos556External.Odd62DensePaths.omitted) G part a) ∪ (historicalPath% Erdos556External.Odd62DensePaths.omitted) G part b
    have enough : L.card<(shore part (!part a)).card := by
      have bound := Finset.card_union_le ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part a) ∪ (historicalPath% Erdos556External.Odd62DensePaths.omitted) G part a) ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part b)
      have first := Finset.card_union_le ((historicalPath% Erdos556External.Odd62DensePaths.forbidden) part F (!part a)) ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part a)
      have restricted := forbiddenSize a F
      have stock := shores (!part a)
      change ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part a).card≤12 at ga
      change ((historicalPath% Erdos556External.Odd62DensePaths.omitted) G part b).card≤12 at gb
      dsimp only [L]
      omega
    obtain ⟨w,side,unused⟩ := (historicalPath% Erdos556External.Odd62DensePaths.exists_outside) enough
    have shade := (mem_shore part (!part a) w).mp side
    simp only [L,Finset.mem_union,not_or] at unused
    have fresh := unused.1.1
    rw [(historicalPath% Erdos556External.Odd62DensePaths.member_forbidden)] at fresh
    have first := unused.1.2
    have second := unused.2
    rw [(historicalPath% Erdos556External.Odd62DensePaths.member_omitted)] at first second
    exact ⟨w,fun h=>fresh ⟨h,shade⟩,by simpa [shade] using first,by simpa [shade,same] using second⟩
  exact Odd62GreedyRoutes.exact_path G part proper good enter single common x y different k low high p

private theorem side_not_tiny {m a b : Nat} (lo : 60≤m) (hi : m≤61)
    (total : a+b=4*m) (enough : 4*m*m-2*m+2≤a*b) : 2*m-10≤a := by
  by_contra! small
  have h : (a : Int) ≤ 2*(m : Int)-11 := by omega
  have h' : 2*(m : Int)-11 ≤ (b : Int) := by omega
  have signs := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
  have balance : (a : Int)+(b : Int)=4*(m : Int) := by omega
  have lower : 4*(m : Int)*(m : Int)-2*(m : Int)+2≤(a : Int)*(b : Int) := by
    have sub : 2*m≤4*m*m := by nlinarith
    exact_mod_cast enough
  have identity :
      (2*(m : Int)-11-(a : Int))*((b : Int)-(2*(m : Int)-11)) =
        (2*(m : Int)-11)*(2*(m : Int)+11)-(a : Int)*(b : Int) := by
    have bForm : (b : Int)=4*(m : Int)-(a : Int) := by omega
    rw [bForm]
    ring
  rw [identity] at signs
  nlinarith only [lower,signs,show (m : Int)≤61 by omega]

theorem clean_even {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : Nat}
    (lo : 60≤m) (hi : m≤61) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (size : Fintype.card V=4*m)
    (enough : 4*m*m-2*m+2≤G.edgeFinset.card) :
    defect G part≤2*m-2 ∧
      Nonempty (Cleaned G part (4*m-1) (2*m-11) 13) := by
  let count := fun s => Nat.card (BipartiteDisconnectedGRS.Part part s)
  have sum : count false+count true=4*m :=
    ((historicalClean% Erdos556External.Odd62FirstBipartiteClean.shores_total) part).trans size
  have edgeCeiling : G.edgeFinset.card≤count false*count true :=
    BipartiteVertexDeletion.trivial_edges G part cross
  have prodEnough := enough.trans edgeCeiling
  have sides (s : Bool) : 2*m-10≤count s := by
    cases s
    · exact side_not_tiny lo hi sum prodEnough
    exact side_not_tiny lo hi (by rw [Nat.add_comm];exact sum)
      (by simpa only [Nat.mul_comm (count true) (count false)] using prodEnough)
  have cap := BalancedCutProduct.product_cap (count false) (count true)
  rw [sum,show (4*m)*(4*m)=4*(4*m*m) by ring] at cap
  have few : defect G part≤2*m-2 := by
    rw [defect_eq]
    change count false*count true-G.edgeFinset.card≤2*m-2
    omega
  refine ⟨few,?_⟩
  have budget :
      (historicalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
        (1+1)*(2*m-10-1-12) := by
    rw [defect_eq] at few
    have price : 2*m-2 < (1+1)*(2*m-10-1-12) := by omega
    exact Nat.lt_of_le_of_lt few price
  have clean := historicalTrim% 1 (2*m-10) 12 (by omega) V G part cross sides budget
  simpa only [size,show 2*m-10-1=2*m-11 by omega] using clean

#print axioms clean_even
#print axioms exact_path
end
end Erdos556External.Odd60BipartiteDeparture
