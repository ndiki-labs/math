module
public meta import Lean.PrivateName

import all Odd60BipartiteDeparture

/-! Use the verified alternating path argument at the even starting order,
where the missing-edge budget allows deletion of one vertex. -/
namespace Erdos556External.Odd19FirstClean

open SimpleGraph BipartiteLayerTransport RamseyC9 Erdos556.OddWindows
open Odd62GreedyRoutes Odd62DensePaths Odd62FirstBipartiteClean
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

macro "odd19HistoricalClean%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean name.getId))
macro "odd19HistoricalTrim%" steps:term:max shore:term:max degree:term:max room:term:max
    vertices:term:max graph:term:max part:term:max cross:term:max stock:term:max
    budget:term:max : term => do
  let decl := Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean
    `Erdos556External.Odd62FirstBipartiteClean.trim)
  `(@$decl $steps $shore $degree $room $vertices _ _ $graph _ $part $cross $stock $budget)

private theorem side_not_tiny {m a b : Nat} (lo : 19≤m) (hi : m≤19)
    (total : a+b=4*m) (enough : 4*m*m-2*m+2≤a*b) : 2*m-6≤a := by
  by_contra! small
  have h : (a : Int) ≤ 2*(m : Int)-7 := by omega
  have h' : 2*(m : Int)-7 ≤ (b : Int) := by omega
  have signs := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
  have balance : (a : Int)+(b : Int)=4*(m : Int) := by omega
  have lower : 4*(m : Int)*(m : Int)-2*(m : Int)+2≤(a : Int)*(b : Int) := by
    have sub : 2*m≤4*m*m := by nlinarith
    exact_mod_cast enough
  have identity :
      (2*(m : Int)-7-(a : Int))*((b : Int)-(2*(m : Int)-7)) =
        (2*(m : Int)-7)*(2*(m : Int)+7)-(a : Int)*(b : Int) := by
    have bForm : (b : Int)=4*(m : Int)-(a : Int) := by omega
    rw [bForm]
    ring
  rw [identity] at signs
  nlinarith only [lower,signs,show (m : Int)≤24 by omega]

theorem clean_even {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : Nat}
    (lo : 19≤m) (hi : m≤19) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (size : Fintype.card V=4*m)
    (enough : 4*m*m-2*m+2≤G.edgeFinset.card) :
    defect G part≤2*m-2 ∧
      Nonempty (Cleaned G part (4*m-1) (2*m-6) 13) := by
  let count := fun s => Nat.card (BipartiteDisconnectedGRS.Part part s)
  have sum : count false+count true=4*m :=
    ((odd19HistoricalClean% Erdos556External.Odd62FirstBipartiteClean.shores_total) part).trans size
  have edgeCeiling : G.edgeFinset.card≤count false*count true :=
    BipartiteVertexDeletion.trivial_edges G part cross
  have prodEnough := enough.trans edgeCeiling
  have sides (s : Bool) : 2*m-6≤count s := by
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
  by_cases large : ∀ s, 2*m-5≤count s
  · have budget :
        (odd19HistoricalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
          (1+1)*(2*m-5-1-12) := by
      rw [defect_eq] at few
      exact Nat.lt_of_le_of_lt few (by omega)
    have clean := odd19HistoricalTrim% 1 (2*m-5) 12 (by omega) V G part cross large budget
    simpa only [size,show 2*m-5-1=2*m-6 by omega] using clean
  push Not at large
  obtain ⟨s,small⟩ := large
  have edge : count false*count true=1408 := by
    have low := sides s
    cases s
    · rw [show count false=32 by omega, show count true=44 by omega]
    · rw [show count false=44 by omega, show count true=32 by omega]
  have budget :
      (odd19HistoricalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
        (0+1)*(2*m-6-0-12) := by
    change count false*count true-G.edgeFinset.card < _
    have m19 : m=19 := by omega
    subst m
    omega
  obtain ⟨C⟩ := odd19HistoricalTrim% 0 (2*m-6) 12 (by omega) V G part cross sides budget
  exact ⟨⟨C.carrier,C.finite,C.included,C.size.trans' (by omega),C.shores,C.minimum,C.defect_le⟩⟩

#print axioms clean_even
end
end Erdos556External.Odd19FirstClean
