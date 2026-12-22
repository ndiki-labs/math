module
public meta import Lean.PrivateName

import all Odd60BipartiteDeparture

/-! Use the verified alternating path argument at the even starting order,
where the missing-edge budget allows deletion of one vertex. -/
namespace Erdos556External.OddSmallFirstClean

open SimpleGraph BipartiteLayerTransport RamseyC9 Erdos556.OddWindows
open Odd62GreedyRoutes Odd62DensePaths Odd62FirstBipartiteClean
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

macro "oddSmallHistoricalClean%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean name.getId))
macro "oddSmallHistoricalTrim%" steps:term:max shore:term:max degree:term:max room:term:max
    vertices:term:max graph:term:max part:term:max cross:term:max stock:term:max
    budget:term:max : term => do
  let decl := Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean
    `Erdos556External.Odd62FirstBipartiteClean.trim)
  `(@$decl $steps $shore $degree $room $vertices _ _ $graph _ $part $cross $stock $budget)

private theorem side_not_tiny {m a b : Nat} (lo : 17≤m) (hi : m≤18)
    (total : a+b=4*m) (enough : 4*m*m-2*m+2≤a*b) : 2*m-5≤a := by
  by_contra! small
  have h : (a : Int) ≤ 2*(m : Int)-6 := by omega
  have h' : 2*(m : Int)-6 ≤ (b : Int) := by omega
  have signs := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
  have balance : (a : Int)+(b : Int)=4*(m : Int) := by omega
  have lower : 4*(m : Int)*(m : Int)-2*(m : Int)+2≤(a : Int)*(b : Int) := by
    have sub : 2*m≤4*m*m := by nlinarith
    exact_mod_cast enough
  have identity :
      (2*(m : Int)-6-(a : Int))*((b : Int)-(2*(m : Int)-6)) =
        (2*(m : Int)-6)*(2*(m : Int)+6)-(a : Int)*(b : Int) := by
    have bForm : (b : Int)=4*(m : Int)-(a : Int) := by omega
    rw [bForm]
    ring
  rw [identity] at signs
  nlinarith only [lower,signs,show (m : Int)≤18 by omega]

theorem clean_even {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : Nat}
    (lo : 17≤m) (hi : m≤18) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (size : Fintype.card V=4*m)
    (enough : 4*m*m-2*m+2≤G.edgeFinset.card) :
    defect G part≤2*m-2 ∧
      Nonempty (Cleaned G part (4*m-1) (m+12) 13) := by
  let count := fun s => Nat.card (BipartiteDisconnectedGRS.Part part s)
  have sum : count false+count true=4*m :=
    ((oddSmallHistoricalClean% Erdos556External.Odd62FirstBipartiteClean.shores_total) part).trans size
  have edgeCeiling : G.edgeFinset.card≤count false*count true :=
    BipartiteVertexDeletion.trivial_edges G part cross
  have prodEnough := enough.trans edgeCeiling
  have sides (s : Bool) : 2*m-5≤count s := by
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
  by_cases large : ∀ s, m+13≤count s
  · have budget :
        (oddSmallHistoricalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
          (1+1)*(m+13-1-12) := by
      rw [defect_eq] at few
      exact Nat.lt_of_le_of_lt few (by omega)
    have clean := oddSmallHistoricalTrim% 1 (m+13) 12 (by omega) V G part cross large budget
    simpa only [size,show m+13-1=m+12 by omega] using clean
  push Not at large
  obtain ⟨s,small⟩ := large
  have low := sides s
  have reduced : m=17 := by omega
  subst m
  have edge : count false*count true=1131 := by
    cases s
    · rw [show count false=29 by omega, show count true=39 by omega]
    · rw [show count false=39 by omega, show count true=29 by omega]
  have budget :
      (oddSmallHistoricalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
        (0+1)*(29-0-12) := by
    change count false*count true-G.edgeFinset.card < _
    omega
  obtain ⟨C⟩ := oddSmallHistoricalTrim% 0 29 12 (by omega) V G part cross sides budget
  exact ⟨⟨C.carrier,C.finite,C.included,C.size.trans' (by omega),C.shores,C.minimum,C.defect_le⟩⟩

#print axioms clean_even
end
end Erdos556External.OddSmallFirstClean
