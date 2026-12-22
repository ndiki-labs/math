module
public meta import Lean.PrivateName

import all Odd60BipartiteDeparture

/-! Use the verified alternating path argument at the even starting order,
where the missing-edge budget allows deletion of one vertex. -/
namespace Erdos556External.OddLowFirstClean

open SimpleGraph BipartiteLayerTransport RamseyC9 Erdos556.OddWindows
open Odd62GreedyRoutes Odd62DensePaths Odd62FirstBipartiteClean
open scoped Classical
noncomputable section
set_option autoImplicit false
universe u

macro "oddLowHistoricalClean%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean name.getId))
macro "oddLowHistoricalTrim%" steps:term:max shore:term:max degree:term:max room:term:max
    vertices:term:max graph:term:max part:term:max cross:term:max stock:term:max
    budget:term:max : term => do
  let decl := Lean.mkIdent (Lean.mkPrivateNameCore `Odd62FirstBipartiteClean
    `Erdos556External.Odd62FirstBipartiteClean.trim)
  `(@$decl $steps $shore $degree $room $vertices _ _ $graph _ $part $cross $stock $budget)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def required (m d : Nat) := if d≤24 then m+10 else m+12

private theorem shore_test {m a b d : Nat} (lo : 15≤m) (hi : m≤16)
    (total : a+b=4*m) (miss : d≤2*m-2) (strong : 4*m*m-2*m+2+d≤a*b) :
    required m d≤a ∧ (a<required m d+1→d<required m d-12) := by
  have facts : ∀ n : Fin 17,15≤n.val → ∀ i : Fin 65, i.val≤4*n.val →
      ∀ j : Fin 31,j.val≤2*n.val-2 →
      4*n.val*n.val-2*n.val+2+j.val≤ i.val*(4*n.val-i.val) →
      required n.val j.val≤ i.val ∧ (i.val<required n.val j.val+1 → j.val<required n.val j.val-12) := by
    decide +kernel
  apply facts ⟨m,by omega⟩ lo ⟨a,by omega⟩ (by simp;omega) ⟨d,by omega⟩ miss
  change _ ≤ a*(4*m-a)
  rwa [show 4*m-a=b by omega]

theorem clean_even {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : Nat}
    (lo : 15≤m) (hi : m≤16) (part : V → Bool)
    (cross : ∀ x y,G.Adj x y → part x≠part y)
    (size : Fintype.card V=4*m)
    (enough : 4*m*m-2*m+2≤G.edgeFinset.card) :
    defect G part≤2*m-2 ∧
      Nonempty (Cleaned G part (4*m-1) (required m (defect G part)) 13) := by
  let count := fun s => Nat.card (BipartiteDisconnectedGRS.Part part s)
  have sum : count false+count true=4*m :=
    ((oddLowHistoricalClean% Erdos556External.Odd62FirstBipartiteClean.shores_total) part).trans size
  have edgeCeiling : G.edgeFinset.card≤count false*count true :=
    BipartiteVertexDeletion.trivial_edges G part cross
  have cap := BalancedCutProduct.product_cap (count false) (count true)
  rw [sum,show (4*m)*(4*m)=4*(4*m*m) by ring] at cap
  have few : defect G part≤2*m-2 := by
    rw [defect_eq]
    change count false*count true-G.edgeFinset.card≤2*m-2
    omega
  refine ⟨few,?_⟩
  let d := defect G part
  let k := required m d
  have room : 15≤k := by unfold k required;split <;> omega
  have stock (s : Bool) : k≤count s ∧ (count s<k+1→d<k-12) := by
    have h : 4*m*m-2*m+2+d≤count false*count true := by
      unfold d
      rw [defect_eq]
      change 4*m*m-2*m+2+(count false*count true-G.edgeFinset.card)≤_
      omega
    cases s
    · exact shore_test lo hi sum few h
    exact shore_test lo hi (by rw [Nat.add_comm];exact sum) few (by rw [Nat.mul_comm (count true)];exact h)
  by_cases all : ∀ s,k+1≤count s
  · have budget :
        (oddLowHistoricalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
          (1+1)*(k+1-1-12) := by
      have cost : d<(1+1)*(k+1-1-12) := by
        have m0 : d≤2*m-2 := few
        unfold k required;split <;> omega
      unfold d at cost
      rw [defect_eq] at cost
      exact cost
    have clean := oddLowHistoricalTrim% 1 (k+1) 12 (by omega) V G part cross all budget
    simpa only [size,Nat.add_sub_cancel] using clean
  push Not at all
  obtain ⟨s,h⟩ := all
  have budget : (oddLowHistoricalClean% Erdos556External.Odd62FirstBipartiteClean.missing) G part <
      (0+1)*(k-0-12) := by
    have cost := (stock s).2 h
    unfold d at cost
    rw [defect_eq] at cost
    rw [Nat.sub_zero,Nat.zero_add,Nat.one_mul]
    exact cost
  obtain ⟨C⟩ := oddLowHistoricalTrim% 0 k 12 (by omega) V G part cross (fun s=>(stock s).1) budget
  exact ⟨⟨C.carrier,C.finite,C.included,C.size.trans' (by omega),C.shores,C.minimum,C.defect_le⟩⟩

#print axioms clean_even
end
end Erdos556External.OddLowFirstClean
