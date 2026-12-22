module
public meta import Lean.PrivateName
import all C28LongContactCounts

namespace Erdos556External.C26LongContactCounts
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

macro "c28Count%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C28LongContactCounts name.getId.eraseMacroScopes))

local notation "Po" => c28Count% Erdos556External.C28LongContactCounts.previous
local notation "Co" => c28Count% Erdos556External.C28LongContactCounts.compatible
local notation "Tr" => c28Count% Erdos556External.C28LongContactCounts.trailing
local notation "nextTr" => c28Count% Erdos556External.C28LongContactCounts.next_trailing
local notation "stepAt" => c28Count% Erdos556External.C28LongContactCounts.step
local notation "stateAt" => c28Count% Erdos556External.C28LongContactCounts.win
local notation "valueAt" => c28Count% Erdos556External.C28LongContactCounts.score
local notation "stepOk" => c28Count% Erdos556External.C28LongContactCounts.step_ok
local notation "valueOk" => c28Count% Erdos556External.C28LongContactCounts.score_ok
local notation "allowed" => c28Count% Erdos556External.C28LongContactCounts.Window.Allowed


private theorem previous_eq (f : Nat → Nat) (n i : Nat) :
    Po f n i = (if i≤n then f (n-i) else 0) := rfl

private theorem compatible_iff (a b : Nat) :
    Co a b ↔ a=0 ∨ b=0 ∨ (a≤1 ∧ b≤1) := Iff.rfl

private theorem limit23 (i : Fin 70) : valueAt 23 i.val≤19 := by
  have all : ∀ v : Fin 70,valueAt 23 v.val≤19 := by decide +kernel
  exact all i

private theorem limit24 (i : Fin 70) : valueAt 24 i.val≤20 := by
  have all : ∀ v : Fin 70,valueAt 24 v.val≤20 := by decide +kernel
  exact all i

/-- The two contact bounds used at orders 23 and 24. -/
theorem bound (f : Nat → Nat) (n : Nat) (fit : n≤24)
    (atMost : ∀ (k : Nat), f k≤4) (adjacent : ∀ (k : Nat), f k+f (k+1)≤4)
    (distant : ∀ (i j : Nat), (i + 2 ≤ j) → (j ≤ i + 5) → (0 < f i) → (0 < f j) → f i ≤ 1 ∧ f j ≤ 1)
    (noRun : ∀ (i : Nat), ¬(0<f i ∧ 0<f (i+1) ∧ 0<f (i+2) ∧ 0<f (i+3))) :
    ∑ k ∈ Finset.range n,f k≤(if n≤23 then 19 else 20) := by
  have permitted (t : Nat) : allowed (Tr f t) (f t) := by
    have adj : f t+Po f t 1≤4 := by
      simp only [previous_eq]
      split_ifs with h
      · have cap := adjacent (t-1)
        rwa [show t-1+1=t by omega,Nat.add_comm] at cap
      simpa only [Nat.add_zero] using atMost t
    have far (gap : Nat) (lo : 2≤gap) (hi : gap≤5) :
        Co (f t) (Po f t gap) := by
      simp only [previous_eq,compatible_iff]
      split_ifs with h
      · by_cases here : f t=0
        · exact Or.inl here
        by_cases there : f (t-gap)=0
        · exact Or.inr (Or.inl there)
        have paid := distant (t-gap) t (by omega) (by omega) (by omega) (by omega)
        exact Or.inr (Or.inr ⟨paid.2,paid.1⟩)
      exact Or.inr (Or.inl rfl)
    have run : ¬(0<f t ∧ 0<Po f t 1 ∧ 0<Po f t 2 ∧ 0<Po f t 3) := by
      intro ⟨curr,one,two,three⟩
      have t3 : 3≤t := by
        by_contra! h
        simpa only [previous_eq,ite_eq_right (by omega : ¬3≤t),Nat.lt_irrefl] using three
      have h1 : 1≤t := by omega
      have h2 : 2≤t := by omega
      simp only [previous_eq,ite_eq_left h1,ite_eq_left h2,ite_eq_left t3] at one two three
      exact noRun (t-3) ⟨three,(by rwa [show t-3+1=t-2 by omega]),
        (by rwa [show t-3+2=t-1 by omega]),(by rwa [show t-3+3=t by omega])⟩
    exact ⟨atMost t,adj,far 2 (by decide) (by decide),far 3 (by decide) (by decide),
      far 4 (by decide) (by decide),far 5 (by decide) (by decide),run⟩
  have evolves (k : Nat) (small : k≤26) :
      ∃ i<70,stateAt i=Tr f k ∧ (∑ j ∈ Finset.range k,f j)≤valueAt k i := by
    induction k with
    | zero => exact ⟨0,by decide,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨i,iSmall,old,credited⟩ := ih (by omega)
      have cSmall : f k<5 := by have := atMost k;omega
      have admissible : allowed (stateAt i) (f k) := old.symm ▸ permitted k
      obtain ⟨valid,new⟩ := stepOk iSmall cSmall admissible
      refine ⟨stepAt i (f k),valid,?_ ,?_⟩
      · rw [new,old,nextTr]
      rw [Finset.sum_range_succ]
      exact (Nat.add_le_add_right credited _).trans (valueOk (by omega) iSmall cSmall valid)
  by_cases early : n≤23
  · rw [ite_eq_left early]
    obtain ⟨i,small,_,paid⟩ := evolves 23 (by decide)
    have related : Finset.range n ⊆ Finset.range 23 := Finset.range_mono early
    exact (Finset.sum_le_sum_of_subset_of_nonneg related (fun _ _ _=>Nat.zero_le _)).trans
      (paid.trans (limit23 ⟨i,small⟩))
  rw [ite_eq_right early]
  obtain ⟨i,small,_,paid⟩ := evolves 24 (by decide)
  have related : Finset.range n ⊆ Finset.range 24 := Finset.range_mono fit
  exact (Finset.sum_le_sum_of_subset_of_nonneg related (fun _ _ _=>Nat.zero_le _)).trans
    (paid.trans (limit24 ⟨i,small⟩))

#print axioms bound
end Erdos556External.C26LongContactCounts
