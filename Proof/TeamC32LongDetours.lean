module
import all C46CyclicOrderNumbers
import all Odd26LongDetoursBlock
import all OddWeightedSparseRecruitment
import all Odd24OrdinaryLongNumbers
import all OddTenWindowPressure

/-! Numerical window bounds and weighted detour growth for C32. -/
namespace Erdos556External.TeamC32LongDetours

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd26LongDetoursBlock (contactCap)

set_option autoImplicit false

open Odd24OrdinaryLongNumbers (limit)

private theorem select {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (long : 7≤q) :
    ∃ h : Nat,∃ room : h+3≤q,
      TwoPathExtension.fourSum
        (fun i=>PathDoubleSweep.contacts P (TwoPathExtension.firstRows Q h room i))≤limit p q := by
  by_cases special : q=10
  · subst q
    by_cases useDiagonal : OddReducedWindowBudget.limit p 10≤(4*p+40)/9
    · simpa only [limit,ite_eq_left rfl,if_true,min_eq_left useDiagonal] using
        OddReducedWindowBudget.select G P Q apart absent long
    simpa only [limit,ite_eq_left rfl,if_true,min_eq_right (by omega :
      (4*p+40)/9≤OddReducedWindowBudget.limit p 10)] using
        OddTenWindowPressure.select G P Q apart absent
  simpa only [limit,ite_eq_right special] using OddReducedWindowBudget.select G P Q apart absent long

def WeightedMargin (s d p q a : Nat) : Prop :=
  17≤p ∧
  2*(a-1)+3*q+limit p q+(s-1)<4*(d-1)+p+2+6 ∧
  contactCap p a+a*((q+2)/2)+(s-1)<a*(d-1)+p+q+2+a

def LongMargin (s d p q a : Nat) : Prop :=
  C46CyclicOrderNumbers.LongMargin s d p q a ∨ WeightedMargin s d p q a

instance (s d p q a : Nat) : Decidable (WeightedMargin s d p q a) := by
  unfold WeightedMargin
  infer_instance

instance (s d p q a : Nat) : Decidable (LongMargin s d p q a) := by
  unfold LongMargin
  infer_instance

def detour (s d p q : Nat) : Bool :=
  decide (LongMargin s d p q 4) ||
    decide (LongMargin s d p q 5) || decide (LongMargin s d p q 6)

theorem detour_sound {s d p q : Nat} (checked : detour s d p q = true) :
    ∃ a,4≤a ∧ a≤6 ∧ LongMargin s d p q a := by
  unfold detour at checked
  rcases Bool.or_eq_true_iff.mp checked with early | last
  · rcases Bool.or_eq_true_iff.mp early with first | second
    · exact ⟨4,by decide,by decide,of_decide_eq_true first⟩
    · exact ⟨5,by decide,by decide,of_decide_eq_true second⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true last⟩

theorem extend {V : Type} [Fintype V] {s d p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,d-1≤degree G.Adj v) (size : Fintype.card V=s-1)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (long : 7≤q)
    (numeric : ∃ a,4≤a ∧ a≤6 ∧ LongMargin s d p q a) :
    Extends P ∨ OutsideExtension P Q := by
  obtain ⟨a,low,high,old|weighted⟩ := numeric
  · unfold C46CyclicOrderNumbers.LongMargin at old
    rw [←size] at old
    exact OddLongDetoursCropped.extend G minimum P Q apart long ⟨a,low,high,old⟩
  by_cases ready : Extends P
  · exact Or.inl ready
  obtain ⟨h,room,window⟩ := select G P Q apart ready long
  obtain ⟨pLong,first,second⟩ := weighted
  rw [←size] at first second
  exact Odd26LongDetoursBlock.extend_from_window OddWeightedSparseRecruitment.recruit
    G minimum P Q apart pLong long h room (limit p q) window ⟨a,low,high,first,second⟩

#print axioms extend

end Erdos556External.TeamC32LongDetours
