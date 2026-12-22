module
import all Odd29FanPaired
import all Odd29FanRule

namespace Erdos556External.Odd29FanPairedRule
open Odd34FanData Odd35LowPattern Odd35LocalRoute Odd29FanData Odd29FanRule
set_option autoImplicit false

structure PairRule (q : Nat) where
  need : Need q
  plan : Cover q
  first : Label q
  second : Label q

def PairRule.valid {q : Nat} (R : PairRule q) : Prop :=
  let W := R.plan
  W.rows.Nodup ∧ W.rows.length=4 ∧
  (W.rows.all (fun i=>W.rows.all (fun j=>decide (i≠j →
    Detour (q:=q) (some (0:Label q)) (some (Fin.ofNat _ q)) (W.openAt i j) (extraEdge R.need i j))))=true) ∧
  (W.absent.all fun record=>decide (Detour (q:=q) 0 (Fin.ofNat _ q) record.2
    (fun a b=>(a,b)∈R.need ∨ sameEdge a b record.1.1 record.1.2=true)))=true ∧
  (atIndex 0 W.rows 0,R.first)∈R.need ∧ (atIndex 0 W.rows 1,R.first)∈R.need ∧
  (atIndex 0 W.rows 2,R.second)∈R.need ∧ (atIndex 0 W.rows 3,R.second)∈R.need

instance {q : Nat} (R : PairRule q) : Decidable R.valid := by
  unfold PairRule.valid
  infer_instance

def PairRule.usable {q : Nat} (R : PairRule q) (S : Bounds q) : Prop :=
  fits S R.need ∧ capQ S R.plan+capExt S R.plan 0+capExt S R.plan 1≤q+7

instance {q : Nat} (R : PairRule q) (S : Bounds q) : Decidable (R.usable S) := by
  unfold PairRule.usable
  infer_instance

theorem PairRule.realize {q : Nat} (R : PairRule q) (S : Bounds q)
    (valid : R.valid) (usable : R.usable S) :
    Odd29FanPaired.Valid S R.plan R.first R.second := by
  obtain ⟨usable,budget⟩ := usable
  obtain ⟨rows,length,covered,absent,x₀,x₁,y₀,y₁⟩ := valid
  have present (a b : Label q) (mem : (a,b)∈R.need) : S.known a b=true :=
    List.all_eq_true.mp usable _ mem
  refine ⟨rows,length,?_,?_,present _ _ x₀,present _ _ x₁,present _ _ y₀,present _ _ y₁,budget⟩
  · apply List.all_eq_true.mpr
    intro i iRow
    apply List.all_eq_true.mpr
    intro j jRow
    apply decide_eq_true
    intro ne
    have checked := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp covered i iRow) j jRow) ne
    obtain ⟨lo,hi,first,last,nodup,steps⟩ := checked
    refine ⟨lo,hi,first,last,nodup,fun k=>?_⟩
    have data := steps k
    cases hx : atIndex (some (0:Label q)) (R.plan.openAt i j) k.val <;>
      cases hy : atIndex (some (0:Label q)) (R.plan.openAt i j) (k.val+1) <;>
      simp only [hx,hy,extraEdge,Odd29FanData.addPair] at data ⊢
    · exact data
    · exact data
    exact present _ _ data
  apply List.all_eq_true.mpr
  intro record mem
  apply decide_eq_true
  obtain ⟨lo,hi,first,last,nodup,steps⟩ := of_decide_eq_true (List.all_eq_true.mp absent record mem)
  refine ⟨lo,hi,first,last,nodup,fun k=>?_⟩
  rcases steps k with edge|added
  · exact Or.inl (present _ _ edge)
  exact Or.inr added

#print axioms PairRule.realize
end Erdos556External.Odd29FanPairedRule
