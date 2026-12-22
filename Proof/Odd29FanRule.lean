module
import all Odd29FanData

namespace Erdos556External.Odd29FanRule
open Odd34FanData Odd35LowPattern Odd35LocalRoute Odd29FanData
set_option autoImplicit false

abbrev Need (q : Nat) := List (Label q×Label q)

def fits {q : Nat} (S : Bounds q) (rule : Need q) : Prop :=
  (rule.all fun pair=>S.known pair.1 pair.2)=true

instance {q : Nat} (S : Bounds q) (rule : Need q) : Decidable (fits S rule) := by
  unfold fits
  infer_instance

structure DirectRule (q : Nat) where
  need : Need q
  route : List (Label q)

structure PayRule (q : Nat) where
  need : Need q
  plan : Cover q

def DirectRule.valid {q : Nat} (R : DirectRule q) : Prop :=
  Detour (q:=q) 0 (Fin.ofNat _ q) R.route (fun a b=>(a,b)∈R.need)

instance {q : Nat} (R : DirectRule q) : Decidable R.valid := by
  unfold DirectRule.valid
  infer_instance

def extraEdge {q : Nat} (need : Need q) (i j : Label q) :
    Option (Label q)→Option (Label q)→Prop
  | some a,some b => (a,b)∈need
  | none,some b | some b,none => b=i ∨ b=j
  | none,none => False

instance {q : Nat} (need : Need q) (i j : Label q) (a b : Option (Label q)) :
    Decidable (extraEdge need i j a b) := by
  cases a <;> cases b <;> unfold extraEdge <;> infer_instance

def PayRule.valid {q : Nat} (R : PayRule q) : Prop :=
  let P := R.plan
  P.rows.Nodup ∧
  (P.rows.all (fun i=>P.carrier.contains i)=true) ∧
  Chain 0 P.carrier (fun a b=>(a,b)∈R.need) ∧
  (P.rows.all (fun i=>P.rows.all (fun j=>decide (i≠j →
    Detour (q:=q) (some (0:Label q)) (some (Fin.ofNat _ q)) (P.openAt i j) (extraEdge R.need i j))))=true) ∧
  (P.absent.all fun record=>decide (Detour (q:=q) 0 (Fin.ofNat _ q) record.2
    (fun a b=>(a,b)∈R.need ∨ sameEdge a b record.1.1 record.1.2=true)))=true

instance {q : Nat} (R : PayRule q) : Decidable R.valid := by
  unfold PayRule.valid
  infer_instance

theorem DirectRule.realize {q : Nat} (R : DirectRule q) (S : Bounds q)
    (valid : R.valid) (usable : fits S R.need) : certBounds S R.route := by
  obtain ⟨lo,hi,first,last,once,steps⟩ := valid
  exact ⟨lo,hi,first,last,once,fun k=>List.all_eq_true.mp usable _ (steps k)⟩

def PayRule.usable {q : Nat} (R : PayRule q) (S : Bounds q) : Prop :=
  fits S R.need ∧ Odd29FanData.Numerical S R.plan

instance {q : Nat} (R : PayRule q) (S : Bounds q) : Decidable (R.usable S) := by
  unfold PayRule.usable
  infer_instance

theorem PayRule.realize {q : Nat} (R : PayRule q) (S : Bounds q)
    (valid : R.valid) (usable : R.usable S) : Odd29FanData.Valid S R.plan := by
  obtain ⟨usable,budget⟩ := usable
  obtain ⟨rows,inside,⟨unique,edges⟩,covered,absent⟩ := valid
  refine ⟨rows,inside,⟨unique,fun k=>List.all_eq_true.mp usable _ (edges k)⟩,?_,?_,budget⟩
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
    exact List.all_eq_true.mp usable _ data
  apply List.all_eq_true.mpr
  intro record mem
  apply decide_eq_true
  obtain ⟨lo,hi,first,last,nodup,steps⟩ := of_decide_eq_true (List.all_eq_true.mp absent record mem)
  refine ⟨lo,hi,first,last,nodup,fun k=>?_⟩
  rcases steps k with edge|added
  · exact Or.inl (List.all_eq_true.mp usable _ edge)
  exact Or.inr added

#print axioms PayRule.realize
end Erdos556External.Odd29FanRule
