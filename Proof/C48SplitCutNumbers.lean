module
import Mathlib.Data.Nat.Choose.Basic
import all Erdos556External.FiniteBooleanRows

namespace Erdos556External.C48SplitCutNumbers
set_option autoImplicit false

def Rank (q r t delta cross : Nat) : Prop :=
  q+1≤2*delta ∧ cross<(t-r+1)*delta ∧ ∀ i : Fin r,1≤i.val → 2*(cross/(t-r+i.val+1))+i.val<q

instance (q r t delta cross : Nat) : Decidable (Rank q r t delta cross) := by unfold Rank; infer_instance

def Close (q delta inner : Nat) : Prop :=
  (∀ a : Fin (q+1),delta≤a.val → 2*a.val≤q → 2*inner<(q-1-a.val)*a.val) ∨ (q=31 ∧ 15≤delta ∧ inner<119)

instance (q delta inner : Nat) : Decidable (Close q delta inner) := by unfold Close; infer_instance

def Anchors (q r t delta inner cross p : Nat) : Prop :=
  1≤p ∧ p≤r ∧ 4*(p-1)+3≤q ∧ 4*(p-1)<delta ∧
  (∀ i : Fin p,∀ m : Fin (q+1),(t-r+i.val+1)*m.val≤cross → inner<Nat.choose (q-m.val-(4*i.val-2)) 2) ∧
  (∀ i : Fin p,1≤i.val → inner<(delta-(4*i.val-2)-1)*(delta-(4*i.val-2)-1)) ∧
  (∀ h : Fin (4*(p-1)+1),Close (q-h.val) (delta-h.val) inner) ∧
  (∀ j : Fin r,p≤j.val → 2*(cross/(t-r+j.val+1))+j.val<q)

instance (q r t delta inner cross p : Nat) : Decidable (Anchors q r t delta inner cross p) := by
  unfold Anchors
  infer_instance

def Row (q r t delta inner cross plan : Nat) : Prop :=
  let minimum := max delta (q-1-inner)
  if plan=0 then inner+4≤q ∧ 2*(cross/(t-r+1))+r≤q
  else if plan=1 then Rank q r t minimum cross
  else if plan=8 then
    let half := (q+r)/2
    q+r=2*half ∧ 3≤2*half ∧ half≤q ∧ 1≤delta ∧ half+(t-r)≤delta+t ∧ cross<(t-r+1)*(q+1-half)
  else Anchors q r t minimum inner cross (plan-1)

instance (q r t delta inner cross plan : Nat) : Decidable (Row q r t delta inner cross plan) := by
  unfold Row
  split <;> first | infer_instance | (split <;> first | infer_instance | (split <;> infer_instance))

def Valid (q r t delta budget : Nat) (plans : List Nat) : Prop :=
  3≤q ∧ 1≤r ∧ r≤t ∧ plans.length=budget+1 ∧
  ∀ i : Fin (budget+1),Row q r t delta i.val (budget-i.val) (plans[i.val]?.getD 0)

instance (q r t delta budget : Nat) (plans : List Nat) : Decidable (Valid q r t delta budget plans) := by
  unfold Valid
  infer_instance

end Erdos556External.C48SplitCutNumbers
