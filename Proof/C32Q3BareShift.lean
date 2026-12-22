module
import all C32Q3ContactKeep

namespace Erdos556External.C32Q3BareShift
set_option autoImplicit false

def previous (A : Fin 4 → Nat → Prop) (a : Nat) : Prop :=
  ∃ x, x+1=a ∧ A 3 x

noncomputable def offset (A : Fin 4 → Nat → Prop) (r : Fin 4) (a : Nat) : Nat := by
  classical
  exact match r.val with
  | 0 => if A 2 a ∨ previous A a then 3 else 2
  | 1 => 1
  | 2 => 2
  | _ => if A 0 a ∧ A 2 a then 4 else 3

theorem offset_range (A : Fin 4 → Nat → Prop) (r : Fin 4) (a : Nat) :
    (if r=0 then 2 else r.val) ≤ offset A r a ∧
      offset A r a≤(if r=0 then 3 else r.val+1) := by
  classical
  fin_cases r <;> simp [offset] <;> split <;> omega

theorem offset_limits (A : Fin 4 → Nat → Prop) (r : Fin 4) (a : Nat) :
    1≤offset A r a ∧ offset A r a≤4 := by
  classical
  fin_cases r <;> simp [offset] <;> split <;> omega

def Excluded (A : Fin 4 → Nat → Prop) : Prop :=
  ∀ (r s : Fin 4) {a b : Nat}, A r a → A s b → a≠b →
    r.val-s.val+(s.val-r.val)≤a-b+(b-a) →
    a-b+(b-a)≤r.val-s.val+(s.val-r.val)+1 → False

theorem one_to_one (A : Fin 4 → Nat → Prop) (no : Excluded A)
    (r s : Fin 4) (a b : Nat) (ha : A r a) (hb : A s b)
    (same : a+offset A r a=b+offset A s b) : r=s ∧ a=b := by
  classical
  wlog ordered : r≤s generalizing r s a b
  · have result := this s r b a hb ha same.symm (by omega)
    exact ⟨result.1.symm,result.2.symm⟩
  have hR := offset_range A r a
  have hS := offset_range A s b
  fin_cases r <;> fin_cases s <;> norm_num at ordered
  all_goals norm_num [offset] at same hR hS
  · refine ⟨rfl,?_⟩
    by_contra different
    apply no 0 0 ha hb different <;> omega
  · exfalso
    exact no 0 1 ha hb (by omega) (by omega) (by omega)
  · exfalso
    change a+(if A 2 a ∨ previous A a then 3 else 2)=b+2 at same
    by_cases paid : A 2 a ∨ previous A a
    · rw [ite_eq_left paid] at same
      rcases paid with yes|⟨x,hx,yes⟩
      · exact no 2 2 yes hb (by omega) (by omega) (by omega)
      exact no 3 2 yes hb (by omega) (by omega) (by omega)
    rw [ite_eq_right paid] at same
    exact paid (Or.inl ((show b=a by omega) ▸ hb))
  · exfalso
    change a+(if A 2 a ∨ previous A a then 3 else 2)=
      b+(if A 0 b ∧ A 2 b then 4 else 3) at same
    by_cases moved : A 0 b ∧ A 2 b
    · rw [ite_eq_left moved] at same
      by_cases paid : A 2 a ∨ previous A a
      · rw [ite_eq_left paid] at same
        exact no 0 0 ha moved.1 (by omega) (by omega) (by omega)
      rw [ite_eq_right paid] at same
      exact no 0 2 ha moved.2 (by omega) (by omega) (by omega)
    rw [ite_eq_right moved] at same
    by_cases paid : A 2 a ∨ previous A a
    · rw [ite_eq_left paid] at same
      have col : a=b := by omega
      rcases paid with yes|⟨x,hx,yes⟩
      · exact moved ⟨col ▸ ha,col ▸ yes⟩
      exact no 3 3 yes hb (by omega) (by omega) (by omega)
    rw [ite_eq_right paid] at same
    exact paid (Or.inr ⟨b,by omega,hb⟩)
  · exact ⟨rfl,by omega⟩
  · exfalso
    exact no 1 2 ha hb (by omega) (by omega) (by omega)
  · exfalso
    split at same <;> exact no 1 3 ha hb (by omega) (by omega) (by omega)
  · exact ⟨rfl,by omega⟩
  · exfalso
    split at same <;> exact no 2 3 ha hb (by omega) (by omega) (by omega)
  · refine ⟨rfl,?_⟩
    by_contra different
    split at same <;> split at same <;> exact no 3 3 ha hb different (by omega) (by omega)

end Erdos556External.C32Q3BareShift
