module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. Numerical certificate for the long
detour branch. Each checked row selects a number of common neighbours
between four and six. The two inequalities retain the exact integer
rounding used in the incidence proof. -/
namespace Erdos556External.Even47DetourMargins

set_option autoImplicit false

def upper (p : Nat) : Nat := if p≤47 then 8 else max 14 ((p-24)/3+1)

def first (p q a : Nat) : Prop :=
  3*(a-1)+3*q+(p+q+1)/((q+1)/4)<p+23

def second (k p q a : Nat) : Prop :=
  a*((p+5)/2)/2+a*((q+2)/2)<(a-4)*k+5*a+p+q+3

def sufficient (k p q a : Nat) : Bool :=
  decide (3*(a-1)+3*q+(p+q+1)/((q+1)/4)<p+23 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<(a-4)*k+5*a+p+q+3)

def row (k p q : Nat) : Bool := sufficient k p q 4 || (sufficient k p q 5 || sufficient k p q 6)

def verify (k : Nat) : Bool :=
  (List.range (2*k-2-48)).all fun i=>
    let p := 48+i
    (List.range (upper p-8)).all (fun j=>row k p (7+j))

theorem choose_count {k p q : Nat} (verified : verify k=true)
    (long : 48≤p) (cap : p≤2*k-3) (outside : 7≤q)
    (budget : q+2≤upper p) :
    ∃ a,4≤a ∧ a≤6 ∧ first p q a ∧ second k p q a := by
  unfold verify at verified
  have column := List.all_eq_true.mp verified (p-48) (List.mem_range.mpr (by omega))
  rw [show 48+(p-48)=p by omega] at column
  have selected := List.all_eq_true.mp column (q-7) (List.mem_range.mpr (by omega))
  rw [show 7+(q-7)=q by omega] at selected
  have certificate (a : Nat) (pass : sufficient k p q a=true) :
      first p q a ∧ second k p q a := by
    unfold first second
    exact of_decide_eq_true pass
  change (sufficient k p q 4 || (sufficient k p q 5 || sufficient k p q 6))=true at selected
  rcases Bool.or_eq_true_iff.mp selected with four | rest
  · exact ⟨4,by decide,by decide,certificate 4 four⟩
  rcases Bool.or_eq_true_iff.mp rest with five | six
  · exact ⟨5,by decide,by decide,certificate 5 five⟩
  · exact ⟨6,by decide,by decide,certificate 6 six⟩

#print axioms choose_count

end Erdos556External.Even47DetourMargins
