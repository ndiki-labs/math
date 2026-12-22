module
public meta import Lean.PrivateName
import all C64ShortFiveWindow
import all C64ShortSixWindow

/-! Private Erdős #556 collaboration under Christian Hissibini.
A four-row window at short detour lengths for the margin 18. -/
namespace Erdos556External.C64ShortBalance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
universe u
set_option autoImplicit false

macro "short18BudgetFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem balance {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (wide : 14 ≤ p) (lower : 3 ≤ q) (upper : q ≤ 6) (noStandard : ¬Extends P) :
    ∃ R : Path G.Adj (q+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨q,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      (∀ i j,P.vertex i≠R.vertex j) ∧
      ∃ h : Nat,∃ room : h+3≤q,
        fourSum (fun r=>contacts P (firstRows R h room r))+
          fourSum (fun r=>contacts R (firstRows R h room r))≤p+q+17 := by
  have boundQ (h : Nat) (room : h+3≤q) :
      fourSum (fun r=>contacts Q (firstRows Q h room r))≤4*q := by
    have each (r : Fin 4) : contacts Q (firstRows Q h room r)≤q :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q ⟨h+r.val,by have := r.isLt;omega⟩
    have a := each 0
    have b := each 1
    have c := each 2
    have d := each 3
    change contacts Q (firstRows Q h room 0)+contacts Q (firstRows Q h room 1)+
      contacts Q (firstRows Q h room 2)+contacts Q (firstRows Q h room 3) ≤ 4*q
    omega
  by_cases five : q=5
  · subst q
    exact C64ShortFiveWindow.balance G P Q apart noStandard wide
  by_cases small : q≤4
  · let S := Q.window (D := 3) ⟨0,by omega⟩
    have budget := (short18BudgetFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P S
      (fun i j=>by simpa only [S,Path.window,Nat.zero_add] using apart i ⟨j.val,by have := j.isLt;omega⟩)
      noStandard (firstRows Q 0 lower) (fun r=>r) (fun _ _ eq=>eq) (fun _=>rfl)
    have physical := boundQ 0 lower
    exact ⟨Q,rfl,rfl,apart,0,lower,by omega⟩
  have six : q=6 := by omega
  subst q
  exact C64ShortSixWindow.balance G P Q apart noStandard wide

#print axioms balance

end Erdos556External.C64ShortBalance
