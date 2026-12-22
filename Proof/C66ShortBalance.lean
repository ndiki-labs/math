module
public meta import Lean.PrivateName
import all C66ShortFiveWindow

/-! Private Erdős #556 collaboration under Christian Hissibini.
A four-row window at short detour lengths for the margin 20. -/
namespace Erdos556External.C66ShortBalance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
universe u
set_option autoImplicit false

macro "short20BudgetFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem sum_seven (f : Fin 7 → Nat) :
    (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have all : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  rw [all]
  simp only [Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),
    Finset.sum_singleton,Nat.add_assoc]

theorem balance {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (wide : 16 ≤ p) (lower : 3 ≤ q) (upper : q ≤ 6) (noStandard : ¬Extends P) :
    ∃ R : Path G.Adj (q+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨q,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      (∀ i j,P.vertex i≠R.vertex j) ∧
      ∃ h : Nat,∃ room : h+3≤q,
        fourSum (fun r=>contacts P (firstRows R h room r))+
          fourSum (fun r=>contacts R (firstRows R h room r))≤p+q+18 := by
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
    exact C66ShortFiveWindow.balance G P Q apart noStandard wide
  by_cases small : q≤4
  · let S := Q.window (D := 3) ⟨0,by omega⟩
    have budget := (short20BudgetFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P S
      (fun i j=>by simpa only [S,Path.window,Nat.zero_add] using apart i ⟨j.val,by have := j.isLt;omega⟩)
      noStandard (firstRows Q 0 lower) (fun r=>r) (fun _ _ eq=>eq) (fun _=>rfl)
    have physical := boundQ 0 lower
    exact ⟨Q,rfl,rfl,apart,0,lower,by omega⟩
  have six : q=6 := by omega
  subst q
  let c (j : Fin 7) := contacts P (Q.vertex j)
  have total := contacts_total G P Q apart noStandard
  change (∑ j : Fin 7,c j)≤p+7 at total
  rw [sum_seven] at total
  have overlap : 2*c 3≤p+2 := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 3)
    (fun i=>apart i 3)
  by_cases first : c 0+c 1+c 2+c 3≤p
  · refine ⟨Q,rfl,rfl,apart,0,by decide,?_⟩
    have physical := boundQ 0 (by decide)
    change c 0+c 1+c 2+c 3+fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r))≤p+24
    omega
  refine ⟨Q,rfl,rfl,apart,3,by decide,?_⟩
  have physical := boundQ 3 (by decide)
  change c 3+c 4+c 5+c 6+fourSum (fun r=>contacts Q (firstRows Q 3 (by decide) r))≤p+24
  omega

#print axioms balance

end Erdos556External.C66ShortBalance
