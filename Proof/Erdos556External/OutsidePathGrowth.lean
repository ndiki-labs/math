module
import all Erdos556External.TwoPathExtension
import all Erdos556External.ShortOutsidePath

/-! Private structural consumer of BFG4.7. Christian Hissibini.
It iterates actual extensions inside the true complement, preserving the
prescribed endpoints. Initial exterior routes and attachments still need
to be recruited by the maximal-bicycle argument. -/
namespace Erdos556External.OutsidePathGrowth
open Erdos556.OddWindows
open Erdos556External.PathExtension
open Erdos556External.TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

private theorem grow_by_gap {V:Type u} [Fintype V] {edge:V → V → Prop} {p δ target:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (absent:¬Extends P) (length:6*(target-2) ≤ p)
    (u v:V) (gap q:Nat) (sum:q+gap=target) (long:3 ≤ q)
    (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (first:Q.vertex ⟨0,by omega⟩=u) (last:Q.vertex ⟨q,by omega⟩=v):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path edge (r+1),
      R.vertex ⟨0,by omega⟩=u ∧ R.vertex ⟨r,by omega⟩=v ∧
      ∀i j,P.vertex i≠R.vertex j := by
  induction gap using Nat.strong_induction_on generalizing q with
  | ind gap ih =>
    by_cases near:target ≤ q+1
    · exact ⟨q,by omega,by omega,Q,first,last,apart⟩
    · have bound:6*(q-2) ≤ p := by
        have monotone:=Nat.mul_le_mul_left 6 (show q-2 ≤ target-2 by omega)
        exact monotone.trans length
      rcases extend_two_paths symm loopless minimum dense P Q apart long bound with ready|outside
      · exact False.elim (absent ready)
      · obtain ⟨d,dl,du,R,rf,rl,rapart⟩:=outside
        apply ih (target-(q+d)) (by omega) (q+d) (by omega) (by omega) R rapart
        · exact rf.trans first
        · exact rl.trans last

/-- An actual short outside route grows to target-1 or target, while every
intermediate path remains outside all P and retains both prescribed ends.
No growth oracle, maximal-path certificate or family of returns is assumed. -/
theorem grow_outside {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ target:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (absent:¬Extends P) (long:3 ≤ q) (short:q ≤ target) (length:6*(target-2) ≤ p):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path edge (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  exact grow_by_gap symm loopless minimum dense P absent length
    (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) (target-q) q (by omega) long Q apart rfl rfl

/-- Consumer used by the maximal-bicycle proof: a real short exterior
route and two real attachments at compatible distance force extension.
The route and attachments are explicit scientific inputs, not recruited
by this theorem. -/
theorem extend_from_exterior_route {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (long:3 ≤ q) (short:i.val+q ≤ j.val)
    (length:6*(j.val-i.val-2) ≤ p)
    (enter:edge (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:edge (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lower,upper,R,first,last,rapart⟩:=grow_outside symm loopless minimum dense P Q apart ready long
      (target:=j.val-i.val) (by omega) length
    apply bridge_detour P R rapart i j (by omega) (by omega) (by omega)
    · rw [first];exact enter
    · rw [last];exact leave

/-- The actual-route consumer used on the D3 critical chain. The given
route may be arbitrarily long: the proved exterior shortening supplies
length3..9 and actual growth then matches the two attachment positions.
The existence of the initial route and its two attachments remains explicit. -/
theorem extend_from_any_exterior_route {V:Type u} [Fintype V] {edge:V → V → Prop} {p q δ:Nat}
    (symm:∀x y,edge x y → edge y x) (loopless:∀x,¬edge x x)
    (minimum:∀v,δ ≤ degree edge v) (dense:Fintype.card V+32 ≤ 4*δ)
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (long:3 ≤ q) (separated:i.val+9 ≤ j.val)
    (length:6*(j.val-i.val-2) ≤ p)
    (enter:edge (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:edge (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · have noTwo:¬∃R:Path edge (p+3),
        R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨p+2,by omega⟩=P.vertex ⟨p,by omega⟩ := by
      rintro ⟨R,first,last⟩
      exact ready ⟨2,by omega,by omega,R,first,last⟩
    obtain ⟨r,lower,upper,R,first,last,rapart⟩:=ShortOutsidePath.shorten_nine (edge:=edge)
      (fun {_ _} e=>symm _ _ e) loopless minimum dense P Q long apart noTwo
    apply extend_from_exterior_route symm loopless minimum dense P R rapart i j lower (by omega) length
    · rw [first];exact enter
    · rw [last];exact leave

#check extend_from_any_exterior_route
#print axioms extend_from_any_exterior_route
#check grow_outside
#print axioms grow_outside
#check extend_from_exterior_route
#print axioms extend_from_exterior_route
end Erdos556External.OutsidePathGrowth
