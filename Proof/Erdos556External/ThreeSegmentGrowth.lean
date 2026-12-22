module
import all Erdos556External.ThreeSegmentExtension

/-! Private candidate, Christian Hissibini. Source r85 threshold-116,
section Linkage from a reference triangle, and odd ramp137: iterate the
three-segment extension up to mu-1 or mu. Every intermediate path has
the prescribed ends and avoids ALL of P. Actual initial routes and their
attachments remain explicit inputs; recruitment is a separate obligation. -/
namespace Erdos556External.ThreeSegmentGrowth
open SimpleGraph Erdos556.OddWindows PathExtension
open TwoPathExtension (OutsideExtension bridge_detour)
open scoped Classical
universe u
set_option autoImplicit false

private theorem grow_by_gap {V:Type u} [Fintype V] {p δ b m target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (P:Path G.Adj (p+1)) (absent:¬Extends P) (pLong:61 ≤ p)
    (length:3*target ≤ p) (u v:V) (gap q:Nat) (sum:q+gap=target) (long:3 ≤ q)
    (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (first:Q.vertex ⟨0,by omega⟩=u) (last:Q.vertex ⟨q,by omega⟩=v):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=u ∧ R.vertex ⟨r,by omega⟩=v ∧
      ∀i j,P.vertex i≠R.vertex j := by
  induction gap using Nat.strong_induction_on generalizing q with
  | ind gap ih =>
    by_cases near:target ≤ q+1
    · exact ⟨q,by omega,by omega,Q,first,last,apart⟩
    · have bound:3*q+6 ≤ p := by omega
      rcases ThreeSegmentExtension.extend G minimum margin bLong order pCap mCap P Q apart
          pLong long bound with ready|outside
      · exact False.elim (absent ready)
      · obtain ⟨d,dl,du,R,rf,rl,rapart⟩:=outside
        apply ih (target-(q+d)) (by omega) (q+d) (by omega) (by omega) R rapart
        · exact rf.trans first
        · exact rl.trans last

/-- Actual growth, with no supplied growth oracle or maximal-path certificate. -/
theorem grow_outside {V:Type u} [Fintype V] {p q δ b m target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (absent:¬Extends P) (pLong:61 ≤ p) (long:3 ≤ q) (short:q ≤ target)
    (length:3*target ≤ p):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  exact grow_by_gap G minimum margin bLong order pCap mCap P absent pLong length
    (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) (target-q) q (by omega) long Q apart rfl rfl

/-- A recruited short exterior route and its two physical attachments
force a one/two-edge extension at the three-segment separation. -/
theorem extend_from_exterior_route {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (pLong:61 ≤ p) (long:3 ≤ q) (short:i.val+q ≤ j.val)
    (length:3*(j.val-i.val) ≤ p)
    (enter:G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lower,upper,R,first,last,rapart⟩:=grow_outside G minimum margin bLong order pCap mCap
      P Q apart ready pLong long (target:=j.val-i.val) (by omega) length
    apply bridge_detour P R rapart i j (by omega) (by omega) (by omega)
    · rw [first];exact enter
    · rw [last];exact leave

#check grow_outside
#print axioms grow_outside
#check extend_from_exterior_route
#print axioms extend_from_exterior_route
end Erdos556External.ThreeSegmentGrowth
