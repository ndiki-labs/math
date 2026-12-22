module
import all Erdos556External.ExactLongDetours
import all Erdos556External.Even47ShortDetours
import all Erdos556External.OddLowDetourNumerics
import all Erdos556External.ShortWindowDetours
import all Erdos556External.ShortOutsideEightFinite21
import all Erdos556External.CommonNeighborExtension

/-! Christian Hissibini, private. Three-segment growth at the adapted
offset, using the exact second-count inequality and the weaker
first-count constants needed at b≥16 and p≥45. -/
namespace Erdos556External.ThreeSegmentLowOffset

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false
theorem extend_large {V:Type u} [Fintype V] {p q δ b:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:11 ≤ b)
    (balance:7*p+180 < 3*Fintype.card V+36*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (pLong:25 ≤ p) (qLong:7 ≤ q) (length:3*q+6 ≤ p):
    Extends P ∨ OutsideExtension P Q := by
  have stock := Fintype.card_le_of_injective P.vertex P.injective
  rw [Fintype.card_fin] at stock
  exact ExactLongDetours.extend G minimum P Q apart qLong
    (OddLowDetourNumerics.witnesses bLong (by omega) qLong length margin balance)

/-- Both branches, preserving the actual full exterior of P. -/
theorem extend {V:Type u} [Fintype V] {p q δ b:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:11 ≤ b)
    (balance:7*p+180 < 3*Fintype.card V+36*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (pLong:25 ≤ p) (qLong:3 ≤ q) (length:3*q+6 ≤ p):
    Extends P ∨ OutsideExtension P Q := by
  by_cases small:q ≤ 6
  · exact Even47ShortDetours.extend G minimum (by omega) P Q apart (by omega) qLong small
  · exact extend_large G minimum margin bLong balance P Q apart pLong (by omega) length

private theorem grow_by_gap {V:Type u} [Fintype V] {p δ b target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:11 ≤ b)
    (balance:7*p+180 < 3*Fintype.card V+36*b)
    (P:Path G.Adj (p+1)) (absent:¬Extends P) (pLong:25 ≤ p)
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
      rcases extend G minimum margin bLong balance P Q apart
          pLong long bound with ready|outside
      · exact False.elim (absent ready)
      · obtain ⟨d,dl,du,R,rf,rl,rapart⟩:=outside
        apply ih (target-(q+d)) (by omega) (q+d) (by omega) (by omega) R rapart
        · exact rf.trans first
        · exact rl.trans last

/-- Actual growth, with no supplied growth oracle or maximal-path certificate. -/
theorem grow_outside {V:Type u} [Fintype V] {p q δ b target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:11 ≤ b)
    (balance:7*p+180 < 3*Fintype.card V+36*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (absent:¬Extends P) (pLong:25 ≤ p) (long:3 ≤ q) (short:q ≤ target)
    (length:3*target ≤ p):
    ∃r:Nat,target-1 ≤ r ∧ r ≤ target ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  exact grow_by_gap G minimum margin bLong balance P absent pLong length
    (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) (target-q) q (by omega) long Q apart rfl rfl

/-- A recruited short exterior route and its two physical attachments
force a one/two-edge extension at the three-segment separation. -/
theorem extend_from_exterior_route {V:Type u} [Fintype V] {p q δ b:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:11 ≤ b)
    (balance:7*p+180 < 3*Fintype.card V+36*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (pLong:25 ≤ p) (long:3 ≤ q) (short:i.val+q ≤ j.val)
    (length:3*(j.val-i.val) ≤ p)
    (enter:G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lower,upper,R,first,last,rapart⟩:=grow_outside G minimum margin bLong balance
      P Q apart ready pLong long (target:=j.val-i.val) (by omega) length
    apply bridge_detour P R rapart i j (by omega) (by omega) (by omega)
    · rw [first];exact enter
    · rw [last];exact leave

theorem extend_from_any_exterior_route {V:Type u} [Fintype V] {p q δ b:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:11 ≤ b)
    (balance:7*p+180 < 3*Fintype.card V+36*b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (pLong:25 ≤ p) (long:3 ≤ q) (separated:i.val+8 ≤ j.val)
    (length:3*(j.val-i.val) ≤ p)
    (enter:G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lo,hi,R,first,last,rapart⟩:=ShortOutsideEightFinite21.shorten_eight
      G minimum (by omega) P Q long apart ready
    apply extend_from_exterior_route G minimum margin bLong balance
      P R rapart i j pLong lo (by omega) length
    · rw [first];exact enter
    · rw [last];exact leave

#print axioms extend_from_any_exterior_route

end Erdos556External.ThreeSegmentLowOffset
