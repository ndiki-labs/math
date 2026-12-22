module
import all Erdos556External.ThreeSegmentGrowth
import all Erdos556External.ShortOutsideEight

/-! Private candidate, Christian Hissibini. Source r85 threshold116,
Linkage from a reference triangle: the extreme departures have distance
8<=mu<=p/3. This consumes ANY real exterior route of at least three
edges, shortens it to3..8, grows it to mu-1/mu and extends P by1/2.
Existence of a route and the two physical attachments remains explicit. -/
namespace Erdos556External.ThreeSegmentRoute
open SimpleGraph Erdos556.OddWindows PathExtension
open scoped Classical
universe u
set_option autoImplicit false

theorem extend_from_any_exterior_route {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (i j:Fin (p+1)) (pLong:61 ≤ p) (long:3 ≤ q) (separated:i.val+8 ≤ j.val)
    (length:3*(j.val-i.val) ≤ p)
    (enter:G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave:G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨r,lo,hi,R,first,last,rapart⟩:=ShortOutsideEight.shorten_eight
      G minimum (by omega) P Q long apart ready
    apply ThreeSegmentGrowth.extend_from_exterior_route G minimum margin bLong order pCap mCap
      P R rapart i j pLong lo (by omega) length
    · rw [first];exact enter
    · rw [last];exact leave

#check extend_from_any_exterior_route
#print axioms extend_from_any_exterior_route
end Erdos556External.ThreeSegmentRoute
