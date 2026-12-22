module
import all Odd33TriangleDouble9

namespace Erdos556External.C43TriangleOutside

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem count {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : p+29≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) (noStandard : ¬Extends P)
    (source : Outside P) (U : Finset (Exterior P Q apart))
    (members : ∀ z,z∈U ↔ G.Adj source.val z.val.val) :
    14≤U.card+(q+2)/2 := by
  classical
  let T := liftOutside P Q apart
  have prior := BicycleLengthBound.contacts_sparse G P noStandard source.val source.property
  have within := Odd33TriangleDouble9.charge_one G Q source.val free
  have split := ShortWindowDetours.two_path_degree_split G P Q apart source
  have count := ShortWindowDetours.exterior_contacts G P Q apart source
  change degree G.Adj source.val=contacts P source.val+contacts Q source.val+
    outsideContacts T source at split
  change outsideContacts T source=Nat.card {z : Exterior P Q apart // G.Adj source.val z.val.val} at count
  rw [Nat.card_eq_fintype_card,Fintype.card_of_subtype U members] at count
  have low := minimum source.val
  omega

#print axioms count
end Erdos556External.C43TriangleOutside
