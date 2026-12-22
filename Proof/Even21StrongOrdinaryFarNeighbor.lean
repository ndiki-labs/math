module
import all Even21StrongFourFarNeighbor

namespace Erdos556External.Even21StrongOrdinaryFarNeighbor
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem exists_exterior {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 32≤δ) (roof : p≤39) (width : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (x : Outside P) :
    ∃ z : Exterior P Q apart,G.Adj x.val z.val.val := by
  classical
  let Z := Exterior P Q apart
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  have qCap : contacts Q x.val≤q+1 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  by_contra! missing
  letI : IsEmpty {z : Z // G.Adj x.val z.val.val} := ⟨fun z=>missing z.val z.property⟩
  have empty : Fintype.card {z : Z // G.Adj x.val z.val.val}=0 := Fintype.card_eq_zero
  rw [empty] at lower
  omega

#print axioms exists_exterior
end Erdos556External.Even21StrongOrdinaryFarNeighbor
