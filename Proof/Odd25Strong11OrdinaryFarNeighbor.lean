module
import all Odd25Strong11FourFarNeighbor

namespace Erdos556External.Odd25Strong11OrdinaryFarNeighbor
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem exists_exterior {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 32≤δ) (roof : p≤48) (width : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (i : Fin (q+1)) :
    ∃ z : Exterior P Q apart,G.Adj (Q.vertex i) z.val.val := by
  classical
  let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
  let Z := Exterior P Q apart
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  have qCap : contacts Q x.val≤q :=
    contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  by_contra! missing
  letI : IsEmpty {z : Z // G.Adj x.val z.val.val} := ⟨fun z=>missing z.val z.property⟩
  have empty : Fintype.card {z : Z // G.Adj x.val z.val.val}=0 := Fintype.card_eq_zero
  rw [empty] at lower
  omega

#print axioms exists_exterior
end Erdos556External.Odd25Strong11OrdinaryFarNeighbor
