module
import all Odd34FourDetour

namespace Erdos556External.Odd26Strong11FourExtraNeighbor
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem exists_far {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 33≤δ) (roof : p≤50)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (outsideQ : Exterior P Q apart)
    (excluded : Finset (Exterior P Q apart)) (small : excluded.card≤3) :
    ∃ z : Exterior P Q apart,z∉excluded ∧ G.Adj outsideQ.val.val z.val.val := by
  classical
  let x := outsideQ.val
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  have bound := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
    (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour)
    x outsideQ.property
  change 2*contacts Q x.val≤6 at bound
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_contra! missing
  have sub : N⊆excluded := by
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    exact Classical.byContradiction fun different=>missing z different hit
  have nCap := (Finset.card_le_card sub).trans small
  omega

#print axioms exists_far
end Erdos556External.Odd26Strong11FourExtraNeighbor
