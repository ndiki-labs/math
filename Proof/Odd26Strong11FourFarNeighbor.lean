module
import all Odd34FourDetour

namespace Erdos556External.Odd26Strong11FourFarNeighbor
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem exists_far {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 33≤δ) (roof : p≤50)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Fin 5) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val := by
  classical
  let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  have qCap : contacts Q x.val≤4 :=
    contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_contra! missing
  have sub : N⊆({b,c}:Finset Z) := by
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases bEq : z=b
    · exact Finset.mem_insert.mpr (.inl bEq)
    have cEq : z=c := Classical.byContradiction fun different=>missing z bEq different hit
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr cEq))
  have nCap := Finset.card_le_card sub
  have two : ({b,c} : Finset Z).card≤2 := by
    by_cases same : b=c <;> simp [same]
  omega

#print axioms exists_far
end Erdos556External.Odd26Strong11FourFarNeighbor
