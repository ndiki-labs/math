module
import all Odd34FourDetour

namespace Erdos556External.C22FourEndsNeighbors
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem at_core {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 16≤δ) (roof : p≤19)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Fin 5)
    (offB : ¬G.Adj (Q.vertex i) b.val.val) (offC : ¬G.Adj (Q.vertex i) c.val.val) :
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
  have noN : N=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases bEq : z=b
    · exact offB (bEq ▸ hit)
    by_cases cEq : z=c
    · exact offC (cEq ▸ hit)
    exact missing z bEq cEq hit
  rw [noN,Finset.card_empty] at lower
  omega

#print axioms at_core
theorem at_witness {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 16≤δ) (roof : p≤19)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P)
    (outsideQ : Exterior P Q apart) (qCap : contacts Q outsideQ.val.val≤2)
    (excluded : Finset (Exterior P Q apart)) (small : excluded.card≤3) :
    ∃ z : Exterior P Q apart,z∉excluded ∧ G.Adj outsideQ.val.val z.val.val := by
  classical
  let x := outsideQ.val
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  change contacts Q x.val≤2 at qCap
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

#print axioms at_witness
end Erdos556External.C22FourEndsNeighbors
