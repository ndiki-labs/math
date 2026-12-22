module
import all Erdos556External.BipartitePackedHamiltonian

/-! Christian Hissibini. Recruit a genuine residual contact at the
first packed block, rotating only a closed traversal of the same block. -/
namespace Erdos556External.BipartitePackingEnds

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartitePackedHamiltonian BipartitePackedSplices BipartitePackedCycle
open BipartiteGRSReduction (population)
open scoped Classical
set_option autoImplicit false
universe u

theorem closed_side {V : Type u} {G : SimpleGraph V} (connected : G.Connected)
    (U : Set V) {x : V} (first : x∈U)
    (stable : ∀ {v w},v∈U → G.Adj v w → w∈U) (y : V) : y∈U := by
  have visit := (G.reachable_iff_reflTransGen x y).1 (connected x y)
  induction visit with
  | refl => exact first
  | tail _ edge ih => exact stable ih edge

theorem adjacent_part {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) {x y : V} {b : Bool}
    (part : side x=b) (edge : G.Adj x y) : side y=(!b) := by
  have separate := proper x y edge
  rw [part] at separate
  cases b <;> cases h : side y <;> simp_all

theorem not_later {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y)
    (best : Best G side) (pre later : List (PairedPath G side)) (P : PairedPath G side)
    (place : best.current.paths=pre++P::later) {v : V} (laterV : v∈supports later) :
    ¬G.Adj (first P) v ∧ ¬G.Adj (last P) v := by
  obtain ⟨Q,onList,inQ⟩ := List.mem_flatMap.1 laterV
  obtain ⟨mid,post,position⟩ := List.append_of_mem onList
  have exactOrder : best.current.paths=pre++P::mid++Q::post := by
    rw [place,position,List.append_assoc] <;> rfl
  constructor
  · intro edge
    have sideV : side v=true := adjacent_part proper (first_part P) edge
    obtain ⟨j,rfl⟩ := slot_of_member Q true inQ sideV
    exact no_first_to_later best pre mid post P Q exactOrder j edge
  · intro edge
    have sideV : side v=false := adjacent_part proper (last_part P) edge
    obtain ⟨j,rfl⟩ := slot_of_member Q false inQ sideV
    exact no_last_to_later best pre mid post P Q exactOrder j edge

theorem degree_inside {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : V → Bool} (proper : ∀ x y,G.Adj x y → side x≠side y)
    (P : PairedPath G side) {v : V} {b : Bool} (sideV : side v=(!b))
    (within : ∀ w,G.Adj v w → w∈P.support) :
    (contactSlots P v b).card=G.degree v := by
  classical
  rw [contact_count]
  have hand : G.neighborFinset v⊆verticesOf P b := by
    intro w member
    have edge := (G.mem_neighborFinset v w).1 member
    have bSide : side w=b := by simpa using adjacent_part proper sideV edge
    exact (verticesOf_iff P b w).2 ⟨within w edge,bSide⟩
  rw [Finset.inter_eq_left.2 hand,card_neighborFinset_eq_degree]

theorem traverse_at {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (closed : Hamiltonian P) {x : V} (here : x∈P.support) :
    ∃ Q : PairedPath G side,Q.pairs=P.pairs ∧ Q.support.Perm P.support ∧
      (if side x then last Q else first Q)=x := by
  obtain ⟨R,width,cover,back⟩ := closed
  have onR : x∈R.support := cover.mem_iff.2 here
  by_cases colour : side x=true
  · obtain ⟨j,rfl⟩ := slot_of_member R true onR colour
    obtain ⟨Q,amount,turn,finish⟩ := rotate_last R back j
    refine ⟨Q,amount.trans width,turn.trans cover,?_⟩
    rw [slot_part R true j]
    exact finish
  have colour' : side x=false := by cases h : side x <;> simp_all
  obtain ⟨j,rfl⟩ := slot_of_member R false onR colour'
  refine ⟨rotate R back j,width,(rotate_support R back j).trans cover,?_⟩
  rw [slot_part R false j]
  exact rotate_first R back j

theorem edge_leaves_support {V : Type u} {G : SimpleGraph V} (connected : G.Connected)
    {support : List V} {x y : V} (inside : x∈support) (outside : y∉support) :
    ∃ v∈support,∃ w,w∉support ∧ G.Adj v w := by
  classical
  by_contra absent
  let U : Set V := {z | z∈support}
  have stable {v w : V} (first : v∈U) (edge : G.Adj v w) : w∈U := by
    by_contra away
    exact absent ⟨v,first,w,away,edge⟩
  exact outside (closed_side
    connected U inside stable y)

def FrontContact {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (b : Bool) : Prop :=
  ∃ P : PairedPath G side,∃ tail : List (PairedPath G side),best.current.paths=P::tail ∧
    ∃ x : V,x∉supports best.current.paths ∧ G.Adj (if b then last P else first P) x

/-- One orientation of a maximum packing has a real exterior contact
at the initial block. The underlying graph and residue stay actual. -/
theorem front_contact {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : V → Bool} (proper : ∀ x y,G.Adj x y → side x≠side y)
    (connected : G.Connected) {c : Nat} (more : c<population side false)
    (sumHigh : ∀ x y,side x=false → side y=true → c<G.degree x+G.degree y)
    (short : ∀ P : PairedPath G side,P.pairs≤c) (best : Best G side)
    (P : PairedPath G side) (tail : List (PairedPath G side))
    (shape : best.current.paths=P::tail) :
    ∃ next : Best G side,∃ b : Bool,FrontContact next b := by
  classical
  by_cases already : ∃ b,FrontContact best b
  · obtain ⟨b,h⟩ := already
    exact ⟨best,b,h⟩
  have fill (v : V) (related : G.Adj (first P) v ∨ G.Adj (last P) v) : v∈P.support := by
    by_contra off
    by_cases later : v∈supports tail
    · have barred := not_later proper best [] tail P (by simpa using shape) later
      exact related.elim barred.1 barred.2
    have fresh : v∉supports best.current.paths := by
      rw [shape]
      simpa only [supports,List.flatMap_cons,List.mem_append,not_or] using And.intro off later
    rcases related with firstEdge|lastEdge
    · exact already ⟨false,P,tail,shape,v,fresh,firstEdge⟩
    · exact already ⟨true,P,tail,shape,v,fresh,lastEdge⟩
  have internalA := degree_inside proper P (v := first P) (b := true)
    (first_part P) (fun _ edge => fill _ (Or.inl edge))
  have internalB := degree_inside proper P (v := last P) (b := false)
    (last_part P) (fun _ edge => fill _ (Or.inr edge))
  have cycle : Hamiltonian P := by
    apply too_many_inner_contacts P
    rw [internalA,internalB]
    exact (short P).trans_lt (sumHigh _ _ (first_part P) (last_part P))
  have outside : ∃ y : V,y∉P.support := by
    by_contra! all
    have sub : sideVertices side false⊆verticesOf P false := by
      intro v inPart
      have label : side v=false := (Finset.mem_filter.1 inPart).2
      exact (verticesOf_iff P false v).2 ⟨all v,label⟩
    have leq := Finset.card_le_card sub
    rw [side_card,verticesOf_card] at leq
    exact (not_lt_of_ge (leq.trans (short P))) more
  obtain ⟨y,off⟩ := outside
  have start : first P∈P.support :=
    List.mem_ofFn.2 ⟨⟨0,by have := P.positive;omega⟩,rfl⟩
  obtain ⟨v,hv,w,hw,edge⟩ := edge_leaves_support connected start off
  obtain ⟨Q,width,same,ends⟩ := traverse_at P cycle hv
  obtain ⟨next,modified,_,_⟩ := keep_best best [] tail P Q (by simpa using shape) width same
  have newShape : next.current.paths=Q::tail := by simpa using modified
  have newEdge : G.Adj (if side v then last Q else first Q) w := ends.symm ▸ edge
  have noMore : w∉supports tail := by
    intro inTail
    have no := not_later proper next [] tail Q (by simpa using newShape) inTail
    cases h : side v
    · exact no.1 (by simpa [h] using newEdge)
    · exact no.2 (by simpa [h] using newEdge)
  have fresh : w∉supports next.current.paths := by
    rw [newShape]
    have notSupport : w∉Q.support := fun member => hw (same.mem_iff.1 member)
    simpa only [supports,List.flatMap_cons,List.mem_append,not_or] using And.intro notSupport noMore
  exact ⟨next,side v,Q,tail,newShape,w,fresh,newEdge⟩

#check not_later
#print axioms not_later
#check front_contact
#print axioms front_contact

end Erdos556External.BipartitePackingEnds
