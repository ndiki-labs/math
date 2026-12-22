module
public meta import Lean.PrivateName
import all C5ExteriorDissociation

/-! If an independent shore together with at most two zero rows has
eight vertices, every single row must touch a zero row. A two-edge path
of single rows has a common shore anchor. Two of the three single rows
share a zero row, furnishing a pentagon. -/
namespace Erdos556External.C5IndependentShoreReserve

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

macro "pentagon%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (quiet : ∀ a∈near G v,∀ b∈near G v, ¬ (relation G).Adj a b)
    (fewZero : (zeroRows G v).card≤2)
    (shore : G.degree v+(zeroRows G v).card=8) : False := by
  classical
  let H := relation G
  let N := near G v
  let E := exterior G v
  let Z := zeroRows G v
  let M := multiple G v
  let L := singleRows G v
  let P := E \ Z
  have nearZ (a : Fin 17) (ha : a∈N) (z : Fin 17) (hz : z∈Z) : ¬ H.Adj a z := by
    intro az
    have empty := (Finset.mem_filter.mp hz).2
    have inRow : a ∈ row G v z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2, H.symmetric az⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp empty)) ⟨a,inRow⟩
  have outL (x : Fin 17) (hx : x∈L) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have outZ (x : Fin 17) (hx : x∈Z) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
  have notNear (x : Fin 17) (hx : x∈E) : x∉N := fun near =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem near)
  have sizeN : N.card=G.degree v := C12AnchorCutBudget.whole G v
  have sepNZ : Disjoint N Z :=
    Finset.disjoint_left.mpr (fun x xN xZ => notNear x (outZ x xZ) xN)
  have goodN : UniqueNeighbour H N :=
    fun a ha b hb c hc ab ac => (quiet a ha b hb ab).elim
  have goodNZ := C5ZeroAttachmentReserve.union_matching H N Z goodN
    (C5ZeroAttachmentReserve.two_vertices H Z fewZero) nearZ
  have touches (x : Fin 17) (hx : x∈L) : ∃ z∈Z,H.Adj z x := by
    by_contra! absent
    let S := insert x (N∪Z)
    have xOff : x∉N∪Z := by
      intro inside
      rcases Finset.mem_union.mp inside with xN | xZ
      · exact notNear x (outL x hx) xN
      exact (Finset.mem_sdiff.mp hx).2 xZ
    have nine : S.card=9 := by
      rw [Finset.card_insert_of_notMem xOff, Finset.card_union_of_disjoint sepNZ, sizeN]
      change G.degree v+Z.card=8 at shore
      omega
    have rowAt (a : Fin 17) (ha : a∈S) (edge : H.Adj x a) : a∈row G v x := by
      rcases Finset.mem_insert.mp ha with eq | rest
      · exact (H.loopless x (eq ▸ edge)).elim
      rcases Finset.mem_union.mp rest with near | zero
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp near).2, edge⟩
      exact (absent a zero (H.symmetric edge)).elim
    apply noMatching S nine
    intro a ha b hb c hc ab ac
    rcases Finset.mem_insert.mp ha with aX | inR
    · have one := C5ExteriorSingles.single_size G v x hx
      exact Finset.card_le_one.mp (by omega : (row G v x).card≤1)
        b (rowAt b hb (aX ▸ ab)) c (rowAt c hc (aX ▸ ac))
    rcases Finset.mem_insert.mp hb with bX | bR <;>
      rcases Finset.mem_insert.mp hc with cX | cR
    · exact bX.trans cX.symm
    · have aN : a∈N := by
        rcases Finset.mem_union.mp inR with near | zero
        · exact near
        exact (absent a zero (bX ▸ ab)).elim
      rcases Finset.mem_union.mp cR with cN | cZ
      · exact (quiet a aN c cN ac).elim
      exact (nearZ a aN c cZ ac).elim
    · have aN : a∈N := by
        rcases Finset.mem_union.mp inR with near | zero
        · exact near
        exact (absent a zero (cX ▸ ac)).elim
      rcases Finset.mem_union.mp bR with bN | bZ
      · exact (quiet a aN b bN ab).elim
      exact (nearZ a aN b bZ ab).elim
    exact goodNZ a inR b bR c cR ab ac
  have anchors (x : Fin 17) (hx : x∈L) : ∃ a, a∈row G v x :=
    Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v x hx]; decide)
  have goodL : UniqueNeighbour H L := by
    intro a ha b hb c hc ab ac
    by_contra! bc
    obtain ⟨i,ai⟩ := anchors a ha
    obtain ⟨j,bj⟩ := anchors b hb
    obtain ⟨k,ck⟩ := anchors c hc
    have ij := C5ExteriorSingles.same_anchor G v avoid (outL a ha) (outL b hb) ai bj ab
    have ik := C5ExteriorSingles.same_anchor G v avoid (outL a ha) (outL c hc) ai ck ac
    have iN : i∈N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ai).2.1⟩
    have toI (x : Fin 17) (hx : i∈row G v x) : H.Adj x i :=
      (Finset.mem_filter.mp hx).2.2
    have aiEdge := toI a ai
    have biEdge := toI b (ij.symm ▸ bj)
    have ciEdge := toI c (ik.symm ▸ ck)
    obtain ⟨x,xZ,xa⟩ := touches a ha
    obtain ⟨y,yZ,yb⟩ := touches b hb
    obtain ⟨z,zZ,zc⟩ := touches c hc
    have make (r s t w : Fin 17) (hr : r∈L) (hs : s∈L) (ht : t∈L) (hw : w∈Z)
        (rs : H.Adj r s) (sw : H.Adj s w) (wt : H.Adj w t) (tr : t≠r)
        (st : s≠t) (ir : H.Adj i r) (ti : H.Adj t i) : False := by
      have is : i≠s := fun eq => notNear s (outL s hs) (eq ▸ iN)
      have iw : i≠w := fun eq => notNear w (outZ w hw) (eq ▸ iN)
      have rw : r≠w := fun eq => (Finset.mem_sdiff.mp hr).2 (eq.symm ▸ hw)
      exact avoid ((pentagon% Erdos556External.C5NeighbourhoodExterior.cycle)
        G i r s w t ir rs sw wt ti is iw rw tr.symm st)
    have abNe : a≠b := fun eq => H.loopless b (eq ▸ ab)
    have acNe : a≠c := fun eq => H.loopless c (eq ▸ ac)
    by_cases xy : x=y
    · exact make c a b x hc ha hb xZ (H.symmetric ac) (H.symmetric xa)
        (xy.symm ▸ yb) bc abNe (H.symmetric ciEdge) biEdge
    by_cases xz : x=z
    · exact make b a c x hb ha hc xZ (H.symmetric ab) (H.symmetric xa)
        (xz.symm ▸ zc) bc.symm acNe (H.symmetric biEdge) ciEdge
    have yz : y=z := by
      by_contra! yz
      have all : ({x,y,z} : Finset (Fin 17))⊆Z := by
        simp [Finset.insert_subset_iff,xZ,yZ,zZ]
      have three : ({x,y,z} : Finset (Fin 17)).card=3 := by simp [xy,xz,yz]
      have over := Finset.card_le_card all
      change Z.card≤2 at fewZero
      omega
    exact make a b c y ha hb hc yZ ab (H.symmetric yb) (yz.symm ▸ zc)
      acNe.symm bc (H.symmetric aiEdge) ciEdge
  have outM : M⊆E := Finset.filter_subset _ _
  have pSet : M∪L=P := by
    ext x
    constructor
    · rintro h
      rcases Finset.mem_union.mp h with hx|hx
      · exact Finset.mem_sdiff.mpr ⟨outM hx, fun hz =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 hx⟩
      exact Finset.mem_sdiff.mpr ⟨outL x hx, (Finset.mem_sdiff.mp hx).2⟩
    intro hx
    obtain ⟨inE, outZ⟩ := Finset.mem_sdiff.mp hx
    by_cases inM : x∈M
    · exact Finset.mem_union_left _ inM
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inE,inM⟩,outZ⟩)
  have goodM : UniqueNeighbour H M := by
    intro a ha b hb c hc ab ac
    have positive : (row G v b).Nonempty :=
      Finset.card_pos.mp (by have count := (Finset.mem_filter.mp hb).2; omega)
    exact (C5ExteriorSingles.nonlink_of_multiple G v avoid ha (outM hb) positive ab).elim
  have good := C5ZeroAttachmentReserve.union_matching H M L goodM goodL (by
    intro a ha b hb
    have positive : (row G v b).Nonempty :=
      Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v b hb]; decide)
    exact C5ExteriorSingles.nonlink_of_multiple G v avoid ha (outL b hb) positive)
  rw [pSet] at good
  let V : Finset (Fin 17) := {v}
  have apart : Disjoint V P := Finset.disjoint_left.mpr (by
    intro a ha hb
    have eq : a=v := Finset.mem_singleton.mp ha
    have inE := (Finset.mem_sdiff.mp hb).1
    exact (Finset.mem_sdiff.mp inE).2 (eq ▸ Finset.mem_insert_self _ _))
  have sizeE : E.card=16-G.degree v := by
    have outsideSize := (measured G v avoid noMatching).2.2.2.2.2.2.1
    exact outsideSize
  have sizeP : P.card=8 := by
    have within : Z⊆E := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have count := Finset.card_sdiff_add_card_eq_card within
    change P.card+Z.card=E.card at count
    change G.degree v+Z.card=8 at shore
    omega
  have sizeV : V.card=1 := by simp [V]
  have nine : (V∪P).card=9 := by rw [Finset.card_union_of_disjoint apart,sizeV,sizeP]
  apply noMatching _ nine
  exact C5ZeroAttachmentReserve.union_matching H V P
    (C5ZeroAttachmentReserve.two_vertices H V (by omega)) good (by
      intro a ha b hb edge
      have eq : a=v := Finset.mem_singleton.mp ha
      have inE := (Finset.mem_sdiff.mp hb).1
      exact (Finset.mem_sdiff.mp inE).2 (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ edge⟩)))

#print axioms excluded
end Erdos556External.C5IndependentShoreReserve
