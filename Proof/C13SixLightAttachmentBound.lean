module
import all C13SixLightCircumference
import all C13SixCutMarkBound

/-! Christian Hissibini, private. The dense light block pays its
cut to the multiply attached side using paths in its actual bipartition. -/
namespace Erdos556External.C13SixLightAttachmentBound

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SixNearCutBudget C13SixGoodCut C13SixGoodCutContacts C13CliqueSixLongBudget
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem single_shore {S : Finset (Fin n)} (C : Cut G S)
    (avoid : ¬G.ContainsCycle 13) {x : Fin n} (fresh : x∉S)
    {u v : Fin n} (left : u∈kept G C.A C.B C.t) (right : v∈kept G C.B C.A C.s)
    (first : G.adj x u=true) (last : G.adj x v=true) : False := by
  have aRoom := (le_max_left 6 (C.s+2)).trans C.leftRoom
  have aSol := (le_max_right 6 (C.s+2)).trans C.leftRoom
  obtain ⟨P⟩ := C13SixGoodCut.odd G C.apart C.t C.s (r:=5) (by decide) aRoom C.leftPair aSol left right
  let chain : On (relation G) 11 u v (↑S : Set (Fin n)) := C.cover ▸ P
  have dis : Disjoint (↑S : Set (Fin n)) ({x}:Set (Fin n)) := Set.disjoint_left.mpr (by
    intro z hz eq
    exact fresh ((Set.mem_singleton_iff.mp eq) ▸ hz))
  exact avoid (closes G (connect chain (cutSolo% G x) dis ((G.symm _ _).trans last)) first)

theorem cut_bound {W S : Finset (Fin n)} (C : Cut G S)
    (M : Shortest G f 6) (long : 11≤M.length) (out : ∀ x∈W,x∉Set.range f)
    (avoid : ¬G.ContainsCycle 13) (sub : S⊆W\marked G f W) :
    let H := marked G f W
    let L := W\H
    directed G H L ≤ H.card*(L.card-(good C).card)+max H.card (max C.A.card C.B.card) := by
  classical
  intro H L
  let A := kept G C.A C.B C.t
  let B := kept G C.B C.A C.s
  let T := good C
  have tL : T⊆L := (good_subset C).trans sub
  have cleanX (x : Fin n) (hx : x∈H) : x∉S := by
    intro xS
    exact (Finset.mem_sdiff.mp (sub xS)).2 hx
  have cleanT (x : Fin n) (hx : x∈H) : x∉T := fun inT=>cleanX x hx (good_subset C inT)
  have same {x y u v : Fin n} (hx : x∈H) (hy : y∈H) (different : x≠y)
      (hu : u∈row G T x) (hv : v∈row G T y) : u=v := by
    by_contra unequal
    obtain ⟨uT,uEdge⟩ := Finset.mem_filter.mp hu
    obtain ⟨vT,vEdge⟩ := Finset.mem_filter.mp hv
    exact (oldMarkNeighbours%) C (sub.trans Finset.sdiff_subset) M long out hx hy
      (cleanT x hx) (cleanT y hy) uT vT different unequal uEdge vEdge
  have charge : directed G H T≤max H.card (max C.A.card C.B.card) := by
    rw [directed_rows]
    by_cases all : ∀ x∈H,(row G T x).card≤1
    · have paid := Finset.sum_le_sum (s:=H) all
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at paid
      exact paid.trans (le_max_left _ _)
    push Not at all
    obtain ⟨x,xH,more⟩ := all
    have others (y : Fin n) (hy : y∈H.erase x) : (row G T y).card=0 := by
      by_contra! pos
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(row G T y).card by omega)
      obtain ⟨u,hu,other⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({v}:Finset (Fin n)).card<(row G T x).card by simp;omega)
      obtain ⟨diff,yH⟩ := Finset.mem_erase.mp hy
      exact other (Finset.mem_singleton.mpr (same xH yH diff.symm hu hv))
    rw [←Finset.sum_erase_add _ _ xH,Finset.sum_eq_zero others,Nat.zero_add]
    have side : row G T x⊆A ∨ row G T x⊆B := by
      by_cases left : row G T x⊆A
      · exact Or.inl left
      obtain ⟨v,vRow,vNot⟩ := Finset.not_subset.mp left
      have vB : v∈B := (Finset.mem_union.mp (Finset.mem_filter.mp vRow).1).resolve_left vNot
      exact Or.inr (fun u uRow=>
        (Finset.mem_union.mp (Finset.mem_filter.mp uRow).1).resolve_left (fun uA=>
          single_shore C avoid (cleanX x xH) uA vB (Finset.mem_filter.mp uRow).2 (Finset.mem_filter.mp vRow).2))
    rcases side with a|b
    · exact (Finset.card_le_card (a.trans (Finset.filter_subset _ _))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact (Finset.card_le_card (b.trans (Finset.filter_subset _ _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let V := L\T
  have vSize : V.card=L.card-T.card := Finset.card_sdiff_of_subset tL
  have dis : Disjoint T V := Finset.disjoint_left.mpr (fun _ ta va=>(Finset.mem_sdiff.mp va).2 ta)
  have cover : T∪V=L := Finset.union_sdiff_of_subset tL
  have split : directed G H L=directed G H T+directed G H V := by
    rw [←cover]
    unfold directed
    simp_rw [Finset.sum_union dis,Finset.sum_add_distrib]
  have plain : directed G H V≤H.card*V.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) V))).trans_eq (by simp)
  rw [split,←vSize]
  exact (Nat.add_le_add charge plain).trans_eq (Nat.add_comm _ _)

#print axioms cut_bound
end Erdos556External.C13SixLightAttachmentBound

