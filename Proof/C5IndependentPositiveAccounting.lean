module
import all C5ExteriorDegreeLedger
import all C5IndependentNearMatching

/-! Exact degree and edge counts for an independent positive exterior shore. -/
namespace Erdos556External.C5IndependentPositiveAccounting

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ExteriorSideCounts
open C5IndependentNearMatching
open scoped BigOperators
set_option autoImplicit false

def IndependentPositive {n : Nat} (G : Graph n) (v : Fin n) : Prop :=
  ∀ ⦃x y : Fin n⦄, x∈exterior G v \ zeroRows G v →
    y∈exterior G v \ zeroRows G v → ¬(relation G).Adj x y

private theorem closed_near_filter {n : Nat} (G : Graph n) (v x : Fin n)
    (outer : x∈exterior G v) :
    (insert v (near G v)).filter (fun y=>G.adj x y=true)=row G v x := by
  have noV : G.adj x v≠true := by
    intro adj
    exact (Finset.mem_sdiff.mp outer).2
      (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(relation G).symmetric adj⟩))
  ext y
  by_cases eq : y=v
  · subst y
    simp [row,noV]
  simp [near,row,eq]

theorem degree_split {n : Nat} (G : Graph n) (v : Fin n)
    (independent : IndependentPositive G v) (x : Fin n)
    (hx : x∈exterior G v \ zeroRows G v) :
    G.degree x=(row G v x).card+G.degreeIn (zeroRows G v).toList x := by
  classical
  let B := insert v (near G v)
  let Z := zeroRows G v
  let NX := B.filter (fun y=>G.adj x y=true)
  let ZX := Z.filter (fun y=>G.adj x y=true)
  have apart : Disjoint NX ZX := Finset.disjoint_left.mpr (by
    intro y hy hz
    exact (Finset.mem_sdiff.mp (zero_subset G v (Finset.mem_filter.mp hz).1)).2
      (Finset.mem_filter.mp hy).1)
  have cover : NX∪ZX=(Finset.univ : Finset (Fin n)).filter (fun y=>G.adj x y=true) := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_union.mp hy).elim
        (fun h=>(Finset.mem_filter.mp h).2) (fun h=>(Finset.mem_filter.mp h).2)⟩
    intro hy
    have edge := (Finset.mem_filter.mp hy).2
    by_cases yB : y∈B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨yB,edge⟩)
    have yE : y∈exterior G v := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,yB⟩
    by_cases yZ : y∈Z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨yZ,edge⟩)
    exact (independent hx (Finset.mem_sdiff.mpr ⟨yE,yZ⟩) edge).elim
  rw [←C12AnchorCutBudget.whole G x]
  change ((Finset.univ : Finset (Fin n)).filter (fun y=>G.adj x y=true)).card=_
  rw [←cover,Finset.card_union_of_disjoint apart,degree_card]
  change (B.filter (fun y=>G.adj x y=true)).card+ZX.card=_
  rw [closed_near_filter G v x (Finset.sdiff_subset hx)]

theorem edge_count {n : Nat} (G : Graph n) (v : Fin n)
    (allIsolated : (isolates G v).card=G.degree v)
    (independent : IndependentPositive G v) :
    G.edgeCount=G.degree v+G.edgeCountIn (zeroRows G v).toList+
      ∑ x∈exterior G v \ zeroRows G v,G.degree x := by
  classical
  let H := relation G
  let B := insert v (near G v)
  let E := exterior G v
  let Z := zeroRows G v
  let P := E\Z
  let A := active G v
  have zIn : Z⊆E := zero_subset G v
  have zP : Disjoint Z P := Finset.disjoint_sdiff
  have zCover : Z∪P=E := Finset.union_sdiff_of_subset zIn
  have emptyA : G.edgeCountIn A.toList=0 := by
    apply no_edges
    intro x hx y hy
    apply Bool.eq_false_of_not_eq_true
    exact near_independent G v allIsolated
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  have emptyP : G.edgeCountIn P.toList=0 := by
    apply no_edges
    intro x hx y hy
    exact Bool.eq_false_of_not_eq_true
      (independent (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy))
  have eExterior := edge_split G Z P zP
  rw [zCover,emptyP,Nat.add_zero,C5LargeAttachmentCapacity.cut_comm G Z P] at eExterior
  have ledger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    G.cutCount E.toList B.toList at ledger
  rw [emptyA,eExterior,←zCover,cut_sum G (Z∪P) B,Finset.sum_union zP] at ledger
  have zeroCuts : (∑ x∈Z,G.degreeIn B.toList x)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [degree_card,closed_near_filter G v x (zIn hx)]
    exact (Finset.mem_filter.mp hx).2
  rw [zeroCuts,Nat.zero_add] at ledger
  have sums : (∑ x∈P,G.degree x) =
      (∑ x∈P,G.degreeIn B.toList x)+G.cutCount P.toList Z.toList := by
    rw [Finset.sum_congr rfl (degree_split G v independent),Finset.sum_add_distrib,cut_sum]
    congr 1
    exact Finset.sum_congr rfl (fun x hx=>by
      rw [degree_card,closed_near_filter G v x (Finset.sdiff_subset hx)])
  change G.edgeCount=G.degree v+G.edgeCountIn Z.toList+∑ x∈P,G.degree x
  omega

theorem edge_count_six (G : Graph 17) (v : Fin 17)
    (degree : G.degree v=6) (allIsolated : (isolates G v).card=6)
    (independent : IndependentPositive G v) :
    G.edgeCount=6+G.edgeCountIn (zeroRows G v).toList+
      ∑ x∈exterior G v \ zeroRows G v,G.degree x := by
  simpa only [degree] using edge_count G v (allIsolated.trans degree.symm) independent

theorem positive_card (G : Graph 17) (v : Fin 17)
    (degree : G.degree v=6) (three : (zeroRows G v).card=3) :
    (exterior G v \ zeroRows G v).card=7 := by
  classical
  have noCentre : v∉near G v := fun hx=>(relation G).loopless v (Finset.mem_filter.mp hx).2
  have exteriorSize := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (insert v (near G v)))
  change (exterior G v).card+(insert v (near G v)).card=
    (Finset.univ : Finset (Fin 17)).card at exteriorSize
  rw [Finset.card_insert_of_notMem noCentre,near_card,degree,Finset.card_univ,Fintype.card_fin]
    at exteriorSize
  have split := Finset.card_sdiff_add_card_eq_card (zero_subset G v)
  rw [three] at split
  omega

#print axioms degree_split
#print axioms edge_count_six
#print axioms positive_card

end Erdos556External.C5IndependentPositiveAccounting
