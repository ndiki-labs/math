module
import all C13ColourExteriorThirty

/-! The dense part of the next exterior order in the eleven-edge
triangular return. The two routes use either edge-disjoint prescribed
paths or the surviving minimum degree on the actual cut. -/
namespace Erdos556External.C13ThirtyDenseRemainder

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13DenseRemainderDeletion (Bip NoSeven delete_edges readDegree dense_is_bip add_vertex)
open C13SixGoodCut (kept defect totalDefect)
open C13PartitionEdgeLedger (directed diagonal)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem dense_paths {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    (order : A.card+B.card=29) (strong : 198≤directed G A B)
    {x y : Fin n} (hx : x∈A) (hy : y∈B) :
    Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) := by
  have each (z : Fin n) (_ : z∈A) : (row G B z).card≤B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have bound := Finset.sum_le_sum each
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul] at bound
  have defectBound {e : Nat} (floor : e≤directed G A B) :
      totalDefect G A B≤A.card*B.card-e := by
    unfold totalDefect
    omega
  have comp : 29-A.card=B.card := by omega
  let costs (a e : Nat) := ∃ mode : Fin 4,10+mode.val+1≤a ∧ 10+mode.val+1≤29-a ∧
    a*(29-a)-e<10+mode.val
  have denseData : ∀ a : Fin 30,198≤a.val*(29-a.val) → costs a.val 198 := by decide +kernel
  have abound := denseData ⟨A.card,by omega⟩ (by
    change 198≤A.card*(29-A.card)
    rw [comp]
    omega)
  obtain ⟨mode,aRoom,bRoom,diff⟩ := abound
  rw [comp] at bRoom diff
  exact C13DenseCutElevenPaths.paths G apart mode aRoom bRoom
    ((defectBound strong).trans_lt diff) hx hy

private theorem minimum_paths {n : Nat} (G : Graph n) {A B : Finset (Fin n)} (apart : Disjoint A B)
    {d : Nat} (dMin : 10≤d) (room : B.card+6≤2*d)
    (minDegree : ∀ x∈A∪B,d≤(row G (A∪B) x).card)
    (qa : ∀ x∈A,∀ y∈A,G.adj x y≠true) (qb : ∀ x∈B,∀ y∈B,G.adj x y≠true)
    {x y : Fin n} (hx : x∈A) (hy : y∈B) :
    Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) := by
  have aRow {z : Fin n} (hz : z∈A) : row G (A∪B) z=row G B z := by
    ext w
    simp only [row,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨side,e⟩=>⟨side.resolve_left (fun h=>qa z hz w h e),e⟩,
      fun ⟨side,e⟩=>⟨.inr side,e⟩⟩
  have bRow {z : Fin n} (hz : z∈B) : row G (A∪B) z=row G A z := by
    ext w
    simp only [row,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨side,e⟩=>⟨side.resolve_right (fun h=>qb z hz w h e),e⟩,
      fun ⟨side,e⟩=>⟨.inl side,e⟩⟩
  have aMin : d≤A.card :=
    (bRow hy ▸ minDegree y (Finset.mem_union_right A hy)).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  have bMin : d≤B.card :=
    (aRow hx ▸ minDegree x (Finset.mem_union_left B hx)).trans
      (Finset.card_le_card (Finset.filter_subset _ _))
  let t := B.card-d
  let s := A.card-d
  have aKeep : kept G A B t=A := by
    apply Finset.filter_true_of_mem
    intro z hz
    have bound := minDegree z (Finset.mem_union_left B hz)
    rw [aRow hz] at bound
    unfold defect
    omega
  have bKeep : kept G B A s=B := by
    apply Finset.filter_true_of_mem
    intro z hz
    have bound := minDegree z (Finset.mem_union_right A hz)
    rw [bRow hz] at bound
    unfold defect
    omega
  exact C13SixGoodCut.odd G apart t s (r:=5) (by decide)
    (by rw [aKeep];omega) (by dsimp [t];omega) (by rw [aKeep];dsimp [s];omega)
    (aKeep.symm ▸ hx) (bKeep.symm ▸ hy)

private theorem on_cut {n : Nat} (G : Graph n) {S A B : Finset (Fin n)} {v : Fin n}
    (cover : A∪B=S.erase v) (apart : Disjoint A B) (size : (S.erase v).card=29)
    (qa : ∀ x∈A,∀ y∈A,G.adj x y≠true) (qb : ∀ x∈B,∀ y∈B,G.adj x y≠true)
    (prepared : 198≤G.edgeCountIn (S.erase v).toList ∨
      ∀ x∈S.erase v,10≤(row G (S.erase v) x).card)
    {x y : Fin n} (hx : x∈A) (hy : y∈B) : Nonempty (On (relation G) 11 x y (↑(A∪B) : Set (Fin n))) := by
  have width := Finset.card_union_of_disjoint apart
  rw [cover,size] at width
  have tally := (denseThirtyCross%) G apart cover qa qb
  rcases prepared with e|d
  · rw [tally] at e
    exact dense_paths G apart width.symm e hx hy
  rw [←cover] at d
  by_cases first : B.card≤A.card
  · exact minimum_paths G apart (by decide : 10≤10) (by omega) d qa qb hx hy
  rw [Finset.union_comm] at d
  obtain ⟨P⟩ := minimum_paths G apart.symm (by decide : 10≤10) (by omega) d qb qa hy hx
  exact ⟨⟨P.path.reverse,fun i=>by rw [Finset.union_comm];exact P.contained i.rev⟩⟩

theorem when_cheap {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (size : S.card=30) (dense : 208≤G.edgeCountIn S.toList)
    (avoid : ¬G.ContainsCycle 13) (smallClique : NoSeven G)
    (cheap : ∃ u∈S,(row G S u).card+196≤G.edgeCountIn S.toList) : Bip G S := by
  classical
  let deg (x : Fin n) := (row G S x).card
  obtain ⟨v,hv,min⟩ := Finset.exists_min_image S deg (Finset.card_pos.mp (by omega))
  have all (x : Fin n) (hx : x∈S) : deg v≤deg x := min x hx
  obtain ⟨u,hu,loss⟩ := cheap
  have low : deg v+196≤G.edgeCountIn S.toList := by
    have bound := all u hu
    change deg u+196≤G.edgeCountIn S.toList at loss
    omega
  let R := S.erase v
  have rSize : R.card=29 := by dsimp [R];rw [Finset.card_erase_of_mem hv,size]
  have tally := delete_edges G S hv
  change G.edgeCountIn S.toList=G.edgeCountIn R.toList+deg v at tally
  have rEdges : 196≤G.edgeCountIn R.toList := by omega
  have rBip := C13ExteriorTwentyNine.bipartite G R rSize rEdges avoid smallClique
  have resources : 198≤G.edgeCountIn R.toList ∨ ∀ x∈R,10≤(row G R x).card := by
    by_cases e : 198≤G.edgeCountIn R.toList
    · exact .inl e
    have floor : 11≤deg v := by omega
    have safe := readDegree G (deg v) all v
    exact .inr (fun x hx=> (by omega : 10≤deg v-1).trans (safe x hx))
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G R rBip
  exact add_vertex G hv cover apart qa qb
    (fun x hx y hy=>on_cut G cover apart rSize qa qb resources hx hy) avoid

theorem bipartite {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (size : S.card=30) (dense : 209≤G.edgeCountIn S.toList)
    (avoid : ¬G.ContainsCycle 13) (smallClique : NoSeven G) : Bip G S := by
  classical
  by_contra! odd
  have maxEdges : G.edgeCountIn S.toList≤211 := by
    have cap : C13SixLightCircumference.cap S.card=211 := by rw [size];decide
    by_contra! h
    exact odd (dense_is_bip G S (by omega) (by omega) avoid smallClique (by omega))
  let deg (x : Fin n) := (row G S x).card
  obtain ⟨v,hv,min⟩ := Finset.exists_min_image S deg (Finset.card_pos.mp (by omega))
  have all (x : Fin n) (hx : x∈S) : deg v≤deg x := min x hx
  have degrees : (∑ z∈S,deg z)=2*G.edgeCountIn S.toList := by
    dsimp [deg]
    rw [←directed_rows,diagonal]
  have promised := Finset.sum_le_sum all
  rw [degrees,Finset.sum_const,Nat.nsmul_eq_mul,size] at promised
  apply odd (when_cheap G S size (by omega) avoid smallClique ?_)
  refine ⟨v,hv,?_⟩
  change deg v+196≤G.edgeCountIn S.toList
  omega

#print axioms bipartite
end Erdos556External.C13ThirtyDenseRemainder
