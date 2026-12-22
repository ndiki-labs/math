module
import all C13TwentyNineContactCut

/-! At order 29 the potential non-bipartite exterior from the eleven-edge
triangular return would have at least 196 edges. Two deletion thresholds
and the induced cut at degree thirteen rule it out. -/
namespace Erdos556External.C13ExteriorTwentyNine

open RamseyC12 C13CliqueTenRowLedger
open C13DenseRemainderDeletion (Bip NoSeven dense_is_bip delete_edges readDegree when_edges when_minimum)
open C13PartitionEdgeLedger (directed diagonal)
open C13SixNearCutBudget (inducedExterior)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem bipartite {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (size : S.card=29) (dense : 196≤G.edgeCountIn S.toList)
    (avoid : ¬G.ContainsCycle 13) (clique : NoSeven G) : Bip G S := by
  classical
  by_contra odd
  let deg (x : Fin n) := (row G S x).card
  have cap : C13SixLightCircumference.cap S.card=197 := by rw [size];decide +kernel
  have atMost : G.edgeCountIn S.toList≤197 := by
    by_contra! high
    exact odd (dense_is_bip G S (by omega) (by omega) avoid clique (by omega))
  by_cases cheap : ∃ v∈S,deg v+184≤G.edgeCountIn S.toList
  · obtain ⟨v,hv,budget⟩ := cheap
    have tally := delete_edges G S hv
    change G.edgeCountIn S.toList=G.edgeCountIn (S.erase v).toList+deg v at tally
    have width := Finset.card_erase_of_mem hv
    exact odd (when_edges G S hv (by omega) avoid clique (by change deg v+184≤_ at budget;omega))
  have charge (v : Fin n) (hv : v∈S) : G.edgeCountIn S.toList<deg v+184 := by
    by_contra! bound
    exact cheap ⟨v,hv,bound⟩
  have degrees : (∑ z∈S,deg z)=2*G.edgeCountIn S.toList := by
    dsimp [deg]
    rw [←directed_rows,diagonal]
  have exact : G.edgeCountIn S.toList=196 := by
    by_contra! high
    have all (v : Fin n) (hv : v∈S) : 14≤deg v := by
      have h := charge v hv
      omega
    have count := Finset.sum_le_sum all
    rw [degrees,Finset.sum_const,Nat.nsmul_eq_mul,size] at count
    omega
  have minimum (v : Fin n) (hv : v∈S) : 13≤deg v := by
    have lower := charge v hv
    omega
  have high_after (v : Fin n) (hv : v∈S) (small : deg v=13) :
      ∀ w∈S.erase v,13≤(row G (S.erase v) w).card := by
    let R := S.erase v
    have rWidth : R.card=28 := by dsimp [R];rw [Finset.card_erase_of_mem hv,size]
    have rEdges : G.edgeCountIn R.toList=183 := by
      have tally := delete_edges G S hv
      change G.edgeCountIn S.toList=G.edgeCountIn R.toList+deg v at tally
      omega
    have rDegree : ∀ w∈R,12≤(row G R w).card := readDegree G 13 minimum v
    have rOdd : ¬Bip G R := by
      intro even
      exact odd (when_minimum G S hv 12 (Or.inr ⟨rWidth,rfl⟩) even rDegree avoid)
    intro w hw
    by_contra! low
    change (row G R w).card<13 at low
    let P := R.erase w
    have pWidth : P.card=27 := by dsimp [P];rw [Finset.card_erase_of_mem hw,rWidth]
    have pEdges : 171≤G.edgeCountIn P.toList := by
      have tally := delete_edges G R hw
      change G.edgeCountIn R.toList=G.edgeCountIn P.toList+(row G R w).card at tally
      omega
    have pCap : C13SixLightCircumference.cap P.card=170 := by rw [pWidth];decide +kernel
    have pBip := dense_is_bip G P (by omega) (by omega) avoid clique (by omega)
    have pDegree : ∀ z∈P,11≤(row G P z).card := readDegree G 12 rDegree w
    exact rOdd (when_minimum G R hw 11 (Or.inl ⟨pWidth,rfl⟩) pBip pDegree avoid)
  let A := S.filter (fun v=>deg v=13)
  let B := S\A
  have aSub : A⊆S := Finset.filter_subset _ _
  have bSub : B⊆S := Finset.sdiff_subset
  have apart : Disjoint A B := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : A∪B=S := Finset.union_sdiff_of_subset aSub
  have stable (u : Fin n) (hu : u∈A) (v : Fin n) (hv : v∈A) (uv : G.adj u v=true) : False := by
    have ne : v≠u := fun eq=>(relation G).loopless u (eq ▸ uv)
    have stuck := high_after u (aSub hu) (Finset.mem_filter.mp hu).2 v
      (Finset.mem_erase.mpr ⟨ne,aSub hv⟩)
    have inRow : u∈row G S v := Finset.mem_filter.mpr ⟨aSub hu,(relation G).symmetric uv⟩
    have erased : row G (S.erase u) v=(row G S v).erase u := by
      ext z
      simp only [row,Finset.mem_filter,Finset.mem_erase]
      tauto
    rw [erased,Finset.card_erase_of_mem inRow] at stuck
    have deg13 := (Finset.mem_filter.mp hv).2
    change 13≤deg v-1 at stuck
    omega
  have aRows (x : Fin n) (hx : x∈A) : row G S x=row G B x := by
    rw [←cover]
    ext y
    simp only [row,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨side,e⟩=>⟨side.resolve_left (fun h=>stable x hx y h e),e⟩,
           fun ⟨side,e⟩=>⟨Or.inr side,e⟩⟩
  have cross (x : Fin n) (hx : x∈A) : (row G B x).card=13 := by
    have all := (Finset.mem_filter.mp hx).2
    change (row G S x).card=13 at all
    rwa [aRows x hx] at all
  have high (x : Fin n) (hx : x∈B) : 14≤deg x := by
    have base := minimum x (bSub hx)
    by_contra! low
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨bSub hx,by omega⟩)
  have payA : (∑ z∈A,deg z)=13*A.card := by
    rw [Finset.sum_congr rfl (fun z hz=>(Finset.mem_filter.mp hz).2),
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have payB := Finset.sum_le_sum high
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm B.card] at payB
  have merged := Finset.sum_union (f:=deg) apart
  rw [cover,degrees,exact,payA] at merged
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,size] at sizes
  have aRoom : 14≤A.card := by omega
  have bRoom : B.card≤15 := by omega
  have cut : directed G A B=13*A.card := by
    rw [directed_rows,Finset.sum_congr rfl cross,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have eParts := (liveEdgeSplit%) G A B apart
  rw [cover,exact,cut] at eParts
  have eB : G.edgeCountIn B.toList≤14 := by omega
  exact odd (C13TwentyNineContactCut.bipartite G cover apart aRoom bRoom eB high
    (fun x hx=>(cross x hx).ge) stable avoid)

#print axioms bipartite
end Erdos556External.C13ExteriorTwentyNine
