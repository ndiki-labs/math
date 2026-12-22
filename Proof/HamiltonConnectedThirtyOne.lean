module
import all HamiltonConnectedDeficit

namespace Erdos556External.HamiltonConnectedThirtyOne
open SimpleGraph Finset
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem prescribed {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : Fintype.card V=31) (minimum : ∀ v,15≤G.degree v)
    (budget : Gᶜ.edgeFinset.card<119) (first last : V) (different : first≠last) :
    Nonempty (HamiltonConnectedOre.HamiltonOrder G first last (by omega)) := by
  classical
  apply HamiltonConnectedClosure.prescribed G (by omega) first last different
  intro H covered incomplete
  by_contra! noLarge
  push Not at incomplete
  obtain ⟨a,b,apart,absent⟩ := incomplete
  have low (v : V) : 15≤H.degree v :=
    (minimum v).trans (degree_le_of_le covered)
  have pairBound {x y : V} (different : x≠y) (notAdj : ¬H.Adj x y) : H.degree x+H.degree y≤31 := by
    have no := noLarge x y different notAdj
    omega
  have lowerA := low a
  have lowerB := low b
  have pair := pairBound apart absent
  obtain ⟨x,xDegree⟩ : ∃ x : V,H.degree x=15 := by
    by_cases e : H.degree a=15
    · exact ⟨a,e⟩
    exact ⟨b,by omega⟩
  let L := (Finset.univ : Finset V).filter (fun b => H.degree b≤16)
  let N (v : V) := Hᶜ.neighborFinset v
  have inL (v : V) : v∈L ↔ H.degree v≤16 := by simp [L]
  have edgeN {v w : V} (hit : w∈N v) : v≠w ∧ ¬H.Adj v w :=
    (H.compl_adj v w).mp (by simpa only [N,mem_neighborFinset] using hit)
  have contained (v : V) : N v⊆L := by
    intro w hit
    apply (inL w).mpr
    have pair := pairBound (edgeN hit).1 (edgeN hit).2
    have lo := low v
    omega
  have cardN (v : V) : (N v).card=30-H.degree v := by
    simp only [N,card_neighborFinset_eq_degree,degree_compl,size]
  have misses (v : V) : v∉N v := by
    simpa only [N,mem_neighborFinset] using Hᶜ.loopless.irrefl v
  have many : 16≤L.card := by
    have sub : insert x (N x)⊆L := insert_subset ((inL x).mpr (by omega)) (contained x)
    have cap := card_le_card sub
    rw [card_insert_of_notMem (misses x),cardN,xDegree] at cap
    omega
  have complement : Hᶜ ≤ Gᶜ := by
    intro a b h
    obtain ⟨ne,absent⟩ := (H.compl_adj a b).mp h
    exact (G.compl_adj a b).mpr ⟨ne,fun edge => absent (covered edge)⟩
  have fewer := Finset.card_le_card (edgeFinset_mono complement)
  have tally := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun z => Hᶜ.degree z) (Finset.subset_univ L) (fun _ _ _ => Nat.zero_le _)
  rw [(Hᶜ).sum_degrees_eq_twice_card_edges] at tally
  by_cases medium : ∃ v∈L,H.degree v=16
  · obtain ⟨v,_onV,vDegree⟩ := medium
    have each (w : V) (onW : w∈L) : 14+(if w∈N v then 1 else 0)≤Hᶜ.degree w := by
      have initial := (inL w).mp onW
      have room : Hᶜ.degree w=30-H.degree w := by rw [degree_compl,size]
      by_cases hit : w∈N v
      · have pair := pairBound (edgeN hit).1 (edgeN hit).2
        rw [if_pos hit,room]
        omega
      rw [if_neg hit,room]
      omega
    have bound := Finset.sum_le_sum (s:=L) each
    have ones : (∑ w ∈ L,if w∈N v then (1:Nat) else 0)=(N v).card := by
      rw [←Finset.sum_filter]
      have same : L.filter (fun w=>w∈N v)=N v := by
        ext w
        exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨contained v h,h⟩⟩
      simp [same]
    rw [Finset.sum_add_distrib,ones,cardN,vDegree] at bound
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at bound
    omega
  push Not at medium
  have each (w : V) (onW : w∈L) : 15≤Hᶜ.degree w := by
    have high := (inL w).mp onW
    have notSixteen := medium w onW
    rw [degree_compl,size]
    omega
  have bound := Finset.sum_le_sum (s:=L) each
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at bound
  omega

#print axioms prescribed
end Erdos556External.HamiltonConnectedThirtyOne
