module
import all C46RankedClosure
import all EvenSeparatorInsertion
import all SeparatorDeficitRank
import all Erdos556External.ActualCoreComponents

namespace Erdos556External.C46TruncatedShore
open SimpleGraph RamseyC9 Finset ActualCoreComponents
open EvenSeparatorInsertion (missed)
open scoped Classical BigOperators
set_option autoImplicit false

structure Truncation {n : Nat} (A S : Finset (Fin n)) (r : Nat) where
  take : Fin r ↪ Fin n
  into : ∀ i,take i∈S
  apart : Disjoint A S

def Truncation.picked {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) : Finset (Fin n) :=
  Finset.univ.map T.take

def Truncation.carrier {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) : Finset (Fin n) := A∪T.picked

theorem Truncation.picked_subset {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) : T.picked⊆S := by
  intro x member
  obtain ⟨i,_,rfl⟩ := mem_map.mp member
  exact T.into i

theorem Truncation.picked_card {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) : T.picked.card=r := by
  simp [Truncation.picked]

theorem Truncation.carrier_card {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) :
    T.carrier.card=A.card+r := by
  unfold Truncation.carrier
  rw [card_union_of_disjoint (disjoint_of_subset_right T.picked_subset T.apart),T.picked_card]

abbrev Truncation.Vertices {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) :=
  {x : Fin n // x∈T.carrier.toList}

def Truncation.graph {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) (G : Graph n) :
    SimpleGraph T.Vertices :=
  (InitialCoreConnectivity.actualGraph G).induce {x : Fin n | x∈T.carrier.toList}

theorem Truncation.order {n r : Nat} {A S : Finset (Fin n)} (T : Truncation A S r) :
    Fintype.card T.Vertices=A.card+r := by
  rw [family_order T.carrier.toList T.carrier.nodup_toList,length_toList,T.carrier_card]

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

theorem prepare {n r d budget target : Nat} (G : Graph n) (A S : Finset (Fin n))
    (apart : Disjoint A S) (space : r≤S.card)
    (minimum : ∀ x∈A,d≤G.degreeIn (A∪S).toList x)
    (missing : (∑ v∈S,(missed G A v).card)≤budget)
    (interior : target≤2*(d-(S.card-r))) (outer : target≤2*A.card)
    (cross : ∀ i : Fin r,target≤max (d-(S.card-r)) (A.card-1+i.val)+(A.card-budget/(S.card-i.val))) :
    ∃ T : Truncation A S r,∀ H : SimpleGraph T.Vertices,T.graph G≤H →
      (¬ ∀ x y : T.Vertices,x≠y → H.Adj x y) →
      ∃ x y : T.Vertices,x≠y ∧ ¬H.Adj x y ∧ target≤H.degree x+H.degree y := by
  classical
  obtain ⟨sorted,onS,paid⟩ := SeparatorDeficitRank.rank S (fun v=>(missed G A v).card)
  let index (i : Fin r) : Fin S.card := ⟨S.card-1-i.val,by have h:=i.isLt;omega⟩
  let take : Fin r ↪ Fin n := ⟨fun i=>sorted (index i),fun i j same=>Fin.ext (by
    have reference := congrArg (fun x : Fin S.card=>x.val) (sorted.injective same)
    change S.card-1-i.val=S.card-1-j.val at reference
    have hi:=i.isLt
    have hj:=j.isLt
    omega)⟩
  let T : Truncation A S r := ⟨take,fun i=>onS (index i),apart⟩
  refine ⟨T,?_⟩
  intro H covered incomplete
  let U := T.Vertices
  let J := T.graph G
  let carry : Fin r ↪ U := ⟨fun i=>⟨T.take i,mem_toList.mpr (mem_union_right A (mem_map.mpr ⟨i,mem_univ _,rfl⟩))⟩,
    fun _ _ same=>T.take.injective (congrArg Subtype.val same)⟩
  let X : Finset U := Finset.univ.filter (fun x=>x.val∈A)
  have inX (v : U) : v∈X ↔ v.val∈A := by simp [X]
  have sameX : X.card=A.card := by
    let f : {x : U // x∈X} ≃ {x : Fin n // x∈A} :=
      ⟨fun x=>⟨x.val.val,(inX _).mp x.property⟩,
        fun x=>⟨⟨x.val,mem_toList.mpr (mem_union_left _ x.property)⟩,(inX _).mpr x.property⟩,
        fun _=>rfl,fun _=>rfl⟩
    simpa only [Fintype.card_coe] using Fintype.card_congr f
  have clean (i : Fin r) : carry i∉X := fun member=>Finset.disjoint_left.mp apart ((inX _).mp member) (T.into i)
  have cover (v : U) : v∈X ∨ ∃ i,carry i=v := by
    rcases mem_union.mp (mem_toList.mp v.property) with inside|chosen
    · exact Or.inl ((inX _).mpr inside)
    obtain ⟨i,_,same⟩ := mem_map.mp chosen
    exact Or.inr ⟨i,Subtype.ext same⟩
  have degreeJ (v : U) : J.degree v=G.degreeIn T.carrier.toList v.val := by
    rw [←card_neighborSet_eq_degree]
    refine Eq.trans ?_ (family_degree G T.carrier.toList T.carrier.nodup_toList v)
    exact Fintype.card_congr (Equiv.refl _)
  have onA (v : U) (inA : v∈X) : d-(S.card-r)≤H.degree v := by
    have low := minimum v.val ((inX _).mp inA)
    let forgotten := S\T.picked
    have cardForgotten : forgotten.card=S.card-r := by
      unfold forgotten
      rw [card_sdiff,inter_eq_left.mpr T.picked_subset,T.picked_card]
    have decomposition : A∪S=T.carrier∪forgotten := by
      ext w
      constructor
      · intro member
        rcases mem_union.mp member with onA|onS
        · exact mem_union_left _ (mem_union_left _ onA)
        by_cases picked : w∈T.picked
        · exact mem_union_left _ (mem_union_right _ picked)
        exact mem_union_right _ (mem_sdiff.mpr ⟨onS,picked⟩)
      intro member
      rcases mem_union.mp member with old|new
      · rcases mem_union.mp old with first|second
        · exact mem_union_left _ first
        exact mem_union_right _ (T.picked_subset second)
      exact mem_union_right _ (mem_sdiff.mp new).1
    have filter := Finset.card_union_le ((T.carrier).filter (G.Adj v.val)) (forgotten.filter (G.Adj v.val))
    have cap := card_le_card (filter_subset (G.Adj v.val) forgotten)
    rw [decomposition,degree_card,Finset.filter_union] at low
    rw [←degree_card G T.carrier v.val,←degreeJ] at filter
    have extra : J.degree v≤H.degree v := degree_le_of_le covered
    omega
  have onT (i : Fin r) : A.card-budget/(S.card-i.val)≤H.degree (carry i) := by
    have rank := paid (index i)
    have decr : (index i).val+1=S.card-i.val := by
      have hi:=i.isLt
      change S.card-1-i.val+1=S.card-i.val
      omega
    rw [decr] at rank
    have count : (missed G A (T.take i)).card≤budget/(S.card-i.val) := by
      have pos : 0<S.card-i.val := by have hi:=i.isLt;omega
      exact (Nat.le_div_iff_mul_le pos).mpr (by
        rw [Nat.mul_comm]
        exact rank.trans missing)
    have partition := Finset.card_filter_add_card_filter_not (s:=A) (G.Adj (T.take i))
    change (A.filter (G.Adj (T.take i))).card+(missed G A (T.take i)).card=A.card at partition
    have subset : A.filter (G.Adj (T.take i))⊆T.carrier.filter (G.Adj (carry i).val) := by
      intro x mem
      obtain ⟨onA,adj⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_union_left _ onA,adj⟩
    have cardinal := card_le_card subset
    rw [←degree_card G T.carrier (carry i).val,←degreeJ] at cardinal
    have extra : J.degree (carry i)≤H.degree (carry i) := degree_le_of_le covered
    omega
  exact C46RankedClosure.addable H X carry (fun i=>A.card-budget/(S.card-i.val))
    clean cover onA onT interior (by rw [sameX];exact outer) (fun i=>by rw [sameX];exact cross i) incomplete

#print axioms prepare
end Erdos556External.C46TruncatedShore
