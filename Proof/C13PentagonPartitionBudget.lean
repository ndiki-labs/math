module
import all C13PartitionEdgeLedger

/-! Christian Hissibini, private. Apply the genuine full-cut matching bound
to every pair of removed pentagons. The edge ledger retains the original
terminal cut and its exact contacts with the rims. -/
namespace Erdos556External.C13PentagonPartitionBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13TerminalChain C13PhysicalRims
open C13PartitionEdgeLedger C13PhysicalRimCover
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev image {n m : Nat} (f : Fin m ↪ Fin n) : Finset (Fin n) := Finset.univ.map f

noncomputable local instance optionFintype {ι : Type} [Fintype ι] : Fintype (Option ι) := by
  classical
  let incl : ι ↪ Option ι := ⟨some,fun _ _ eq=>Option.some.inj eq⟩
  refine ⟨insert none (Finset.univ.map incl),?_⟩
  intro i
  cases i with
  | none => exact Finset.mem_insert_self _ _
  | some j => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

abbrev block {n m t : Nat} {G : Graph n} (family : Fin t→Rim G 5) (label : Fin m ↪ Fin n) :
    Option (Fin t)→Finset (Fin n) :=
  fun i=>i.elim (image label) (fun j=>image (family j).vertices)

private theorem range_cast {n a b : Nat} {G : Graph n} (r : Rim G a) (eq : a=b) :
    Set.range ((eq ▸ r : Rim G b).vertices)=Set.range r.vertices := by
  subst b
  rfl

theorem realize {n m t : Nat} {G : Graph n} {label : Fin m ↪ Fin n}
    (chain : Chain G m label (List.replicate t 5)) :
    ∃ family : Fin t→Rim G 5,
      (∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) ∧
      (∀ i,Disjoint (Set.range (family i).vertices) (Set.range label)) ∧
      (Finset.univ : Finset (Option (Fin t))).biUnion (block family label)=Finset.univ := by
  obtain ⟨rows,orders,apart,clean,_,covers⟩ := C13PhysicalRimCover.covers chain
  have length : rows.length=t := by
    have eq := congrArg List.length orders
    simpa using eq
  let row (i : Fin t) : Layer G := rows[i.val]'(by rw [length];exact i.isLt)
  have atRow (i : Fin t) : row i∈rows := List.getElem_mem _
  have five (i : Fin t) : (row i).order=5 := by
    have identity : (row i).order∈rows.map Layer.order := List.mem_map.mpr ⟨row i,atRow i,rfl⟩
    rw [orders] at identity
    exact (List.mem_replicate.mp identity).2
  let R (i : Fin t) : Rim G 5 := five i ▸ (row i).rim
  have range (i : Fin t) : Set.range (R i).vertices=Set.range (row i).rim.vertices :=
    range_cast (row i).rim (five i)
  have pair (i j : Fin t) (less : i.val<j.val) : separated (row i) (row j) :=
    (List.pairwise_iff_getElem.mp apart) i.val j.val (by omega : i.val<rows.length)
      (by omega : j.val<rows.length) less
  have allPair (i j : Fin t) (different : i≠j) : Disjoint (Set.range (R i).vertices) (Set.range (R j).vertices) := by
    rw [range,range]
    rcases lt_or_gt_of_ne (fun h=>different (Fin.ext h)) with before|after
    · exact pair i j before
    exact (pair j i after).symm
  have exterior (i : Fin t) : Disjoint (Set.range (R i).vertices) (Set.range label) := by
    rw [range]
    exact clean _ (atRow i)
  refine ⟨R,allPair _ _,exterior,?_⟩
  classical
  ext x
  change x∈((Finset.univ : Finset (Option (Fin t))).biUnion (block R label)) ↔ x∈(Finset.univ : Finset (Fin n))
  suffices inside : x∈((Finset.univ : Finset (Option (Fin t))).biUnion (block R label)) from
    ⟨fun _=>Finset.mem_univ _,fun _=>inside⟩
  apply Finset.mem_biUnion.mpr
  have joined : x∈allVertices rows∪image label := by rw [covers]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp joined with earlier | last
  · obtain ⟨A,inRows,inRim⟩ := belongs.mp earlier
    obtain ⟨i,hi,idA⟩ := List.getElem_of_mem inRows
    let j : Fin t := ⟨i,by omega⟩
    have eq : row j=A := idA
    have xAt : x∈Set.range (R j).vertices := (range j).symm ▸ member.mp (eq.symm ▸ inRim)
    exact ⟨some j,Finset.mem_univ _,by simpa [block,image] using xAt⟩
  exact ⟨none,Finset.mem_univ _,last⟩

private theorem option_sum {ι : Type} [Fintype ι] (f : Option ι→Nat) :
    (∑ i : Option ι,f i)=(∑ i : ι,f (some i))+f none := by
  classical
  let someLabel : ι ↪ Option ι := ⟨some,fun _ _ eq=>Option.some.inj eq⟩
  have all : (Finset.univ : Finset (Option ι)).erase none=Finset.univ.map someLabel := by
    ext a
    cases a with
    | none => simp [someLabel]
    | some i =>
      constructor
      · intro _
        exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
      intro _
      exact Finset.mem_erase.mpr ⟨by simp,Finset.mem_univ _⟩
  rw [←Finset.sum_erase_add Finset.univ f (Finset.mem_univ none),all,Finset.sum_map]
  rfl

private theorem induce_eq {n m : Nat} (G : Graph n) (F : Fin m ↪ Fin n) :
    G.edgeCountIn (image F).toList=(G.induced F F.injective).edgeCount := by
  have order : (image F).toList.Perm ((List.finRange m).map F) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((List.nodup_finRange _).map F.injective)).mpr
    intro x
    simp [image]
  rw [G.edgeCountIn_perm order,←G.edgeCountIn_induced F F.injective,Graph.edgeCountIn_finRange]

theorem account {n m t : Nat} (G : Graph n) (family : Fin t→Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    (terminal : ∀ i,Disjoint (Set.range (family i).vertices) (Set.range label))
    (cover : (Finset.univ : Finset (Option (Fin t))).biUnion (block family label)=Finset.univ) :
    2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+
      10*t+(9*(t*(t-1))+2*(t/2))+
      2*(∑ i : Fin t,directed G (image (family i).vertices) (image label)) := by
  classical
  have allApart {i j : Option (Fin t)} (different : i≠j) :
      Disjoint (block family label i) (block family label j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    cases i with
    | none =>
      cases j with
      | none => exact different rfl
      | some j =>
        have atLeft : x∈Set.range label := by simpa [block,image] using hx
        have atRight : x∈Set.range (family j).vertices := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (terminal j) atRight atLeft
    | some i =>
      have atLeft : x∈Set.range (family i).vertices := by simpa [block,image] using hx
      cases j with
      | none =>
        have atRight : x∈Set.range label := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (terminal i) atLeft atRight
      | some j =>
        have atRight : x∈Set.range (family j).vertices := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (apart fun eq=>different (congrArg some eq)) atLeft atRight
  have total := C13PartitionEdgeLedger.partition G (block family label) @allApart cover
  rw [option_sum (fun i=>∑ j : Option (Fin t),directed G (block family label i) (block family label j))] at total
  have first (i : Fin t) :
      (∑ j : Option (Fin t),directed G (block family label (some i)) (block family label j))=
      (∑ j : Fin t,directed G (image (family i).vertices) (image (family j).vertices))+
        directed G (image (family i).vertices) (image label) := option_sum _
  have last :
      (∑ j : Option (Fin t),directed G (block family label none) (block family label j))=
      (∑ j : Fin t,directed G (image label) (image (family j).vertices))+directed G (image label) (image label) :=
    option_sum _
  simp_rw [first,last,Finset.sum_add_distrib] at total
  have mirror : (∑ i : Fin t,directed G (image label) (image (family i).vertices))=
      ∑ i : Fin t,directed G (image (family i).vertices) (image label) :=
    Finset.sum_congr rfl (fun i _=>symmetric G _ _)
  rw [mirror,diagonal,induce_eq] at total
  let score (i j : Fin t) := directed G (image (family i).vertices) (image (family j).vertices)
  have self (i : Fin t) : score i i≤10 := by
    unfold score
    rw [diagonal,induce_eq]
    have bound := C13ShortestOddRim.rim_ceiling G (family i) (by decide) shorter
    omega
  have split (i : Fin t) : (∑ j : Fin t,score i j)=(∑ j∈Finset.univ.erase i,score i j)+score i i :=
    (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ _)).symm
  have crossing (i j : Fin t) : score i j=C13PentagonCutMatching.count (family i) (family j) :=
    rim_cross (family i) (family j)
  have cross := C13PentagonCutMatching.directed_budget G family shorter avoid apart
  simp_rw [←crossing] at cross
  have internal := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>self i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at internal
  change 2*G.edgeCount=(∑ i : Fin t,∑ j : Fin t,score i j)+_+(_+_) at total
  simp_rw [split,Finset.sum_add_distrib] at total
  omega

set_option pp.fullNames true in
#check @account
#print axioms realize
#print axioms account

end Erdos556External.C13PentagonPartitionBudget
