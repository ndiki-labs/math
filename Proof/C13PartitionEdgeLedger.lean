module
import all C13PhysicalRimCover

/-! Christian Hissibini, private. Count oriented edges across the physical
partition, so no edge is paid twice by two different layer pairs. -/
namespace Erdos556External.C13PartitionEdgeLedger

open RamseyC12 C12RostaFrame C12RostaRed
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def directed {n : Nat} (G : Graph n) (A B : Finset (Fin n)) : Nat :=
  ∑ x∈A,∑ y∈B,if G.adj x y then 1 else 0

private theorem degree_in {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    G.degreeIn S.toList x=∑ y∈S,if G.adj x y then 1 else 0 := by
  classical
  have h := S.nodup_toList.card_eq_countP (P:=fun y=>G.adj x y=true)
  have agree : (fun y=>decide (G.adj x y=true))=G.adj x := by
    funext y
    cases G.adj x y <;> rfl
  rw [agree] at h
  have count : G.degreeIn S.toList x=(S.filter (fun y=>G.adj x y=true)).card := by
    simpa [Graph.degreeIn] using h.symm
  rw [count,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem diagonal {n : Nat} (G : Graph n) (A : Finset (Fin n)) :
    directed G A A=2*G.edgeCountIn A.toList := by
  have bill := G.degree_sum A.toList
  have degree : (∑ x∈A,G.degreeIn A.toList x)=(A.toList.map (G.degreeIn A.toList)).sum := by
    simpa using List.sum_toFinset (G.degreeIn A.toList) A.nodup_toList
  unfold directed
  simp_rw [←degree_in G A]
  exact degree.trans bill

theorem symmetric {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    directed G A B=directed G B A := by
  unfold directed
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _=>Finset.sum_congr rfl (fun y _=>?_))
  rw [G.symm y x]

theorem partition {n : Nat} {ι : Type} [Fintype ι] (G : Graph n)
    (block : ι→Finset (Fin n))
    (apart : ∀ {i j},i≠j → Disjoint (block i) (block j))
    (cover : (Finset.univ : Finset ι).biUnion block=Finset.univ) :
    2*G.edgeCount=(∑ i : ι,∑ j : ι,directed G (block i) (block j)) := by
  classical
  have pairwise : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint block :=
    fun _ _ _ _ distinct=>apart distinct
  have base := diagonal G (Finset.univ : Finset (Fin n))
  have reorder : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    simp
  rw [G.edgeCountIn_perm reorder,G.edgeCountIn_finRange] at base
  rw [←base]
  unfold directed
  calc
    _ = ∑ i : ι,∑ x∈block i,∑ y : Fin n,if G.adj x y then 1 else 0 := by
      rw [←Finset.sum_biUnion pairwise,cover]
    _ = ∑ i : ι,∑ x∈block i,∑ j : ι,∑ y∈block j,if G.adj x y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      rw [←Finset.sum_biUnion pairwise,cover]
    _ = _ := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)

theorem rim_cross {n : Nat} {G : Graph n} (R S : Rim G 5) :
    directed G (Finset.univ.map R.vertices) (Finset.univ.map S.vertices)=
      C13PentagonCutMatching.count R S := by
  classical
  unfold directed C13PentagonCutMatching.count
  simp only [Finset.sum_map]
  rw [Finset.sum_comm (f:=fun i j=>if G.adj (R.vertices i) (S.vertices j) then (1 : Nat) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have out (x : Fin n) : (touches R x).card=∑ j : Fin 5,if G.adj (R.vertices j) x then 1 else 0 := by
    have matchRows : touches R x=Finset.univ.filter (fun j=>G.adj (R.vertices j) x=true) := by
      ext j
      rw [touches_iff,Finset.mem_filter]
      simp [C12ShortCircumference.relation]
    rw [matchRows,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [out]

set_option pp.fullNames true in
#check @partition
#print axioms partition
#print axioms rim_cross

end Erdos556External.C13PartitionEdgeLedger
