module
import all Erdos556.CommonNeighbourPools

/-! Private #556, Christian Hissibini.
r85 opposed reserves: remove the actual missing attachments of at most
six distinguished witnesses. At d=6 this loses at most36 anchors in the
whole cut. The endpoint attachments are constructed on the retained set.
-/
namespace Erdos556External.DefectEndpointCleaning

open Erdos556 CommonNeighbourPools DistinctRepresentatives

theorem degree_defect_sum {N : Nat} (vertices : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (w : Fin N) :
    (neighbours vertices colour c w).length+
      (vertices.filter (fun x => decide (colour w x ≠ c))).length=vertices.length := by
  induction vertices with
  | nil => simp [neighbours]
  | cons x xs ih =>
    by_cases edge : colour w x=c
    · simp [neighbours,edge] at * <;> omega
    · simp [neighbours,edge] at * <;> omega

theorem flatmap_length_bound {A : Type u} {V : Type v} (rows : List A)
    (choices : A → List V) (d : Nat) (bound : ∀ a ∈ rows,(choices a).length ≤ d) :
    (rows.flatMap choices).length ≤ rows.length*d := by
  induction rows with
  | nil => simp
  | cons a rest ih =>
    have first := bound a (by simp)
    have tail := ih (fun b hb => bound b (List.mem_cons_of_mem a hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem clean_marked_endpoints {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (marked : List (Fin N × Fin 3)) (d : Nat)
    (defects : ∀ wc ∈ marked,vertices.length ≤ (neighbours vertices colour wc.2 wc.1).length+d) :
    ∃ clean : List (Fin N),clean.Nodup ∧ clean ⊆ vertices ∧
      vertices.length ≤ clean.length+marked.length*d ∧
      ∀ wc ∈ marked,∀ x ∈ clean,colour wc.1 x=wc.2 := by
  classical
  let bad := fun wc : Fin N × Fin 3 => vertices.filter (fun x => decide (colour wc.1 x ≠ wc.2))
  let banned := marked.flatMap bad
  have badSmall : ∀ wc ∈ marked,(bad wc).length ≤ d := by
    intro wc hwc
    have split := degree_defect_sum vertices colour wc.2 wc.1
    have budget := defects wc hwc
    change (vertices.filter (fun x => decide (colour wc.1 x ≠ wc.2))).length ≤ d
    omega
  have bannedSmall : banned.length ≤ marked.length*d := flatmap_length_bound marked bad d badSmall
  let clean := available vertices banned
  have budget := available_budget vertices banned distinct
  change vertices.length ≤ clean.length+banned.length at budget
  refine ⟨clean,distinct.filter _,(fun _ hx => ((mem_available _ _ _).mp hx).1),by omega,?_⟩
  intro wc hwc x hx
  have info := (mem_available x vertices banned).mp hx
  apply Classical.byContradiction
  intro missing
  apply info.2
  exact List.mem_flatMap.mpr ⟨wc,hwc,List.mem_filter.mpr ⟨info.1,by simp [missing]⟩⟩


theorem clean_two_sides {N : Nat} (A B : List (Fin N))
    (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (apart : ∀ x ∈ A,∀ y ∈ B,x ≠ y)
    (colour : EdgeColouring N) (marked : List (Fin N × Fin 3)) (d : Nat)
    (defects : ∀ wc ∈ marked,(A++B).length ≤ (neighbours (A++B) colour wc.2 wc.1).length+d) :
    ∃ U V : List (Fin N),U.Nodup ∧ V.Nodup ∧ U ⊆ A ∧ V ⊆ B ∧
      A.length+B.length ≤ U.length+V.length+marked.length*d ∧
      ∀ wc ∈ marked,∀ x ∈ U++V,colour wc.1 x=wc.2 := by
  classical
  obtain ⟨clean,cleanDistinct,cleanSubset,remaining,complete⟩ :=
    clean_marked_endpoints (A++B) (List.nodup_append.mpr ⟨aDistinct,bDistinct,apart⟩)
      colour marked d defects
  let U := A.filter (fun x => decide (x ∈ clean))
  let V := B.filter (fun x => decide (x ∈ clean))
  have uMember : ∀ x,x ∈ U ↔ x ∈ A ∧ x ∈ clean := by intro x; simp [U]
  have vMember : ∀ x,x ∈ V ↔ x ∈ B ∧ x ∈ clean := by intro x; simp [V]
  have cover : clean ⊆ U++V := by
    intro x hx
    rcases List.mem_append.mp (cleanSubset hx) with a | b
    · exact List.mem_append_left _ ((uMember x).mpr ⟨a,hx⟩)
    · exact List.mem_append_right _ ((vMember x).mpr ⟨b,hx⟩)
  have count := cleanDistinct.length_le_of_subset cover
  simp only [List.length_append] at remaining count
  refine ⟨U,V,aDistinct.filter _,bDistinct.filter _,(fun _ hx => ((uMember _).mp hx).1),
    (fun _ hx => ((vMember _).mp hx).1),by omega,?_⟩
  intro wc hwc x hx
  apply complete wc hwc x
  rcases List.mem_append.mp hx with u | v
  · exact ((uMember x).mp u).2
  · exact ((vMember x).mp v).2

#check degree_defect_sum
#print axioms degree_defect_sum
#check flatmap_length_bound
#print axioms flatmap_length_bound
#check clean_marked_endpoints
#print axioms clean_marked_endpoints
#check clean_two_sides
#print axioms clean_two_sides

end Erdos556External.DefectEndpointCleaning
