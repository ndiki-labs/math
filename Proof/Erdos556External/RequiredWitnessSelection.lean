module
import all Erdos556.DistinctRepresentatives

/-! Private #556, Christian Hissibini.
Choose exactly m witnesses while retaining all parity attachments and
at least k witnesses in each block. Duplicate requirements are removed
by finite list induction. No graph or permutation enumeration is used.
-/
namespace Erdos556External.RequiredWitnessSelection

open Erdos556 DistinctRepresentatives

theorem distinct_cover {V : Type u} (requirements : List V) :
    ∃ selected : List V,selected.Nodup ∧ selected ⊆ requirements ∧ requirements ⊆ selected ∧
      selected.length ≤ requirements.length := by
  classical
  induction requirements with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨chosen,distinct,subset,cover,size⟩ := ih
    by_cases member : x ∈ chosen
    · refine ⟨chosen,distinct,(fun _ h => List.mem_cons_of_mem x (subset h)),?_,by simp; omega⟩
      intro y hy
      rcases List.mem_cons.mp hy with equal | tail
      · simpa only [equal] using member
      · exact cover tail
    · refine ⟨x::chosen,List.nodup_cons.mpr ⟨member,distinct⟩,?_,?_,by simp; omega⟩
      · intro y hy
        rcases List.mem_cons.mp hy with equal | tail
        · exact List.mem_cons.mpr (Or.inl equal)
        · exact List.mem_cons_of_mem x (subset tail)
      · intro y hy
        rcases List.mem_cons.mp hy with equal | tail
        · exact List.mem_cons.mpr (Or.inl equal)
        · exact List.mem_cons_of_mem x (cover tail)

theorem include_required {V : Type u} (candidates required : List V) (m : Nat)
    (distinct : candidates.Nodup) (requiredDistinct : required.Nodup) (subset : required ⊆ candidates)
    (room : required.length ≤ m) (many : m ≤ candidates.length) :
    ∃ chosen : List V,chosen.Nodup ∧ chosen ⊆ candidates ∧ chosen.length=m ∧ required ⊆ chosen := by
  classical
  let free := available candidates required
  have budget := available_budget candidates required distinct
  change candidates.length ≤ free.length+required.length at budget
  have enough : m-required.length ≤ free.length := by omega
  let extra := free.take (m-required.length)
  have extraSize : extra.length=m-required.length := by simp [extra,List.length_take,Nat.min_eq_left enough]
  have freeDistinct : free.Nodup := distinct.filter _
  have extraDistinct : extra.Nodup := freeDistinct.take
  have extraInfo : ∀ x ∈ extra,x ∈ candidates ∧ x ∉ required := by
    intro x hx
    exact (mem_available x candidates required).mp (List.mem_of_mem_take hx)
  have chosenDistinct : (required++extra).Nodup := List.nodup_append.mpr
    ⟨requiredDistinct,extraDistinct,fun x hx y hy equal => (extraInfo y hy).2 (equal ▸ hx)⟩
  refine ⟨required++extra,chosenDistinct,?_,?_,(fun _ hx => List.mem_append_left _ hx)⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (subset (a := x)) (fun h => (extraInfo x h).1)
  · simp only [List.length_append,extraSize]
    omega

theorem split_length {V : Type u} [DecidableEq V] (A B chosen : List V)
    (apart : ∀ x ∈ A,∀ y ∈ B,x ≠ y) (cover : chosen ⊆ A++B) :
    (chosen.filter (fun x => decide (x ∈ A))).length+
      (chosen.filter (fun x => decide (x ∈ B))).length=chosen.length := by
  induction chosen with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => cover (List.mem_cons_of_mem x hy))
    have member : x ∈ A++B := cover (by simp)
    by_cases left : x ∈ A
    · have notRight : x ∉ B := fun right => apart x left x right rfl
      simp [left,notRight] at * <;> omega
    · have right : x ∈ B := (List.mem_append.mp member).resolve_left left
      simp [left,right] at * <;> omega

theorem preserve_blocks_and_marks {V : Type u} [DecidableEq V]
    (A B marks : List V) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (apart : ∀ x ∈ A,∀ y ∈ B,x ≠ y) (marksSubset : marks ⊆ A++B)
    (m k : Nat) (aEnough : k ≤ A.length) (bEnough : k ≤ B.length)
    (room : 2*k+marks.length ≤ m) (many : m ≤ A.length+B.length) :
    ∃ P Q : List V,P.Nodup ∧ Q.Nodup ∧ P ⊆ A ∧ Q ⊆ B ∧
      P.length+Q.length=m ∧ k ≤ P.length ∧ k ≤ Q.length ∧ marks ⊆ P++Q := by
  let raw := (A.take k++B.take k)++marks
  have aTakeSize : (A.take k).length=k := by simp [List.length_take,Nat.min_eq_left aEnough]
  have bTakeSize : (B.take k).length=k := by simp [List.length_take,Nat.min_eq_left bEnough]
  have rawSize : raw.length=2*k+marks.length := by
    simp only [raw,List.length_append,aTakeSize,bTakeSize]
    omega
  have rawSubset : raw ⊆ A++B := by
    intro x hx
    rcases List.mem_append.mp hx with before | mark
    · rcases List.mem_append.mp before with a | b
      · exact List.mem_append_left _ (List.mem_of_mem_take a)
      · exact List.mem_append_right _ (List.mem_of_mem_take b)
    · exact marksSubset mark
  obtain ⟨required,requiredDistinct,requiredSubset,requiredCover,requiredSize⟩ := distinct_cover raw
  obtain ⟨chosen,chosenDistinct,chosenSubset,chosenSize,chosenCover⟩ :=
    include_required (A++B) required m (List.nodup_append.mpr ⟨aDistinct,bDistinct,apart⟩)
      requiredDistinct (List.Subset.trans requiredSubset rawSubset) (by omega)
      (by simpa only [List.length_append] using many)
  let P := chosen.filter (fun x => decide (x ∈ A))
  let Q := chosen.filter (fun x => decide (x ∈ B))
  have pMember : ∀ x,x ∈ P ↔ x ∈ chosen ∧ x ∈ A := by intro x; simp [P]
  have qMember : ∀ x,x ∈ Q ↔ x ∈ chosen ∧ x ∈ B := by intro x; simp [Q]
  have aPreserved : A.take k ⊆ P := by
    intro x hx
    apply (pMember x).mpr
    exact ⟨chosenCover (requiredCover (List.mem_append_left marks (List.mem_append_left _ hx))),List.mem_of_mem_take hx⟩
  have bPreserved : B.take k ⊆ Q := by
    intro x hx
    apply (qMember x).mpr
    exact ⟨chosenCover (requiredCover (List.mem_append_left marks (List.mem_append_right _ hx))),List.mem_of_mem_take hx⟩
  have aTakeDistinct : (A.take k).Nodup := aDistinct.take
  have bTakeDistinct : (B.take k).Nodup := bDistinct.take
  have pEnough := aTakeDistinct.length_le_of_subset aPreserved
  have qEnough := bTakeDistinct.length_le_of_subset bPreserved
  have count := split_length A B chosen apart chosenSubset
  change P.length+Q.length=chosen.length at count
  refine ⟨P,Q,chosenDistinct.filter _,chosenDistinct.filter _,
    (fun _ hx => ((pMember _).mp hx).2),(fun _ hx => ((qMember _).mp hx).2),count.trans chosenSize,
    by omega,by omega,?_⟩
  intro x hx
  have inChosen := chosenCover (requiredCover (List.mem_append_right (A.take k++B.take k) hx))
  rcases List.mem_append.mp (chosenSubset inChosen) with a | b
  · exact List.mem_append_left _ ((pMember x).mpr ⟨inChosen,a⟩)
  · exact List.mem_append_right _ ((qMember x).mpr ⟨inChosen,b⟩)

#check distinct_cover
#print axioms distinct_cover
#check include_required
#print axioms include_required
#check split_length
#print axioms split_length
#check preserve_blocks_and_marks
#print axioms preserve_blocks_and_marks

end Erdos556External.RequiredWitnessSelection
