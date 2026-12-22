module
import all Erdos556.DistinctRepresentatives

/-! Private #556, Christian Hissibini. Necessary finite selection for
four prescribed B anchors in the weighted red return. Small pools are
processed before the two medium and two full-capacity pools. No graph
or colouring enumeration is used. Not admitted as a standalone unit. -/
namespace Erdos556External.WeightedWitnessMatching
open Erdos556 DistinctRepresentatives
set_option autoImplicit false

/-- Actual distinct representatives for increasing prefix capacities.
This is the finite greedy theorem needed after sorting the weighted
transition pools; a uniform lower bound is not assumed. -/
theorem ordered_select {V : Type} (n : Nat) (choices : Fin n → List V)
    (distinct : ∀ i,(choices i).Nodup)
    (enough : ∀ i,i.val+1≤(choices i).length) :
    ∃ chosen : Fin n → V,Function.Injective chosen ∧ ∀ i,chosen i∈choices i := by
  classical
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,(by intro i;exact Fin.elim0 i),(by intro i;exact Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨a,ha,_⟩ := ThreeTransitions.chooseFresh (choices 0) [] (distinct 0)
      (by have h := enough 0;simp at h ⊢;omega)
    let reduced := fun i : Fin n => (choices i.succ).erase a
    have reducedDistinct : ∀ i,(reduced i).Nodup := fun i => List.Nodup.erase a (distinct i.succ)
    have reducedEnough : ∀ i,i.val+1≤(reduced i).length := by
      intro i
      have before := enough i.succ
      have removed := List.le_length_erase (l:=choices i.succ) (a:=a)
      change i.val+1≤((choices i.succ).erase a).length
      change i.val+1+1≤(choices i.succ).length at before
      omega
    obtain ⟨tail,ti,tm⟩ := ih reduced reducedDistinct reducedEnough
    have fresh : ∀ i,tail i≠a := fun i => ((distinct i.succ).mem_erase_iff.mp (tm i)).1
    refine ⟨Fin.cases a tail,?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro;rfl
        · intro equal
          exact False.elim (fresh j (by simpa using equal.symm))
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro equal
          exact False.elim (fresh i (by simpa using equal))
        · intro equal
          exact congrArg Fin.succ (ti (by simpa using equal))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact List.mem_of_mem_erase (tm j)

theorem ordered_select_avoiding {V : Type} (n : Nat) (choices : Fin n → List V) (banned : List V)
    (distinct : ∀ i,(choices i).Nodup)
    (enough : ∀ i,i.val+1+banned.length≤(choices i).length) :
    ∃ chosen : Fin n → V,Function.Injective chosen ∧
      ∀ i,chosen i∈choices i ∧ chosen i∉banned := by
  classical
  let reduced := fun i => available (choices i) banned
  have rd : ∀ i,(reduced i).Nodup := fun i => (distinct i).filter _
  have re : ∀ i,i.val+1≤(reduced i).length := by
    intro i
    have budget := available_budget (choices i) banned (distinct i)
    have enough := enough i
    change i.val+1≤(available (choices i) banned).length
    omega
  obtain ⟨chosen,injective,member⟩ := ordered_select n reduced rd re
  exact ⟨chosen,injective,fun i => (mem_available _ _ _).mp (member i)⟩

#print axioms Erdos556External.WeightedWitnessMatching.ordered_select_avoiding

/-- Physical internal transition corresponding to a sorted pool index:
weak transitions first, then the two B-U transitions, then the two B-B
transitions. This order concerns choice only, not the graph walk. -/
def position {n : Nat} (j : Fin (n+4)) : Fin (n+4) :=
  ⟨if j.val<n then j.val+3 else if j.val=n then 2 else if j.val=n+1 then n+3
    else if j.val=n+2 then 0 else 1,by have := j.isLt;(repeat' split) <;> omega⟩

def rank {n : Nat} (i : Fin (n+4)) : Fin (n+4) :=
  ⟨if i.val<2 then n+2+i.val else if i.val=2 then n else if i.val=n+3 then n+1 else i.val-3,
    by have := i.isLt;(repeat' split) <;> omega⟩

private theorem position_weak {n : Nat} (j : Fin (n+4)) (weak : j.val<n) :
    position j=⟨j.val+3,by omega⟩ := by simp [position,weak]

private theorem position_mid_first (n : Nat) :
    position (⟨n,by omega⟩ : Fin (n+4))=⟨2,by omega⟩ := by
  apply Fin.ext
  change (if n<n then n+3 else if n=n then 2 else if n=n+1 then n+3 else if n=n+2 then 0 else 1)=2
  (repeat' split) <;> omega

private theorem position_mid_last (n : Nat) :
    position (⟨n+1,by omega⟩ : Fin (n+4))=Fin.last (n+3) := by
  apply Fin.ext
  change (if n+1<n then n+1+3 else if n+1=n then 2 else if n+1=n+1 then n+3 else if n+1=n+2 then 0 else 1)=n+3
  (repeat' split) <;> omega

private theorem position_high_first (n : Nat) :
    position (⟨n+2,by omega⟩ : Fin (n+4))=⟨0,by omega⟩ := by
  apply Fin.ext
  change (if n+2<n then n+2+3 else if n+2=n then 2 else if n+2=n+1 then n+3 else if n+2=n+2 then 0 else 1)=0
  (repeat' split) <;> omega

private theorem position_high_last (n : Nat) :
    position (Fin.last (n+3))=(⟨1,by omega⟩ : Fin (n+4)) := by
  apply Fin.ext
  change (if n+3<n then n+3+3 else if n+3=n then 2 else if n+3=n+1 then n+3 else if n+3=n+2 then 0 else 1)=1
  (repeat' split) <;> omega

theorem position_rank {n : Nat} (i : Fin (n+4)) : position (rank i)=i := by
  by_cases small : i.val<2
  · by_cases zero : i.val=0
    · have same : i=(⟨0,by omega⟩ : Fin (n+4)) := Fin.ext zero
      rw [same]
      have value : rank (⟨0,by omega⟩ : Fin (n+4))=⟨n+2,by omega⟩ := rfl
      rw [value,position_high_first]
    · have same : i=(⟨1,by omega⟩ : Fin (n+4)) := Fin.ext (by change i.val=1;omega)
      rw [same]
      have value : rank (⟨1,by omega⟩ : Fin (n+4))=Fin.last (n+3) := rfl
      rw [value,position_high_last]
  by_cases mid : i.val=2
  · have same : i=(⟨2,by omega⟩ : Fin (n+4)) := Fin.ext mid
    rw [same]
    have value : rank (⟨2,by omega⟩ : Fin (n+4))=⟨n,by omega⟩ := rfl
    rw [value,position_mid_first]
  by_cases last : i.val=n+3
  · have same : i=Fin.last (n+3) := Fin.ext last
    rw [same]
    have value : rank (Fin.last (n+3))=(⟨n+1,by omega⟩ : Fin (n+4)) := by
      apply Fin.ext
      change (if n+3<2 then n+2+(n+3) else if n+3=2 then n else if n+3=n+3 then n+1 else (n+3)-3)=n+1
      (repeat' split) <;> omega
    rw [value,position_mid_last]
  · have bound := i.isLt
    have weak : i.val-3<n := by omega
    have value : rank i=(⟨i.val-3,by omega⟩ : Fin (n+4)) := by simp [rank,small,mid,last]
    rw [value,position_weak _ weak]
    exact Fin.ext (by change i.val-3+3=i.val;omega)

theorem rank_injective {n : Nat} : Function.Injective (rank (n:=n)) := by
  intro i j equal
  have same := congrArg position equal
  simpa only [position_rank] using same

/-- Real witness selection for the weighted return, after the two end
witnesses have been explicitly banned. It transports the chosen order
back to the actual transition order. -/
theorem weighted_middle_select {V : Type} {n : Nat}
    (choices : Fin (n+4) → List V) (banned : List V)
    (distinct : ∀ i,(choices i).Nodup)
    (weak : ∀ i : Fin (n+4),3≤i.val → i.val<n+3 → n+banned.length≤(choices i).length)
    (medium : n+2+banned.length≤(choices ⟨2,by omega⟩).length ∧
      n+2+banned.length≤(choices (Fin.last (n+3))).length)
    (strong : n+4+banned.length≤(choices ⟨0,by omega⟩).length ∧ n+4+banned.length≤(choices ⟨1,by omega⟩).length) :
    ∃ chosen : Fin (n+4) → V,Function.Injective chosen ∧
      ∀ i,chosen i∈choices i ∧ chosen i∉banned := by
  have enough : ∀ j : Fin (n+4),j.val+1+banned.length≤(choices (position j)).length := by
    intro j
    by_cases low : j.val<n
    · rw [position_weak j low]
      have cap := weak ⟨j.val+3,by omega⟩ (by change 3≤j.val+3;omega) (by change j.val+3<n+3;omega)
      omega
    by_cases firstMid : j.val=n
    · have same : j=(⟨n,by omega⟩ : Fin (n+4)) := Fin.ext firstMid
      rw [same,position_mid_first]
      have cap := medium.1
      change n+1+banned.length≤_
      omega
    by_cases lastMid : j.val=n+1
    · have same : j=(⟨n+1,by omega⟩ : Fin (n+4)) := Fin.ext lastMid
      rw [same,position_mid_last]
      exact medium.2
    by_cases firstHigh : j.val=n+2
    · have same : j=(⟨n+2,by omega⟩ : Fin (n+4)) := Fin.ext firstHigh
      rw [same,position_high_first]
      have cap := strong.1
      change n+2+1+banned.length≤_
      omega
    · have same : j=Fin.last (n+3) := Fin.ext (by change j.val=n+3;have := j.isLt;omega)
      rw [same,position_high_last]
      exact strong.2
  obtain ⟨selected,injective,member⟩ := ordered_select_avoiding (n+4)
    (fun j => choices (position j)) banned (fun j => distinct _) enough
  refine ⟨selected ∘ rank,injective.comp rank_injective,?_⟩
  intro i
  have result := member (rank i)
  change selected (rank i)∈choices i ∧ selected (rank i)∉banned
  simpa only [position_rank] using result

#print axioms Erdos556External.WeightedWitnessMatching.weighted_middle_select

end Erdos556External.WeightedWitnessMatching
