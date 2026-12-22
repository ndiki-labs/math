module
import all Odd29ContactBlocks

namespace Erdos556External.Odd22TileChoose
open Odd29ContactBlocks
set_option autoImplicit false

private def across {α : Type} (test : α → List α → Bool) : List α → Bool
  | [] => false
  | a::tail => test a tail || across test tail

private theorem across_true {α : Type} (test : α → List α → Bool)
    (lead : List α) (a : α) (tail : List α) (yes : test a tail=true) :
    across test (lead++a::tail)=true := by
  induction lead with
  | nil => simp [across,yes]
  | cons b pre ih => simp [across,ih]

def possible {w : Nat} (rule : Label w → Label w → Bool) : Nat → List (Label w) → Bool
  | 0,_ => true
  | k+1,L => if k+1≤L.length then across (fun a tail=>possible rule k (tail.filter (rule a))) L else false

private theorem first_member {α : Type} [DecidableEq α] (L : List α) (F : Finset α)
    (positive : F.Nonempty) (subset : ∀ a∈F,a∈L) :
    ∃ lead a tail,L=lead++a::tail ∧ a∈F ∧ ∀ b∈F,b≠a → b∈tail := by
  induction L with
  | nil =>
    obtain ⟨a,ha⟩ := positive
    exact False.elim (List.not_mem_nil (subset a ha))
  | cons a tail ih =>
    by_cases hit : a∈F
    · refine ⟨[],a,tail,rfl,hit,?_⟩
      intro b hb ne
      exact (List.mem_cons.mp (subset b hb)).resolve_left ne
    obtain ⟨lead,x,rest,eq,hx,after⟩ := ih (fun b hb=>
      (List.mem_cons.mp (subset b hb)).resolve_left (fun same=>hit (same ▸ hb)))
    exact ⟨a::lead,x,rest,congrArg (List.cons a) eq,hx,after⟩

theorem succeeds {w : Nat} (rule : Label w → Label w → Bool) (L : List (Label w)) (F : Finset (Label w))
    (subset : ∀ a∈F,a∈L) (pair : ∀ a∈F,∀ b∈F,a≠b → rule a b=true) :
    possible rule F.card L=true := by
  classical
  generalize card : F.card=k
  induction k generalizing F L with
  | zero => rfl
  | succ k ih =>
    obtain ⟨pre,a,tail,eq,hit,after⟩ := first_member L F (Finset.card_pos.mp (by omega)) subset
    have incl : F⊆L.toFinset := fun a ha=>List.mem_toFinset.mpr (subset a ha)
    have length : k+1≤L.length := by
      rw [←card]
      exact (Finset.card_le_card incl).trans (List.toFinset_card_le _)
    rw [eq] at length ⊢
    rw [possible,ite_eq_left length]
    apply across_true
    let next := F.erase a
    have nextCard : next.card=k := by rw [Finset.card_erase_of_mem hit,card];rfl
    have ready : possible rule k (tail.filter (rule a))=true := by
      apply ih _ _ ?_ ?_ nextCard
      · intro x hx
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
        exact List.mem_filter.mpr ⟨after x mem ne,pair a hit x mem ne.symm⟩
      intro x hx y hy ne
      exact pair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) ne
    exact ready

end Erdos556External.Odd22TileChoose
