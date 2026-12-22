module
import Mathlib.Data.Finset.Card

/-! Christian Hissibini, private. Check a cover by incompatible
chord classes, with an optional split on the presence of a chord. -/
namespace Erdos556External.C13ChordCover

set_option autoImplicit false

inductive Certificate (α : Type) where
  | cover (groups : List (List α))
  | split (pivot : α) (present absent : Certificate α)

def checked {α : Type} [DecidableEq α] (conflict : α→α→Bool) (pool : List α)
    (budget : Nat) : Certificate α→Bool
  | .cover groups =>
    decide (groups.length≤budget) &&
      pool.all (fun v=>groups.any (fun group=>decide (v∈group))) &&
      groups.all (fun group=>group.all (fun u=>group.all (fun v=>decide (u=v) || conflict u v)))
  | .split pivot yes no =>
    decide (pivot∈pool) && decide (0<budget) &&
      checked conflict (pool.filter (fun v=>v≠pivot ∧ ¬conflict pivot v)) (budget-1) yes &&
      checked conflict (pool.filter (fun v=>v≠pivot)) budget no

private def grouped {α : Type} [DecidableEq α] : List (List α)→Finset α
  | [] => ∅
  | A::rest => A.toFinset∪grouped rest

private theorem member_grouped {α : Type} [DecidableEq α] (v : α) (groups : List (List α)) :
    v∈grouped groups ↔ ∃ A∈groups,v∈A := by
  induction groups with
  | nil => simp [grouped]
  | cons head tail ih =>
    rw [grouped,Finset.mem_union,ih,List.mem_toFinset]
    constructor
    · rintro (h|⟨A,inA,mem⟩)
      · exact ⟨head,List.mem_cons_self ..,h⟩
      exact ⟨A,List.mem_cons_of_mem _ inA,mem⟩
    rintro ⟨A,h,vA⟩
    rcases List.mem_cons.mp h with same|later
    · exact Or.inl (same ▸ vA)
    exact Or.inr ⟨A,later,vA⟩

private theorem covering {α : Type} [DecidableEq α] (conflict : α→α→Bool)
    (groups : List (List α)) (S : Finset α)
    (independent : ∀ u∈S,∀ v∈S,conflict u v=false)
    (forms : ∀ A∈groups,∀ u∈A,∀ v∈A,u=v ∨ conflict u v) :
    (S∩grouped groups).card≤groups.length := by
  induction groups with
  | nil => simp [grouped]
  | cons A rest ih =>
    have one : (S∩A.toFinset).card≤1 := by
      by_contra! more
      obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp more
      obtain ⟨uS,uA⟩ := Finset.mem_inter.mp hu
      obtain ⟨vS,vA⟩ := Finset.mem_inter.mp hv
      have edge := (forms A (List.mem_cons_self ..) u (List.mem_toFinset.mp uA)
        v (List.mem_toFinset.mp vA)).resolve_left ne
      exact Bool.false_ne_true ((independent u uS v vS).symm.trans edge)
    have later := ih (fun B mem=>forms B (List.mem_cons_of_mem A mem))
    rw [grouped,Finset.inter_union_distrib_left]
    have union := Finset.card_union_le (S∩A.toFinset) (S∩grouped rest)
    change _≤rest.length+1
    omega

theorem sound {α : Type} [DecidableEq α] (conflict : α→α→Bool)
    (cert : Certificate α) (pool : List α) (budget : Nat) (S : Finset α)
    (test : checked conflict pool budget cert)
    (within : ∀ v∈S,v∈pool)
    (independent : ∀ u∈S,∀ v∈S,conflict u v=false) : S.card≤budget := by
  induction cert generalizing pool budget S with
  | cover groups =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,Bool.or_eq_true]
      at test
    obtain ⟨⟨budgeted,form⟩,cliques⟩ := test
    have included : S⊆grouped groups := fun v hv=>(member_grouped v groups).mpr (form v (within v hv))
    have amount := covering conflict groups S independent cliques
    rw [Finset.inter_eq_left.mpr included] at amount
    exact amount.trans budgeted
  | split pivot yes no ifYes ifNo =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨_,positive⟩,tYes⟩,tNo⟩ := test
    by_cases picked : pivot∈S
    · have sub (v : α) (hv : v∈S.erase pivot) :
          v∈pool.filter (fun v=>v≠pivot ∧ ¬conflict pivot v) := by
        obtain ⟨ne,fromS⟩ := Finset.mem_erase.mp hv
        exact List.mem_filter.mpr ⟨within v fromS,by
          simp [ne,independent pivot picked v fromS]⟩
      have remain := ifYes _ _ _ tYes sub (fun u hu v hv=>independent u
        (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      rw [Finset.card_erase_of_mem picked] at remain
      have haveOne := Finset.card_pos.mpr (show S.Nonempty from ⟨pivot,picked⟩)
      omega
    exact ifNo _ _ S tNo (fun v hv=>List.mem_filter.mpr ⟨within v hv,by
      simpa using (show v≠pivot from fun eq=>picked (eq ▸ hv))⟩) independent

#print axioms sound
end Erdos556External.C13ChordCover
