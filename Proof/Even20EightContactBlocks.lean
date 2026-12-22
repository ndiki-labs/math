module
import all Odd35LocalRoute
import all Odd32FanBlockBudget

namespace Erdos556External.Even20EightContactBlocks
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

abbrev Label (w : Nat) := Fin 8 × Fin w
abbrev Conflict := Fin 8 → Fin 8 → Nat → Bool

def near {w : Nat} (conflict : Conflict) (a b : Label w) : Bool :=
  if a.2.val<b.2.val then !(conflict a.1 b.1 (b.2.val-a.2.val))
  else if b.2.val<a.2.val then !(conflict b.1 a.1 (a.2.val-b.2.val)) else true

def labels (w : Nat) : List (Label w) :=
  (List.finRange 8).flatMap (fun a=>(List.finRange w).map (fun j=>(a,j)))

private def search {w : Nat} (conflict : Conflict) : Nat → Nat → List (Label w) → Bool
  | _,0,_ => true
  | 0,_+1,_ => false
  | _+1,_+1,[] => false
  | fuel+1,k+1,a::rest =>
      if rest.length<k then false
      else search conflict fuel k (rest.filter (fun b=>decide (a≠b) && near conflict a b)) ||
        search conflict fuel (k+1) rest

def canChoose {w : Nat} (conflict : Conflict) (count : Nat) (available : List (Label w)) : Bool :=
  search conflict available.length count available

private theorem search_of_finset {w : Nat} (rule : Conflict) (fuel : Nat)
    (D : Finset (Label w)) (L : List (Label w))
    (room : L.length≤fuel) (subset : ∀ a∈D,a∈L)
    (pair : ∀ a∈D,∀ b∈D,a≠b → near rule a b=true) :
    search rule fuel D.card L=true := by
  classical
  induction fuel generalizing D L with
  | zero =>
    have none : L=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)
    have empty : D.card=0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun a ha=>
      List.not_mem_nil (none ▸ subset a ha)))
    rw [empty]
    rfl
  | succ f ih =>
    by_cases empty : D.card=0
    · rw [empty]
      rfl
    cases L with
    | nil =>
      obtain ⟨a,member⟩ := Finset.card_pos.mp (by omega : 0<D.card)
      exact (List.not_mem_nil (subset a member)).elim
    | cons a rest =>
      have old : D.card≤(a::rest).length :=
        (Finset.card_le_card (show D⊆(a::rest).toFinset from fun b hb=>List.mem_toFinset.mpr (subset b hb))).trans
          (List.toFinset_card_le _)
      obtain ⟨k,same⟩ : ∃ k,D.card=k+1 := ⟨D.card-1,by omega⟩
      rw [same,search]
      have enough : ¬rest.length<k := by simp at old;omega
      rw [if_neg enough]
      apply Bool.or_eq_true_iff.mpr
      by_cases picked : a∈D
      · left
        let R := rest.filter (fun b=>decide (a≠b) && near rule a b)
        have filtered : R.length≤f := (List.length_filter_le _ _).trans (by simpa using room)
        have count : (D.erase a).card=k := by rw [Finset.card_erase_of_mem picked,same];omega
        have sub (b : Label w) (member : b∈D.erase a) : b∈R := by
          obtain ⟨ne,hb⟩ := Finset.mem_erase.mp member
          have earlier : b∈rest := (List.mem_cons.mp (subset b hb)).resolve_left ne
          exact List.mem_filter.mpr ⟨earlier,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ne.symm,pair a picked b hb ne.symm⟩⟩
        have good := ih (D.erase a) R filtered sub
          (fun a ha b hb ne=>pair a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) ne)
        rwa [count] at good
      right
      have sub (b : Label w) (member : b∈D) : b∈rest :=
        (List.mem_cons.mp (subset b member)).resolve_left (fun same=>picked (same ▸ member))
      have good := ih D rest (by simpa using room) sub pair
      rwa [same] at good

theorem card_bound {w quota : Nat} (rule : Conflict)
    (certified : canChoose rule (quota+1) (labels w)=false)
    (D : Finset (Label w)) (pair : ∀ a∈D,∀ b∈D,a≠b → near rule a b=true) : D.card≤quota := by
  classical
  by_contra! extra
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=quota+1) (s:=D) (by omega)
  have covers (a : Label w) (_ : a∈F) : a∈labels w := by
    apply List.mem_flatMap.mpr
    exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
  have yes := search_of_finset rule (labels w).length F (labels w) (le_refl _) covers
    (fun a ha b hb ne=>pair a (sub ha) b (sub hb) ne)
  change canChoose rule F.card (labels w)=true at yes
  rw [count,certified] at yes
  contradiction

theorem window_bound {V : Type u} {p width quota : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 8→V) (rule : Conflict)
    (certified : canChoose rule (quota+1) (labels width)=false)
    (blocked : ∀ a b (i j : Fin (p+1)),i.val<j.val → j.val-i.val<width →
      rule a b (j.val-i.val)=true → ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j)))
    (start : Nat) :
    ((Finset.univ : Finset (Fin 8×Fin (p+1))).filter
      (fun u=>start≤u.2.val ∧ u.2.val<start+width ∧ G.Adj (W u.1) (P.vertex u.2))).card≤quota := by
  classical
  let D := (Finset.univ : Finset (Fin 8×Fin (p+1))).filter
    (fun u=>start≤u.2.val ∧ u.2.val<start+width ∧ G.Adj (W u.1) (P.vertex u.2))
  let map (u : {u // u∈D}) : Label width :=
    ⟨u.val.1,⟨u.val.2.val-start,by
      have ready := (Finset.mem_filter.mp u.property).2
      omega⟩⟩
  have once : Function.Injective map := by
    intro u v equal
    have first := congrArg Prod.fst equal
    have second := congrArg (fun w : Label width=>w.2.val) equal
    have uu := (Finset.mem_filter.mp u.property).2
    have vv := (Finset.mem_filter.mp v.property).2
    change u.val.2.val-start=v.val.2.val-start at second
    exact Subtype.ext (Prod.ext first (Fin.ext (by omega)))
  let footprint := Finset.univ.map ⟨map,once⟩
  have noConflict (u v : {u // u∈D}) : near rule (map u) (map v)=true := by
    have uu := (Finset.mem_filter.mp u.property).2
    have vv := (Finset.mem_filter.mp v.property).2
    unfold near
    split
    · rename_i early
      change u.val.2.val-start<v.val.2.val-start at early
      have none : ¬rule u.val.1 v.val.1
          (v.val.2.val-start-(u.val.2.val-start))=true := by
        intro yes
        have gap : v.val.2.val-start-(u.val.2.val-start)=v.val.2.val-u.val.2.val := by omega
        exact blocked u.val.1 v.val.1 u.val.2 v.val.2 (by omega) (by omega) (by simpa only [gap] using yes)
          ⟨uu.2.2,vv.2.2⟩
      simp [map,Bool.eq_false_of_not_eq_true none]
    split
    · rename_i early
      change v.val.2.val-start<u.val.2.val-start at early
      have none : ¬rule v.val.1 u.val.1
          (u.val.2.val-start-(v.val.2.val-start))=true := by
        intro yes
        have gap : u.val.2.val-start-(v.val.2.val-start)=u.val.2.val-v.val.2.val := by omega
        exact blocked v.val.1 u.val.1 v.val.2 u.val.2 (by omega) (by omega) (by simpa only [gap] using yes)
          ⟨vv.2.2,uu.2.2⟩
      simp [map,Bool.eq_false_of_not_eq_true none]
    rfl
  have result := card_bound rule certified footprint (fun a ha b hb _=>by
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hb
    exact noConflict u v)
  simpa [footprint,D] using result

#print axioms window_bound
end Erdos556External.Even20EightContactBlocks
