module
import all Odd35LocalRoute
import all Odd32FanBlockBudget

namespace Erdos556External.Odd29ContactBlocks
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

abbrev Label (w : Nat) := Fin 4 × Fin w
abbrev Conflict := Fin 4 → Fin 4 → Nat → Bool

def near {w : Nat} (conflict : Conflict) (a b : Label w) : Bool :=
  if a.2.val<b.2.val then !(conflict a.1 b.1 (b.2.val-a.2.val))
  else if b.2.val<a.2.val then !(conflict b.1 a.1 (a.2.val-b.2.val)) else true

def labels (w : Nat) : List (Label w) :=
  (List.finRange 4).flatMap (fun a=>(List.finRange w).map (fun j=>(a,j)))

def canChoose {w : Nat} (conflict : Conflict) : Nat → List (Label w) → Bool
  | 0,_ => true
  | k+1,L => L.any (fun a=>canChoose conflict k (L.filter (fun b=>decide (a≠b) && near conflict a b)))

private theorem choose_of_list {w : Nat} (rule : Conflict) (D L : List (Label w))
    (subset : ∀ a∈D,a∈L) (all : D.Pairwise (fun a b=>a≠b ∧ near rule a b=true)) :
    canChoose rule D.length L=true := by
  induction D generalizing L with
  | nil => rfl
  | cons a rest ih =>
    unfold List.length canChoose
    apply List.any_eq_true.mpr
    refine ⟨a,subset a (by simp),?_⟩
    have pair := List.pairwise_cons.mp all
    apply ih _ ?_ pair.2
    intro b hb
    exact List.mem_filter.mpr ⟨subset b (by simp [hb]),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (pair.1 b hb).1,(pair.1 b hb).2⟩⟩

theorem card_bound {w quota : Nat} (rule : Conflict)
    (certified : canChoose rule (quota+1) (labels w)=false)
    (D : Finset (Label w)) (pair : ∀ a∈D,∀ b∈D,a≠b → near rule a b=true) : D.card≤quota := by
  classical
  by_contra! extra
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=quota+1) (s:=D) (by omega)
  have all : F.toList.Pairwise (fun a b=>a≠b ∧ near rule a b=true) :=
    (List.nodup_iff_pairwise_ne.mp F.nodup_toList).imp_of_mem
      (fun ha hb ne=>⟨ne,pair _ (sub (Finset.mem_toList.mp ha)) _ (sub (Finset.mem_toList.mp hb)) ne⟩)
  have covers (a : Label w) : a∈labels w := by
    apply List.mem_flatMap.mpr
    exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
  have yes := choose_of_list rule F.toList (labels w) (fun a _=>covers a) all
  rw [Finset.length_toList,count,certified] at yes
  contradiction

theorem window_bound {V : Type u} {p width quota : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4→V) (rule : Conflict)
    (certified : canChoose rule (quota+1) (labels width)=false)
    (blocked : ∀ a b (i j : Fin (p+1)),i.val<j.val → j.val-i.val<width →
      rule a b (j.val-i.val)=true → ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j)))
    (start : Nat) :
    ((Finset.univ : Finset (Fin 4×Fin (p+1))).filter
      (fun u=>start≤u.2.val ∧ u.2.val<start+width ∧ G.Adj (W u.1) (P.vertex u.2))).card≤quota := by
  classical
  let D := (Finset.univ : Finset (Fin 4×Fin (p+1))).filter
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
end Erdos556External.Odd29ContactBlocks
