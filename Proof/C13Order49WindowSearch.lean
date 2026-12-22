module
import all C13Order49AnchorWindows
import Mathlib.Data.List.Sublists

/-! Christian Hissibini, private. Weight the actual attachment lists
in fixed groups of path positions. A branch can be dropped only when
its remaining domains cannot meet the required weight. -/
namespace Erdos556External.C13Order49WindowSearch

set_option autoImplicit false
set_option maxRecDepth 16384

abbrev Signature (t : Nat) := List (Fin t)
abbrev Domains (t : Nat) := List (Nat × List (Signature t))

private def weightBound {t : Nat} (S : List (Signature t)) : Nat :=
  (S.map List.length).foldl max 0

private theorem weight_mono (xs : List Nat) (a : Nat) : a≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons p rest ih => exact (Nat.le_max_left a p).trans (ih _)

private theorem weight_mem (xs : List Nat) (a b : Nat) (here : b∈xs) : b≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at here
  | cons p rest ih =>
    rcases List.mem_cons.mp here with same|there
    · subst b
      exact (Nat.le_max_right a p).trans (weight_mono rest _)
    exact ih _ there

private theorem signature_weight {t : Nat} (S : List (Signature t)) (w : Signature t) (here : w∈S) :
    w.length≤weightBound S := weight_mem _ _ _ (List.mem_map.mpr ⟨w,here,rfl⟩)

private theorem fold_bound (xs : List Nat) (a b : Nat)
    (seed : a≤b) (each : ∀ x∈xs,x≤b) : xs.foldl max a≤b := by
  induction xs generalizing a with
  | nil => exact seed
  | cons x rest ih =>
    exact ih _ (max_le seed (each x (List.mem_cons_self ..)))
      (fun y hy=>each y (List.mem_cons_of_mem _ hy))

private theorem filter_bound {t : Nat} (S : List (Signature t)) (f : Signature t→Bool) :
    weightBound (S.filter f)≤weightBound S := by
  apply fold_bound _ 0 _ (Nat.zero_le _)
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact signature_weight S w (List.mem_filter.mp hw).1

private def ceiling {t : Nat} (D : Domains t) : Nat := (D.map (fun d=>weightBound d.2)).sum

private def prune {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (pos : Nat) (first : Signature t) (D : Domains t) : Domains t :=
  D.map (fun row=>(row.1,row.2.filter (compatible (row.1-pos) first)))

def admitted {t : Nat} (compatible : Nat→Signature t→Signature t→Bool) :
    Domains t→List (Signature t)→Prop
  | [],[] => True
  | (pos,S)::rest,s::ss => s∈S ∧ admitted compatible (prune compatible pos s rest) ss
  | _,_ => False
termination_by D _ => D.length
decreasing_by simp_wf; simp [prune]

private theorem ceiling_prune {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (pos : Nat) (h : Signature t) (D : Domains t) :
    ceiling (prune compatible pos h D)≤ceiling D := by
  induction D with
  | nil => rfl
  | cons entry rest ih =>
    change weightBound (entry.2.filter (compatible (entry.1-pos) h))+ceiling (prune compatible pos h rest)≤
      weightBound entry.2+ceiling rest
    exact Nat.add_le_add (filter_bound _ _) ih

private def searchAux {t : Nat} (compatible : Nat→Signature t→Signature t→Bool) :
    Nat→Domains t→Nat→Bool
  | _,[],need => need==0
  | 0,_::_,_ => false
  | more+1,(pos,S)::rest,need =>
      let ceilingRest := ceiling rest
      if weightBound S+ceilingRest<need then false else
        S.any (fun s=>if s.length+ceilingRest<need then false else
          searchAux compatible more (prune compatible pos s rest) (need-s.length))

def search {t : Nat} (compatible : Nat→Signature t→Signature t→Bool) (D : Domains t) (need : Nat) : Bool :=
  searchAux compatible D.length D need

private theorem weight_fits {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (D : Domains t) (chosen : List (Signature t)) (permit : admitted compatible D chosen) :
    (chosen.map List.length).sum≤ceiling D := by
  cases D with
  | nil => cases chosen <;> simp_all [admitted,ceiling]
  | cons row rest =>
    rcases row with ⟨pos,S⟩
    cases chosen with
    | nil => simp [admitted] at permit
    | cons h tail =>
      rw [admitted] at permit
      have cap := signature_weight S h permit.1
      have restCap := weight_fits compatible _ _ permit.2
      have hcap := restCap.trans (ceiling_prune compatible pos h rest)
      change h.length+(tail.map List.length).sum≤weightBound S+ceiling rest
      exact Nat.add_le_add cap hcap
termination_by D.length
decreasing_by simp_wf; simp_all [prune]

private theorem adequate_within {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (fuel : Nat) (D : Domains t) (chosen : List (Signature t)) (permit : admitted compatible D chosen)
    (size : D.length≤fuel) (need : Nat) (paid : need≤(chosen.map List.length).sum) :
    searchAux compatible fuel D need=true := by
  induction fuel generalizing D chosen need with
  | zero =>
    have nil : D=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    subst D
    cases chosen with
    | nil =>
      have zero := Nat.eq_zero_of_le_zero paid
      simp [searchAux,zero]
    | cons s tail => simp [admitted] at permit
  | succ fuel ih =>
    cases D with
    | nil =>
      cases chosen with
      | nil =>
        have zero := Nat.eq_zero_of_le_zero paid
        simp [searchAux,zero]
      | cons s tail => simp [admitted] at permit
    | cons row rest =>
      rcases row with ⟨pos,S⟩
      cases chosen with
      | nil => simp [admitted] at permit
      | cons s ss =>
        have bound := weight_fits compatible ((pos,S)::rest) (s::ss) permit
        change _≤weightBound S+ceiling rest at bound
        simp only [admitted] at permit
        rw [searchAux,ite_eq_right (Nat.not_lt_of_ge (paid.trans bound))]
        apply List.any_eq_true.mpr
        have tail := (weight_fits compatible _ _ permit.2).trans (ceiling_prune compatible pos s rest)
        have enough : need≤s.length+ceiling rest := by
          change need≤s.length+(ss.map List.length).sum at paid
          omega
        refine ⟨s,permit.1,?_⟩
        rw [ite_eq_right (Nat.not_lt_of_ge enough)]
        have room : (prune compatible pos s rest).length≤fuel := by
          simpa only [prune,List.length_map,List.length_cons,Nat.succ_le_succ_iff] using size
        have down : need≤s.length+(ss.map List.length).sum := paid
        exact ih _ _ permit.2 room _ (by omega)

theorem adequate {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (D : Domains t) (chosen : List (Signature t)) (permit : admitted compatible D chosen)
    (need : Nat) (paid : need≤(chosen.map List.length).sum) : search compatible D need=true :=
  adequate_within compatible D.length D chosen permit (Nat.le_refl _) need paid

private theorem admits_bounded {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (label : Nat→Signature t) (count : Nat) (D : Domains t)
    (size : D.length≤count)
    (ordered : D.Pairwise (fun a b=>a.1<b.1))
    (membership : ∀ a∈D,label a.1∈a.2)
    (consistent : ∀ a∈D,∀ b∈D,a.1<b.1→compatible (b.1-a.1) (label a.1) (label b.1)=true) :
    admitted compatible D (D.map (fun a=>label a.1)) := by
  induction count generalizing D with
  | zero =>
    have nil : D=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    subst D
    simp [admitted]
  | succ count ih =>
    cases D with
    | nil => simp [admitted]
    | cons a rest =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
      rw [List.map_cons,admitted]
      refine ⟨membership a (List.mem_cons_self ..),?_⟩
      let pruned := prune compatible a.1 (label a.1) rest
      have mapping : pruned.map (fun a=>label a.1)=rest.map (fun a=>label a.1) := by
        simp [pruned,prune,List.map_map,Function.comp_def]
      change admitted compatible pruned (rest.map (fun a=>label a.1))
      rw [←mapping]
      apply ih pruned
      · simpa [pruned,prune] using size
      · simpa only [pruned,prune,List.pairwise_map] using tail
      · intro b hb
        obtain ⟨old,inOld,eq⟩ := List.mem_map.mp hb
        subst b
        have oldMem := List.mem_cons_of_mem a inOld
        exact List.mem_filter.mpr ⟨membership old oldMem,consistent a (List.mem_cons_self ..) old oldMem (first old inOld)⟩
      intro b hb c hc ordered
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
      obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hc
      exact consistent B (List.mem_cons_of_mem _ hB) C (List.mem_cons_of_mem _ hC) ordered

theorem admits_labels {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (label : Nat→Signature t) (D : Domains t)
    (ordered : D.Pairwise (fun a b=>a.1<b.1))
    (membership : ∀ a∈D,label a.1∈a.2)
    (consistent : ∀ a∈D,∀ b∈D,a.1<b.1→compatible (b.1-a.1) (label a.1) (label b.1)=true) :
    admitted compatible D (D.map (fun a=>label a.1)) :=
  admits_bounded compatible label D.length D (Nat.le_refl _) ordered membership consistent

theorem bound {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (D : Domains t) (chosen : List (Signature t)) (permit : admitted compatible D chosen) (cap : Nat)
    (closed : search compatible D (cap+1)=false) : (chosen.map List.length).sum≤cap := by
  by_contra! yes
  have detection := adequate compatible D chosen permit (cap+1) (by omega)
  rw [closed] at detection
  contradiction

theorem cover_first {t : Nat} (compatible : Nat→Signature t→Signature t→Bool)
    (pos : Nat) (S : List (Signature t)) (rest : Domains t) (need : Nat)
    (parts : List (List (Signature t)))
    (covered : ∀ s∈S,∃ B∈parts,s∈B)
    (closed : ∀ B∈parts,search compatible ((pos,B)::rest) need=false) :
    search compatible ((pos,S)::rest) need=false := by
  apply Bool.eq_false_of_ne_true
  intro full
  by_cases discard : weightBound S+ceiling rest<need
  · simp only [search,List.length_cons,searchAux,ite_eq_left discard] at full
    contradiction
  have first : S.any (fun s=>if s.length+ceiling rest<need then false else
      searchAux compatible rest.length (prune compatible pos s rest) (need-s.length))=true := by
    simpa only [search,List.length_cons,searchAux,ite_eq_right discard] using full
  obtain ⟨s,hs,can⟩ := List.any_eq_true.mp first
  obtain ⟨B,hB,mem⟩ := covered s hs
  have space : need≤s.length+ceiling rest := by
    by_contra! no
    rw [ite_eq_left no] at can
    contradiction
  have ceil : need≤weightBound B+ceiling rest :=
    space.trans (Nat.add_le_add_right (signature_weight B s mem) _)
  have chosen : B.any (fun s=>if s.length+ceiling rest<need then false else
      searchAux compatible rest.length (prune compatible pos s rest) (need-s.length))=true :=
    List.any_eq_true.mpr ⟨s,mem,can⟩
  have openBranch : search compatible ((pos,B)::rest) need=true := by
    simpa only [search,List.length_cons,searchAux,ite_eq_right (Nat.not_lt_of_ge ceil)] using chosen
  rw [closed B hB] at openBranch
  contradiction

#print axioms cover_first
#print axioms bound
#print axioms admits_labels
#print axioms adequate
end Erdos556External.C13Order49WindowSearch
