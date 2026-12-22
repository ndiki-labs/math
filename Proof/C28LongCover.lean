module
import all C28LongRuleMono

namespace Erdos556External.C28LongCover
open C28LongRuleData
open scoped BigOperators
set_option autoImplicit false

def covered {q : Nat} (R : Rule q) (a b : Fin (q+1)) : Prop :=
  (a,b)∈R.blocked.map Blocked.edge ∨ ∃ i : Fin R.clusters.length,(a,b)∈R.group i

instance {q : Nat} (R : Rule q) (a b : Fin (q+1)) : Decidable (covered R a b) := by
  unfold covered
  infer_instance

def smallCover {q : Nat} (R : Rule q) : Prop :=
  (R.base=1 ∧ ∀ a∈R.rows,∀ b∈R.rows,a<b → covered R a b) ∨
  (R.base=2 ∧ ∀ a∈R.rows,∀ b∈R.rows,∀ c∈R.rows,a<b → b<c →
    covered R a b ∨ covered R a c ∨ covered R b c)

def check {q : Nat} (R : Rule q) : Bool :=
  if R.base=1 then
    (List.finRange (q+1)).all fun a=>(List.finRange (q+1)).all fun b=>
      if a∈R.rows ∧ b∈R.rows ∧ a<b then decide (covered R a b) else true
  else if R.base=2 then
    (List.finRange (q+1)).all fun a=>(List.finRange (q+1)).all fun b=>(List.finRange (q+1)).all fun c=>
      if a∈R.rows ∧ b∈R.rows ∧ c∈R.rows ∧ a<b ∧ b<c then
        decide (covered R a b ∨ covered R a c ∨ covered R b c) else true
  else false

theorem check_sound {q : Nat} (R : Rule q) (h : check R=true) : smallCover R := by
  by_cases first : R.base=1
  · apply Or.inl
    refine ⟨first,?_⟩
    intro a ha b hb before
    simp only [check,ite_eq_left first] at h
    have row := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange _)) b (List.mem_finRange _)
    simpa only [ite_eq_left (show a∈R.rows ∧ b∈R.rows ∧ a<b from ⟨ha,hb,before⟩),
      decide_eq_true_eq] using row
  by_cases second : R.base=2
  · apply Or.inr
    refine ⟨second,?_⟩
    intro a ha b hb c hc before after
    simp only [check,ite_eq_right first,ite_eq_left second] at h
    have pair := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange _)) b (List.mem_finRange _)
    have row := List.all_eq_true.mp pair c (List.mem_finRange _)
    simpa only [ite_eq_left (show a∈R.rows ∧ b∈R.rows ∧ c∈R.rows ∧ a<b ∧ b<c from ⟨ha,hb,hc,before,after⟩),
      decide_eq_true_eq] using row
  simp only [check,ite_eq_right first,ite_eq_right second,Bool.false_eq_true] at h

private theorem rows_two {q : Nat} (S : Finset (Fin (q+1))) (large : 1<S.card) :
    ∃ a∈S,∃ b∈S,a<b := by
  obtain ⟨f⟩ : Nonempty (Fin 2 ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_fin] using (show 2≤S.card by omega))
  have differ : (f 0).val≠(f 1).val := fun eq=>by
    have impossible := f.injective (Subtype.ext eq)
    exact (by decide : (0:Fin 2)≠1) impossible
  rcases lt_or_gt_of_ne differ with earlier|later
  · exact ⟨_,(f 0).property,_,(f 1).property,earlier⟩
  exact ⟨_,(f 1).property,_,(f 0).property,later⟩

private theorem rows_three {q : Nat} (S : Finset (Fin (q+1))) (large : 2<S.card) :
    ∃ a∈S,∃ b∈S,∃ c∈S,a<b ∧ b<c := by
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_fin] using (show 3≤S.card by omega))
  have differ (i j : Fin 3) (ne : i≠j) : (f i).val≠(f j).val :=
    fun eq=>ne (f.injective (Subtype.ext eq))
  rcases lt_or_gt_of_ne (differ 0 1 (by decide)) with ab|ba
  · rcases lt_or_gt_of_ne (differ 1 2 (by decide)) with bc|cb
    · exact ⟨_,(f 0).property,_,(f 1).property,_,(f 2).property,ab,bc⟩
    rcases lt_or_gt_of_ne (differ 0 2 (by decide)) with ac|ca
    · exact ⟨_,(f 0).property,_,(f 2).property,_,(f 1).property,ac,cb⟩
    exact ⟨_,(f 2).property,_,(f 0).property,_,(f 1).property,ca,ab⟩
  rcases lt_or_gt_of_ne (differ 0 2 (by decide)) with ac|ca
  · exact ⟨_,(f 1).property,_,(f 0).property,_,(f 2).property,ba,ac⟩
  rcases lt_or_gt_of_ne (differ 1 2 (by decide)) with bc|cb
  · exact ⟨_,(f 1).property,_,(f 2).property,_,(f 0).property,bc,ca⟩
  exact ⟨_,(f 2).property,_,(f 1).property,_,(f 0).property,cb,ba⟩

private def load {q : Nat} (R : Rule q) (S : Finset (Fin (q+1))) : Nat :=
  ∑ i : Fin R.clusters.length,((R.group i).filter (fun e=>e.1∈S ∧ e.2∈S)).card

private theorem load_decrease {q : Nat} {R : Rule q} {S : Finset (Fin (q+1))}
    {a b : Fin (q+1)} (ha : a∈S) (hb : b∈S) {i : Fin R.clusters.length}
    (edge : (a,b)∈R.group i) : load R (S.erase a)+1≤load R S := by
  let paid (S' : Finset (Fin (q+1))) (j : Fin R.clusters.length) :=
    (R.group j).filter (fun e=>e.1∈S' ∧ e.2∈S')
  have sub (j : Fin R.clusters.length) : paid (S.erase a) j⊆paid S j := by
    intro e h
    obtain ⟨group,first,last⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨group,Finset.mem_of_mem_erase first,Finset.mem_of_mem_erase last⟩
  have smaller : paid (S.erase a) i ⊂ paid S i := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub i,fun eq=>?_⟩
    have h : (a,b)∈paid S i := Finset.mem_filter.mpr ⟨edge,ha,hb⟩
    have missing := (Finset.mem_filter.mp (eq.symm ▸ h)).2.1
    exact Finset.notMem_erase _ _ missing
  have all : ∀ j : Fin R.clusters.length,(paid (S.erase a) j).card+(if j=i then 1 else 0)≤(paid S j).card := by
    intro j
    by_cases same : j=i
    · subst j
      simpa only [ite_true] using Nat.succ_le_of_lt (Finset.card_lt_card smaller)
    simp only [ite_eq_right same,Nat.add_zero]
    exact Finset.card_le_card (sub j)
  have full := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin R.clusters.length)))=>all j)
  simpa [load,paid,Finset.sum_add_distrib] using full

private theorem counts {q : Nat} (R : Rule q) (cover : smallCover R)
    (S : Finset (Fin (q+1))) (subset : S⊆R.rows)
    (absent : ∀ e∈R.blocked,¬(e.edge.1∈S ∧ e.edge.2∈S)) :
    S.card≤R.base+load R S := by
  have recursive (n : Nat) (T : Finset (Fin (q+1))) (size : T.card=n) (sub : T⊆S) :
      T.card≤R.base+load R T := by
    induction n using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      by_cases fits : T.card≤R.base
      · omega
      have pair (a b : Fin (q+1)) (ha : a∈T) (hb : b∈T) (hit : covered R a b) :
          ∃ i : Fin R.clusters.length,(a,b)∈R.group i := by
        rcases hit with hit|valid
        · obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
          exact False.elim (absent e he (by rw [eq];exact ⟨sub ha,sub hb⟩))
        exact valid
      obtain ⟨a,ha,b,hb,i,edge⟩ :
          ∃ a∈T,∃ b∈T,∃ i : Fin R.clusters.length,(a,b)∈R.group i := by
        rcases cover with ⟨base,check⟩|⟨base,check⟩
        · obtain ⟨a,ha,b,hb,ab⟩ := rows_two T (by omega)
          obtain ⟨i,e⟩ := pair a b ha hb (check a (subset (sub ha)) b (subset (sub hb)) ab)
          exact ⟨a,ha,b,hb,i,e⟩
        obtain ⟨a,ha,b,hb,c,hc,ab,bc⟩ := rows_three T (by omega)
        rcases check a (subset (sub ha)) b (subset (sub hb)) c (subset (sub hc)) ab bc with first|middle|last
        · obtain ⟨i,e⟩ := pair a b ha hb first
          exact ⟨a,ha,b,hb,i,e⟩
        · obtain ⟨i,e⟩ := pair a c ha hc middle
          exact ⟨a,ha,c,hc,i,e⟩
        obtain ⟨i,e⟩ := pair b c hb hc last
        exact ⟨b,hb,c,hc,i,e⟩
      have grows := load_decrease ha hb edge
      have shorter : (T.erase a).card<n := by rw [Finset.card_erase_of_mem ha,←size];omega
      have bound := ih _ shorter (T.erase a) rfl (fun _ hx=>sub (Finset.mem_of_mem_erase hx))
      rw [Finset.card_erase_of_mem ha] at bound
      omega
  exact recursive S.card S rfl (fun _ h=>h)

def shape {q : Nat} (R : Rule q) (present : C28LongChordRoute.Chords q) : Bool :=
  R.validOrder present && R.blocked.all (Blocked.valid present) &&
    R.clusters.all (Cluster.valid present)

theorem complete {q : Nat} (R : Rule q) (present : C28LongChordRoute.Chords q)
    (witnesses : shape R present=true) (cover : smallCover R) : R.valid present=true := by
  simp only [shape,Bool.and_eq_true,and_assoc] at witnesses
  simp only [Rule.valid,Bool.and_eq_true,and_assoc]
  refine ⟨witnesses.1,witnesses.2.1,witnesses.2.2,decide_eq_true ?_⟩
  intro S hs
  unfold Rule.acceptsPattern
  split_ifs with valid
  · apply decide_eq_true
    exact counts R cover S (Finset.mem_powerset.mp hs)
      (fun e he=>of_decide_eq_true (List.all_eq_true.mp valid e he))
  rfl

#print axioms complete
end Erdos556External.C28LongCover
