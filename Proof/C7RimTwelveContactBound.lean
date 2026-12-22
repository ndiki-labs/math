module
import all C7RimTwelveContactCheck

/-! All contact sets at the twelve-rim with the fixed chord {0,2}.
The outside vertex is genuine and occurs in the checked cycle witnesses. -/
namespace Erdos556External.C7RimTwelveContactBound

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7HamiltonianSmallTables
open C7RimTwelveBasic C7RimTwelveContactData C7RimTwelveContactCheck
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

variable (G : Graph 13) (ham : ∀ i,(core G).Adj i (cycleStep i 1))
  (anchor : (core G).Adj 0 2) (absent : ¬ContainsExact G 7)

include absent in
private theorem core_absent : ¬ContainsExact (core G) 7 :=
  fun h=>absent (exact_cycle_of_induced G Fin.castSucc (Fin.castSucc_injective 12) h)

include ham anchor in
private theorem base_edges : ∀ e∈base ordinary,EdgePresent (core G) e := by
  intro e he
  rcases List.mem_append.mp he with r|last
  · exact rim_present (core G) ham e r
  have same : e=(0,2) := by
    change e∈([(0,2)] : List (Edge 12)) at last
    simpa only [List.mem_singleton] using last
  exact same.symm ▸ anchor

include ham anchor absent in
private theorem no_witness (X : List (Fin 12)) (contains : ∀ a∈X,a∈contacts G)
    {p : ContactProof} (verified : valid p) (used : use X p=true)
    (actual : ∀ e∈p.chords,EdgePresent (core G) e) : False := by
  classical
  apply absent (realise G verified ?_)
  intro e he
  rcases List.mem_cons.mp he with rfl|rest
  · exact anchor
  rw [List.mem_append,List.mem_append] at rest
  rcases rest with (inRim|contact)|chord
  · exact rim_edges G ham e inRim
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp contact
    have approved : a∈X := of_decide_eq_true (List.all_eq_true.mp used a ha)
    exact (Finset.mem_filter.mp (contains a approved)).2
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp chord
  exact actual x hx

include ham anchor absent in
private theorem no_blocked (X : List (Fin 12)) (contains : ∀ a∈X,a∈contacts G)
    (e : Edge 12) (he : e∈blocked X) (actual : EdgePresent (core G) e) : False := by
  rcases List.mem_append.mp he with old|new
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp old
    apply core_absent G absent (realise (core G) (ordinary_sound.1 r hr) ?_)
    intro c hc
    rcases List.mem_cons.mp hc with rfl|inBase
    · exact eq.symm ▸ actual
    exact base_edges G ham anchor c inBase
  obtain ⟨p,hp,edge⟩ := List.mem_flatMap.mp new
  have ⟨loc,use⟩ := List.mem_filter.mp hp
  apply no_witness G ham anchor absent X contains (blocked_valid p loc) use
  have short : ∀ p∈extraBlocked,∀ e∈p.chords,p.chords=[e] := by decide +kernel
  intro f hf
  rw [short p loc e edge] at hf
  obtain rfl := List.mem_singleton.mp hf
  exact actual

include ham anchor absent in
private theorem no_pair (X : List (Fin 12)) (contains : ∀ a∈X,a∈contacts G)
    {e f : Edge 12} (bad : incompatible X e f=true)
    (first : EdgePresent (core G) e) (second : EdgePresent (core G) f) : False := by
  have form : ordinary.clashes.any (fun t=>decide (t.1=(e,f) ∨ t.1=(f,e)))=true ∨
      (packing X).2.any (fun p=>use X p && decide (p.chords=[e,f] ∨ p.chords=[f,e]))=true := by
    simpa only [incompatible,Bool.or_eq_true] using bad
  rcases form with old|new
  · obtain ⟨r,hr,eq⟩ := List.any_eq_true.mp old
    have direction := of_decide_eq_true eq
    apply core_absent G absent (realise (core G) (ordinary_sound.2.1 r hr) ?_)
    intro x hx
    rcases direction with h|h
    · rw [h] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hh
      · exact first
      · exact second
      exact base_edges G ham anchor _ hh
    rw [h] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hh
    · exact second
    · exact first
    exact base_edges G ham anchor _ hh
  obtain ⟨p,hp,known⟩ := List.any_eq_true.mp new
  have both : use X p=true ∧ decide (p.chords=[e,f] ∨ p.chords=[f,e])=true := by
    simpa only [Bool.and_eq_true] using known
  have ⟨use,direction⟩ := both
  apply no_witness G ham anchor absent X contains (chosen_extra X hp) use
  intro x hx
  rcases of_decide_eq_true direction with h|h
  · rw [h] at hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl
    · exact first
    exact second
  rw [h] at hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl
  · exact second
  exact first

include ham anchor absent in
theorem chord_two_cap : G.edgeCount≤33 := by
  classical
  let X := (List.finRange 12).filter fun i=>decide (i∈contacts G)
  have eq : X.toFinset=contacts G := by ext i;simp [X]
  have contains (a : Fin 12) (ha : a∈X) : a∈contacts G := eq ▸ List.mem_toFinset.mpr ha
  have size : X.length=(contacts G).card := by
    rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)),eq]
  have max := contact_cap G ham absent
  have edges := tally G
  have old := order12_chord2_cap (core G) ham (core_absent G absent) anchor
  by_cases shortest : X.length≤3
  · omega
  have sub : X.Sublist (List.finRange 12) := List.filter_sublist
  have domain : X.length=4∨X.length=5∨X.length=6 := by omega
  have tested : covered X=true := by
    rcases domain with h|h|h
    · exact List.all_eq_true.mp contact_four X (List.mem_sublistsLen.mpr ⟨sub,h⟩)
    · exact List.all_eq_true.mp contact_five X (List.mem_sublistsLen.mpr ⟨sub,h⟩)
    exact List.all_eq_true.mp contact_six X (List.mem_sublistsLen.mpr ⟨sub,h⟩)
  have form : trivial.any (use X)=true ∨ paid X=true := by
    simpa only [covered,Bool.or_eq_true] using tested
  rcases form with direct|bound
  · obtain ⟨p,ht,ok⟩ := List.any_eq_true.mp direct
    exact (no_witness G ham anchor absent X contains (trivial_valid p ht) ok (by simp [trivial_empty p ht])).elim
  let groups := (packing X).1
  change (decide (13+X.length+groups.length≤33) &&
    (edgePairs 12).all (fun e=>decide (e∈base ordinary) || decide (e∈blocked X) ||
      groups.any (fun g=>decide (e∈g))) &&
    groups.all (fun g=>g.all (fun e=>g.all (fun f=>decide (e=f) || incompatible X e f))))=true at bound
  obtain ⟨⟨sizePaid,coverage⟩,pair⟩ := by
    simpa only [Bool.and_eq_true] using bound
  have ceiling : 13+X.length+groups.length≤33 := of_decide_eq_true sizePaid
  let J := core G
  let F := (edgePairs 12).filter fun e=>decide (EdgePresent J e)
  have count : J.edgeCount=F.toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.filter_sublist.nodup (by decide +kernel))]
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter]
    rfl
  let U := groups.toFinset.biUnion fun g=>g.toFinset.filter (EdgePresent J)
  have fits : F.toFinset⊆(base ordinary).toFinset∪U := by
    intro e he
    obtain ⟨listed,here⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    have color : EdgePresent J e := of_decide_eq_true here
    have q := List.all_eq_true.mp coverage e listed
    simp only [Bool.or_eq_true] at q
    rcases q with (h|h)|split
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (of_decide_eq_true h))
    · exact (no_blocked G ham anchor absent X contains e (of_decide_eq_true h) color).elim
    obtain ⟨bin,hb,h⟩ := List.any_eq_true.mp split
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨bin,List.mem_toFinset.mpr hb,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (of_decide_eq_true h),color⟩⟩)
  have maxOne (g : List (Edge 12)) (hg : g∈groups) :
      (g.toFinset.filter (EdgePresent J)).card≤1 := by
    rw [Finset.card_le_one]
    intro e he f hf
    obtain ⟨eMem,eColor⟩ := Finset.mem_filter.mp he
    obtain ⟨fMem,fColor⟩ := Finset.mem_filter.mp hf
    have check := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp pair g hg) e (List.mem_toFinset.mp eMem))
      f (List.mem_toFinset.mp fMem)
    simp only [Bool.or_eq_true] at check
    rcases check with eq|bad
    · exact of_decide_eq_true eq
    exact (no_pair G ham anchor absent X contains bad eColor fColor).elim
  have rest : U.card≤groups.length := calc
    U.card ≤ ∑ g∈groups.toFinset,(g.toFinset.filter (EdgePresent J)).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈groups.toFinset,(1 : Nat) := Finset.sum_le_sum (fun g hg=>maxOne g (List.mem_toFinset.mp hg))
    _ ≤ groups.length := by simpa using List.toFinset_card_le groups
  have baseBudget : (base ordinary).toFinset.card≤13 := by decide +kernel
  have total := (Finset.card_le_card fits).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add baseBudget rest))
  change (core G).edgeCount=F.toFinset.card at count
  omega

#print axioms chord_two_cap
end Erdos556External.C7RimTwelveContactBound
