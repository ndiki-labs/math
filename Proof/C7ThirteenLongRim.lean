module
import all C7RimTwelveBipartite
import all C7RimTwelveContactBound

/-! The thirteen-vertex nonbipartite bound when a cycle has length
at least twelve. Both the twelve rim and its outside vertex are retained. -/
namespace Erdos556External.C7ThirteenLongRim

open RamseyC9 ExteriorBlockReduction C7HamiltonianSmallTables C7RimTwelveBasic
open C7RimTwelveBipartite C7RimTwelveContactBound
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem equal_parity_chord {H : Graph 12} (odd : ¬H.Bipartite) :
    ∃ a b,H.Adj a b ∧ a.val%2=b.val%2 := by
  classical
  by_contra! none
  apply odd
  refine ⟨fun i=>decide (i.val%2=0),?_⟩
  intro a b adj eq
  have ne := none a b adj
  by_cases even : a.val%2=0
  · have bEven : b.val%2=0 := of_decide_eq_true (eq.symm.trans (decide_eq_true even))
    exact ne (even.trans bEven.symm)
  have bOdd : b.val%2≠0 := fun h=>even (of_decide_eq_true (eq.trans (decide_eq_true h)))
  exact ne (by omega)

private theorem even_orientation : ∀ a b : Fin 12,a≠b→a.val%2=b.val%2 →
    ∃ x : Fin 12,∃ d∈([2,4,6] : List (Fin 12)),
      (a=x ∧ b=cycleStep x d.val) ∨ (b=x ∧ a=cycleStep x d.val) := by decide +kernel

private theorem outside_part (G : Graph 13) (cross : ParityCut (core G))
    (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (many : 28≤(core G).edgeCount) (absent : ¬ContainsExact G 7) : G.Bipartite := by
  classical
  have same (a : Fin 12) (ha : a∈contacts G) (b : Fin 12) (hb : b∈contacts G) :
      a.val%2=b.val%2 :=
    Classical.byContradiction (both_sides G cross ham many absent ha hb)
  let phase (i : Fin 12) := decide (i.val%2=0)
  let top := if ∃ v∈contacts G,phase v=true then false else true
  have other (i : Fin 12) (hi : i∈contacts G) : phase i≠top := by
    dsimp only [top]
    split
    · rename_i has
      obtain ⟨v,hv,h⟩ := has
      have eq := same i hi v hv
      change decide (v.val%2=0)=true at h
      simp [phase,eq,of_decide_eq_true h]
    rename_i no
    intro h
    exact no ⟨i,hi,h⟩
  have cut (i j : Fin 12) (edge : (core G).Adj i j) : phase i≠phase j := by
    have ne := cross i j edge
    change i.val%2≠j.val%2 at ne
    intro h
    change decide (i.val%2=0)=decide (j.val%2=0) at h
    have truth : (i.val%2=0)=(j.val%2=0) := by
      apply propext
      constructor
      · intro yes
        exact of_decide_eq_true (h.symm.trans (decide_eq_true yes))
      intro yes
      exact of_decide_eq_true (h.trans (decide_eq_true yes))
    apply ne
    by_cases z : i.val%2=0
    · exact z.trans ((Eq.to_iff truth).mp z).symm
    have z' : j.val%2≠0 := fun q=>z ((Eq.to_iff truth).mpr q)
    omega
  refine ⟨Fin.lastCases top phase,?_⟩
  intro i j edge
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (G.loopless _ edge).elim
  · rename_i j
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    exact (other j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.symmetric edge⟩)).symm
  · rename_i i
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
    exact other i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩)
  rename_i i j
  simpa only [Fin.lastCases_castSucc] using cut i j edge

theorem on_labelled_rim (G : Graph 13) (odd : ¬G.Bipartite)
    (ham : ∀ i,(core G).Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 7) : G.edgeCount≤33 := by
  classical
  by_contra! excess
  have pay := tally G
  have room := contact_cap G ham absent
  by_cases e : (core G).Bipartite
  · exact odd (outside_part G (parity_cut e ham) ham (by omega) absent)
  obtain ⟨a,b,adj,same⟩ := equal_parity_chord e
  have ne : a≠b := fun eq=>(core G).loopless b (eq ▸ adj)
  obtain ⟨x,d,hd,dir⟩ := even_orientation a b ne same
  have selected : (core G).Adj x (cycleStep x d.val) := by
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact adj
    exact (core G).symmetric adj
  let H := G.induced (rotate x)
  have new_ham (i : Fin 12) : (core H).Adj i (cycleStep i 1) := by
    change G.Adj (rotate x i.castSucc) (rotate x (cycleStep i 1).castSucc)
    rw [rotate_from,rotate_rim]
    exact ham (cycleStep x i.val)
  have new_sel : (core H).Adj 0 d := by
    change G.Adj (rotate x (0 : Fin 12).castSucc) (rotate x d.castSucc)
    rw [rotate_from,rotate_from]
    change G.Adj (cycleStep x 0).castSucc (cycleStep x d.val).castSucc
    rw [show cycleStep x 0=x from (by decide +kernel : ∀ x : Fin 12,cycleStep x 0=x) x]
    exact selected
  have new_absent : ¬ContainsExact H 7 := fun h=>absent (exact_cycle_of_induced G (rotate x) (rotate_inj x) h)
  have core_no : ¬ContainsExact (core H) 7 :=
    fun h=>new_absent (exact_cycle_of_induced H Fin.castSucc (Fin.castSucc_injective 12) h)
  have mass : H.edgeCount=G.edgeCount :=
    (smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G (rotate x) (rotate_inj x)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact (Nat.not_lt_of_ge (mass ▸ chord_two_cap H new_ham new_sel new_absent)) excess
  · have cap := order12_chord4_cap (core H) new_ham core_no new_sel
    have add := tally H
    have stock := contact_cap H new_ham new_absent
    omega
  exact core_no (order12_chord6_cycle (core H) new_ham new_sel)

theorem long_rim_cap (G : Graph 13) (odd : ¬G.Bipartite) (long : G.HasCycleAtLeast 12)
    (absent : ¬ContainsExact G 7) : G.edgeCount≤33 := by
  classical
  obtain ⟨k,lo,f,one,edges⟩ := long
  have hi : k≤13 := by simpa using Fintype.card_le_of_injective f one
  by_cases final : k=13
  · subst k
    exact (C7HamiltonianThirteen.hamiltonian_cap G ⟨f,one,edges⟩ absent).trans (by decide)
  have k12 : k=12 := by omega
  subst k
  let S := Finset.univ.map (⟨f,one⟩ : Fin 12 ↪ Fin 13)
  have sSize : S.card=12 := by simp [S]
  obtain ⟨v,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card<(Finset.univ : Finset (Fin 13)).card by simp [sSize])
  let labels : Fin 13 → Fin 13 := Fin.lastCases v f
  have inj : Function.Injective labels := by
    intro i j eq
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · rename_i j
      simp only [labels,Fin.lastCases_last,Fin.lastCases_castSucc] at eq
      exact False.elim (fresh (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,eq.symm⟩))
    · rename_i i
      simp only [labels,Fin.lastCases_last,Fin.lastCases_castSucc] at eq
      exact False.elim (fresh (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩))
    simp only [labels,Fin.lastCases_castSucc] at eq
    exact congrArg Fin.castSucc (one eq)
  let H := G.induced labels
  have new_no : ¬ContainsExact H 7 := fun h=>absent (exact_cycle_of_induced G labels inj h)
  have new_ham (i : Fin 12) : (core H).Adj i (cycleStep i 1) := by
    change G.Adj (labels i.castSucc) (labels (cycleStep i 1).castSucc)
    simpa only [labels,Fin.lastCases_castSucc] using edges i
  have new_odd : ¬H.Bipartite := by
    rintro ⟨part,proper⟩
    let e := Equiv.ofBijective labels ⟨inj,Finite.surjective_of_injective inj⟩
    refine odd ⟨part∘e.symm,?_⟩
    intro x y edge
    apply proper
    change G.Adj (e (e.symm x)) (e (e.symm y))
    simpa using edge
  exact ((smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G labels inj) ▸
    on_labelled_rim H new_odd new_ham new_no

#print axioms long_rim_cap
end Erdos556External.C7ThirteenLongRim
