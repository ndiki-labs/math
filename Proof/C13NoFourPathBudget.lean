module
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. An induced set without a simple
three-edge path has at most one edge per vertex. -/
namespace Erdos556External.C13NoFourPathBudget

open RamseyC12 C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false

def NoFour {n : Nat} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S,
    a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    G.adj a b=true → G.adj b c=true → G.adj c d≠true

theorem edge_cap {n : Nat} (G : Graph n) (S : Finset (Fin n)) (free : NoFour G S) :
    G.edgeCountIn S.toList≤S.card := by
  classical
  let claim (T : Finset (Fin n)) := NoFour G T → G.edgeCountIn T.toList≤T.card
  suffices claim S from this free
  refine Finset.strongInductionOn (p:=claim) S ?_
  intro T ih avoid
  by_cases low : ∃ x∈T,(row G T x).card≤1
  · obtain ⟨x,xT,degree⟩ := low
    let rest := T.erase x
    have inc : rest ⊆ T := Finset.erase_subset _ _
    have smaller : rest ⊂ T := Finset.erase_ssubset xT
    have cap := ih rest smaller (fun a aT b bT c cT d dT=>
      avoid a (inc aT) b (inc bT) c (inc cT) d (inc dT))
    have order : ([x]++rest.toList).Perm T.toList := by
      apply (List.perm_ext_iff_of_nodup ?_ T.nodup_toList).mpr
      · intro y
        simp [rest]
        constructor
        · rintro (rfl|⟨_,m⟩)
          · exact xT
          · exact m
        intro m
        by_cases eq : y=x
        · exact Or.inl eq
        exact Or.inr ⟨eq,m⟩
      apply List.nodup_cons.mpr
      exact ⟨by simp [rest],rest.nodup_toList⟩
    have count := G.edgeCountIn_perm order
    rw [G.edgeCountIn_append] at count
    have zero : G.edgeCountIn [x]=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have split : G.cutCount [x] rest.toList = (row G rest x).card := by
      simp only [Graph.cutCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      unfold Graph.degreeIn
      rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (rest.nodup_toList.filter _),
        List.toFinset_filter,Finset.toList_toFinset]
      rfl
    have compare : (row G rest x).card≤(row G T x).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ inc)
    have stock : rest.card+1=T.card := Finset.card_erase_add_one xT
    omega
  have bounded (x : Fin n) (xT : x∈T) : (row G T x).card≤2 := by
    by_contra! many
    have nonempty : (row G T x).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w,wIn⟩ := nonempty
    obtain ⟨wT,edge⟩ := Finset.mem_filter.mp wIn
    have atLeast : 1<(row G T w).card := by
      by_contra! m
      exact low ⟨w,wT,m⟩
    obtain ⟨u,uIn,ux⟩ := Finset.exists_mem_ne (s:=row G T w) atLeast x
    obtain ⟨uT,wu⟩ := Finset.mem_filter.mp uIn
    have few : ({u,w} : Finset (Fin n)).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
    have notSub : ¬row G T x ⊆ ({u,w} : Finset (Fin n)) := by
      intro sub
      have := Finset.card_le_card sub
      omega
    obtain ⟨v,vIn,vFresh⟩ := Finset.not_subset.mp notSub
    obtain ⟨vT,xv⟩ := Finset.mem_filter.mp vIn
    have vx : v≠x := by
      rintro rfl
      simp [G.loopless] at xv
    have xw : x≠w := by
      rintro rfl
      simp [G.loopless] at edge
    have wUne : w≠u := by
      rintro rfl
      simp [G.loopless] at wu
    exact avoid v vT x xT w wT u uT vx
      (fun eq=>vFresh (by simp [eq])) (fun eq=>vFresh (by simp [eq])) xw ux.symm wUne
      (by rwa [G.symm]) edge wu
  have sums := Finset.sum_le_sum (s:=T) bounded
  rw [←directed_rows,C13PartitionEdgeLedger.diagonal,Finset.sum_const,Nat.nsmul_eq_mul] at sums
  omega

#print axioms edge_cap
end Erdos556External.C13NoFourPathBudget
