module
import all C28LongRule
import all C20LongRank
import all C20LongReorder

namespace Erdos556External.C20LongProof
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C28LongRuleData
open C28LongChordRoute (Chords Pair)
open C28LongOutsideCharge (hits)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

noncomputable def neighbors {q : Nat} {Z : Type u} [Fintype Z]
    (attach : Fin (q+1)→Z→Prop) (e : Pair q) : Finset Z := by
  classical
  exact Finset.univ.filter (fun z=>attach e.1 z ∧ attach e.2 z)

theorem mem_neighbors {q : Nat} {Z : Type u} [Fintype Z]
    (attach : Fin (q+1)→Z→Prop) (e : Pair q) (z : Z) :
    z∈neighbors attach e ↔ attach e.1 z ∧ attach e.2 z := by
  simp [neighbors]

def numeric {q : Nat} (rule : Rule q) (surplus p pCap : Nat) (allowed : Chords q) : Bool :=
  decide (4*rule.base≤rule.rows.card ∧
    pCap+C28LongRows.upperRows allowed rule.rows+rule.base*(56-surplus-(p+q+2))+3*rule.clusters.length
      < rule.rows.card*14)

theorem score {V : Type u} [Fintype V] {p q δ surplus pCap : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (density : Fintype.card V+surplus≤4*δ) (stock : 14≤δ) (room : 6≤surplus ∧ (8≤q → 13≤surplus))
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 16≤p) (pHi : p≤17) (qLo : 7≤q) (qHi : q≤9)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (present allowed : Chords q)
    (known : ∀ i j,present i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (possible : ∀ i j,G.Adj (Q.vertex i) (Q.vertex j) → allowed i j=true)
    (rule : Rule q) (valid : rule.valid present=true) (numeric : numeric rule surplus p pCap allowed=true)
    (pBudget : (∑ i ∈ rule.rows,contacts P (Q.vertex i))≤pCap) : False := by
  classical
  simp only [Rule.valid,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,knownBlocked,knownClusters,patterns⟩ := valid
  obtain ⟨quantity,arithmetic⟩ := of_decide_eq_true numeric
  have enough : Fintype.card V+6≤4*δ ∧ (8≤q → Fintype.card V+13≤4*δ) := by omega
  let Z := Exterior P Q apart
  let attach (i : Fin (q+1)) (z : Z) := G.Adj (Q.vertex i) z.val.val
  let around := neighbors attach
  have clusters (k : Fin rule.clusters.length) :
      (∑ e ∈ rule.group k,(around e).card)≤3 := by
    let C := rule.clusters.get k
    have checked := List.all_eq_true.mp knownClusters C (List.get_mem _ _)
    simp only [Cluster.valid,Bool.and_eq_true,and_assoc] at checked
    obtain ⟨few,paidValid,clashValid,pairs⟩ := checked
    change (∑ e∈C.edges,(around e).card)≤3
    apply C28LongOutsideCharge.cluster C.edges around (of_decide_eq_true few)
    · intro e mem
      obtain ⟨piece,pieceMem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      have proof := List.all_eq_true.mp paidValid piece pieceMem
      obtain ⟨order,near⟩ := of_decide_eq_true proof
      exact C20LongReorder.neighbors_cap G minimum enough P Q apart pLo pHi qLo qHi
        noStandard noDetour present known order _ _ _ near (around piece.edge)
        (fun z hit=>(mem_neighbors attach _ z).mp hit)
    intro e he f hf different z hz w hw
    obtain ⟨first,firstMem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨last,lastMem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    have pair := List.all_eq_true.mp (List.all_eq_true.mp pairs first firstMem) last lastMem
    simp only [decide_eq_false different,Bool.false_or] at pair
    obtain ⟨entry,entryMem,covers⟩ := List.any_eq_true.mp pair
    obtain ⟨lower,upper,route⟩ := of_decide_eq_true (List.all_eq_true.mp clashValid entry entryMem)
    have orient : (entry.first=first.edge ∧ entry.last=last.edge) ∨
        (entry.first=last.edge ∧ entry.last=first.edge) := of_decide_eq_true covers
    have zAttach := (mem_neighbors attach _ z).mp hz
    have wAttach := (mem_neighbors attach _ w).mp hw
    rcases orient with ⟨firstEq,lastEq⟩|⟨firstEq,lastEq⟩
    · exact C28LongChordRoute.clashes G P Q apart present known _ _ lower upper route noDetour
        z w (by rw [firstEq];exact zAttach) (by rw [lastEq];exact wAttach)
    exact (C28LongChordRoute.clashes G P Q apart present known _ _ lower upper route noDetour
      w z (by rw [firstEq];exact wAttach) (by rw [lastEq];exact zAttach)).symm
  have fit (z : Z) :
      hits rule.rows (fun i=>attach i z)≤
        rule.base+∑ k : Fin rule.clusters.length,hits (rule.group k) (fun e=>z∈around e) := by
    let S := rule.rows.filter (fun i=>attach i z)
    have contained : S⊆rule.rows := Finset.filter_subset _ _
    have allPatterns : ∀ F∈rule.rows.powerset,rule.acceptsPattern F=true := of_decide_eq_true patterns
    have tested := allPatterns S (Finset.mem_powerset.mpr contained)
    have safe : rule.blocked.all (fun e=>decide (¬(e.edge.1∈S ∧ e.edge.2∈S)))=true := by
      apply List.all_eq_true.mpr
      intro e he
      apply decide_eq_true
      rintro ⟨first,last⟩
      have cert := of_decide_eq_true (List.all_eq_true.mp knownBlocked e he)
      exact C28LongChordRoute.excludes_attach G P Q apart present known _ cert noDetour z
        ⟨(Finset.mem_filter.mp first).2,(Finset.mem_filter.mp last).2⟩
    simp only [Rule.acceptsPattern,safe,ite_true,decide_eq_true_eq] at tested
    change S.card≤_
    apply tested.trans
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro k _
    unfold hits
    apply Finset.card_le_card
    intro e he
    obtain ⟨pair,h₁,h₂⟩ := Finset.mem_filter.mp he
    letI : DecidablePred (fun e : Pair q=>z∈around e) := fun _=>Classical.propDecidable _
    exact Finset.mem_filter.mpr ⟨pair,(mem_neighbors attach e z).mpr
      ⟨(Finset.mem_filter.mp h₁).2,(Finset.mem_filter.mp h₂).2⟩⟩
  exact C20LongRank.close G minimum stock density P Q apart rule.rows rule.group around
    pBudget (C28LongRows.q_contacts G Q allowed possible rule.rows) clusters fit quantity arithmetic

#print axioms score
end Erdos556External.C20LongProof
