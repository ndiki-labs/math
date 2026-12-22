module
public meta import Lean.PrivateName
import all RamseyC9.LongCycleBlocks13
import all Order144Arithmetic
import all Erdos556External.KopylovEven
import all Erdos556External.StrictQuarterCycles

/-! Circumference and descent for the exceptional C36 seed orders, adapted from
the independently tracked C38 proofs. The descent works at any fixed additive
allowance in the number of edges. -/
namespace Erdos556External.TeamC36SeedPrelude

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem map_sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (each : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v tail ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each v (by simp)) (ih (fun a ha => each a (List.mem_cons_of_mem v ha)))

private theorem sum_scale {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun a => k * f a)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a tail ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

theorem circumference_bound {N length : Nat} (G : Graph N) (positive : 3 ≤ length)
    (avoidLong : ¬ G.HasCycleAtLeast length)
    (blockBound : ∀ (s : Nat) (B : Graph s), B.IsTwoConnected →
      ¬ B.HasCycleAtLeast length → 2 * B.edgeCount ≤ (length - 1) * (s - 1)) :
    2 * G.edgeCount ≤ (length - 1) * (N - 1) := by
  obtain ⟨decomposition⟩ := G.exists_blockDecomposition
  let edges (B : VertexSubset N) := (G.induced B.vertex).edgeCount
  let cost (B : VertexSubset N) := B.order - 1
  have each (B : VertexSubset N) (member : B ∈ decomposition.blocks) :
      2 * edges B ≤ (length - 1) * cost B := by
    rcases decomposition.connected B member with two | connected
    · have capped := (G.induced B.vertex).edge_count_le_small_bound (by omega)
      have normal : cycleFreeEdgeBound B.order = 1 := by rw [two]; rfl
      rw [normal] at capped
      simpa [edges, cost, two] using (show 2 * (G.induced B.vertex).edgeCount ≤ (length - 1) by omega)
    · apply blockBound B.order (G.induced B.vertex) connected
      rintro ⟨len, lower, vertices, distinct, rim⟩
      exact avoidLong ⟨len, lower, B.vertex ∘ vertices, B.injective.comp distinct, rim⟩
  have summed := map_sum_le decomposition.blocks (fun B => 2 * edges B)
    (fun B => (length - 1) * cost B) each
  rw [sum_scale, sum_scale] at summed
  have budget : (decomposition.blocks.map cost).sum ≤ N - 1 := decomposition.vertex_budget
  rw [decomposition.edge_sum]
  exact Nat.le_trans summed (Nat.mul_le_mul_left (length - 1) budget)

private theorem small_block {s : Nat} (B : Graph s) (small : s ≤ 35) :
    2 * B.edgeCount ≤ 35 * (s - 1) := by
  have sum := B.degree_sum (List.finRange s)
  rw [B.edgeCountIn_finRange] at sum
  have sumBound : ∀ names : List (Fin s),
      (names.map (B.degreeIn (List.finRange s))).sum ≤ names.length * (s - 1) := by
    intro names
    induction names with
    | nil => simp
    | cons v tail ih =>
      have member : v ∈ List.finRange s := by simp
      have deg := B.degreeIn_le_pred_length member
      rw [List.length_finRange] at deg
      simpa only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add ih deg
  have bounded := sumBound (List.finRange s)
  rw [List.length_finRange] at bounded
  exact (show 2 * B.edgeCount ≤ s * (s - 1) by omega).trans
    (Nat.mul_le_mul_right (s - 1) small)

theorem connected_block_bound {s : Nat} (B : Graph s) (connected : B.IsTwoConnected)
    (avoidLong : ¬ B.HasCycleAtLeast 36) : 2 * B.edgeCount ≤ 35 * (s - 1) := by
  by_cases small : s ≤ 35
  · exact small_block B small
  · have large : 36 ≤ s := by omega
    have cap := KopylovEven.kopylov_even (m := 18) B (by decide) large connected avoidLong
    have first : Nat.choose 19 2 = 171 := by decide
    have second : Nat.choose 34 2 = 561 := by decide
    rw [first, second, show s - 18 - 1 = s - 19 by omega,
      show s - 2 * 18 + 2 = s - 34 by omega] at cap
    change B.edgeCount ≤ max (171 + 17 * (s - 19)) (561 + 2 * (s - 34)) at cap
    by_cases ordering : 171 + 17 * (s - 19) ≤ 561 + 2 * (s - 34)
    · rw [max_eq_right ordering] at cap
      omega
    · rw [max_eq_left (by omega)] at cap
      omega

theorem long_cycle {n : Nat} (G : Graph n)
    (dense : 35 * (n - 1) < 2 * G.edgeCount) : G.HasCycleAtLeast 36 := by
  by_contra absent
  exact (Nat.not_lt_of_ge (circumference_bound G (by decide) absent
    (fun _ B => connected_block_bound B))) dense

macro "strictFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.StrictQuarterCycles name.getId))

def NearQuarter {n : Nat} (allowance : Nat) (G : Graph n) : Prop :=
  (n-1)*(n-1)+4 < 4*(G.edgeCount+allowance)

def BoolBipartite {n : Nat} (G : Graph n) : Prop :=
  ∃ part : Fin n → Bool, ∀ x y, G.Adj x y → part x≠part y

theorem exists_terminal_induced {n length allowance : Nat} (G : Graph n)
    (positive : 5≤length) (density : NearQuarter allowance G) (long : G.HasCycleAtLeast length) :
    ∃ (s : Nat) (labels : Fin s → Fin n), Function.Injective labels ∧
      length≤s ∧ s≤n ∧ NearQuarter allowance (G.induced labels) ∧
      (ContainsExact (G.induced labels) s ∨
        BoolBipartite (G.induced labels) ∧ (G.induced labels).HasCycleAtLeast length) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    have longCopy := long
    obtain ⟨clen,large,_,ident,_⟩ := longCopy
    have enough : length≤n := large.trans (VertexSubset.order_le ⟨clen,_,ident⟩)
    by_cases bip : BoolBipartite G
    · exact ⟨n,id,fun _ _ h => h,enough,Nat.le_refl _,density,.inr ⟨bip,long⟩⟩
    let P (c : Nat) := length ≤ c ∧ ∃ cycle : Fin c → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨c,⟨lower,cycle,injective,rim⟩,maximal⟩ :=
      exists_maximal_nat_of_bound P n long (by
        intro c witness
        obtain ⟨_,labels,distinct,_⟩ := witness
        exact VertexSubset.order_le ⟨c,labels,distinct⟩)
    have size : c≤n := VertexSubset.order_le ⟨c,cycle,injective⟩
    by_cases spanning : c=n
    · subst c
      exact ⟨n,id,fun _ _ h => h,enough,Nat.le_refl _,density,.inl ⟨cycle,injective,rim⟩⟩
    have longest : ¬ G.HasCycleAtLeast (c+1) := by
      rintro ⟨d,hd,labels,distinct,steps⟩
      have cap := maximal d (show P d from ⟨by omega,labels,distinct,steps⟩)
      omega
    obtain ⟨v,outside,low⟩ := G.exists_low_degree_outside_longest_cycle cycle
      (by omega) injective rim longest (by omega)
    obtain ⟨p,labels,smaller,distinct,smallerCycle,count⟩ :=
      (strictFact% Erdos556External.StrictQuarterCycles.delete_cycle) G cycle injective rim v outside
    have dense : NearQuarter allowance (G.induced labels) := by
      unfold NearQuarter at density ⊢
      have h := Order144Arithmetic.preserve_after_low_degree_deletion
        (n:=n-1) (e:=G.edgeCount+allowance) (rest:=(G.induced labels).edgeCount+allowance)
        (removed:=G.degreeIn (List.finRange n) v)
        (by omega) density (by omega) (by omega)
      simpa only [smaller] using h
    obtain ⟨order,orderDistinct,orderRim⟩ := smallerCycle
    obtain ⟨s,retained,retainedDistinct,sizeLow,sizeHigh,den,terminal⟩ :=
      ih p (by omega) (G.induced labels) dense ⟨c,lower,order,orderDistinct,orderRim⟩
    exact ⟨s,labels ∘ retained,distinct.comp retainedDistinct,sizeLow,by omega,den,terminal⟩

#print axioms circumference_bound
#print axioms connected_block_bound
#print axioms long_cycle
#print axioms exists_terminal_induced

end Erdos556External.TeamC36SeedPrelude
