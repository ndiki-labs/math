module
import all RamseyC9.DegreePeeling
import all Erdos556External.SaturatedExterior

/-! Private #556, Christian Hissibini.
r85 equation (4), and the simple/multiple exterior split. Count actual
blue edges of the original graph. The recursive edge count and its
permutation/append identities are reused from the accepted C9 proof.
The exterior edge cap (Furedi--Gunderson or another proved cap) remains a
separate mathematical obligation; no external cap is asserted here.
-/
namespace Erdos556External.CutEdgeBudget

open Erdos556

theorem row_sum_le {V : Type u} (xs : List V) (f : V → Nat) (cap : Nat)
    (each : ∀ x ∈ xs,f x ≤ cap) : (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
    have head := each x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem count_rows_flip {V : Type u} {W : Type v} (xs : List V) (ys : List W) (p : V → W → Bool) :
    (xs.map (fun x => ys.countP (p x))).sum=
      (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction xs with
  | nil =>
    change 0=(ys.map (Function.const W 0)).sum
    rw [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.countP_cons,List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem cross_symmetric {N : Nat} (G : RamseyC9.Graph N) (left right : List (Fin N)) :
    (left.map (G.degreeIn right)).sum=(right.map (G.degreeIn left)).sum := by
  classical
  unfold RamseyC9.Graph.degreeIn
  rw [count_rows_flip]
  congr 1
  apply List.map_congr_left
  intro y _
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq]
  exact ⟨G.symmetric,G.symmetric⟩

theorem independent_edges_zero {N : Nat} (G : RamseyC9.Graph N) (vertices : List (Fin N))
    (independent : ∀ x ∈ vertices,∀ y ∈ vertices,¬ G.Adj x y) : G.edgeCountIn vertices=0 := by
  classical
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    have degree : G.degreeIn xs x=0 := List.countP_eq_zero.mpr (by
      intro y hy coloured
      exact independent x (by simp) y (List.mem_cons_of_mem x hy) (of_decide_eq_true coloured))
    rw [RamseyC9.Graph.edgeCountIn,degree,ih (by
      intro a ha b hb
      exact independent a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))]

theorem cut_edges_le {N : Nat} (G : RamseyC9.Graph N) (left right : List (Fin N))
    (leftIndependent : ∀ x ∈ left,∀ y ∈ left,¬ G.Adj x y)
    (rightIndependent : ∀ x ∈ right,∀ y ∈ right,¬ G.Adj x y) :
    G.edgeCountIn (left++right) ≤ left.length*right.length := by
  have bound := row_sum_le left (G.degreeIn right) right.length
    (fun _ _ => List.countP_le_length)
  rw [G.edgeCountIn_append,independent_edges_zero G left leftIndependent,
    independent_edges_zero G right rightIndependent]
  simpa using bound

theorem actual_global_budget {N : Nat} (G : RamseyC9.Graph N)
    (left right simples multiples : List (Fin N)) (sideCap : Nat)
    (partition : (left++right++simples++multiples).Perm (List.finRange N))
    (leftIndependent : ∀ x ∈ left,∀ y ∈ left,¬ G.Adj x y)
    (rightIndependent : ∀ x ∈ right,∀ y ∈ right,¬ G.Adj x y)
    (simpleDegree : ∀ x ∈ simples,G.degreeIn (left++right) x ≤ 1)
    (multipleDegree : ∀ x ∈ multiples,G.degreeIn (left++right) x ≤ sideCap) :
    G.edgeCount ≤ left.length*right.length+simples.length+sideCap*multiples.length+
      G.edgeCountIn (simples++multiples) := by
  have inside := cut_edges_le G left right leftIndependent rightIndependent
  have singles := row_sum_le simples (G.degreeIn (left++right)) 1 simpleDegree
  have many := row_sum_le multiples (G.degreeIn (left++right)) sideCap multipleDegree
  have split := G.edgeCountIn_append (left++right) (simples++multiples)
  rw [cross_symmetric,List.map_append,List.sum_append] at split
  have all : (left++right++simples++multiples).Perm ((left++right)++(simples++multiples)) := by
    rw [List.append_assoc,List.append_assoc]
  have total := G.edgeCountIn_perm (all.symm.trans partition)
  rw [G.edgeCountIn_finRange] at total
  rw [total] at split
  simp only [Nat.mul_one] at singles
  rw [Nat.mul_comm multiples.length sideCap] at many
  omega

theorem degree_zero {N : Nat} (G : RamseyC9.Graph N) (vertices : List (Fin N)) (x : Fin N)
    (none : ∀ y ∈ vertices,¬ G.Adj x y) : G.degreeIn vertices x=0 := by
  classical
  exact List.countP_eq_zero.mpr (fun y hy coloured => none y hy (of_decide_eq_true coloured))

theorem simple_degree_le_one {N : Nat} (G : RamseyC9.Graph N) (vertices : List (Fin N))
    (distinct : vertices.Nodup) (x : Fin N)
    (simple : ∀ a ∈ vertices,∀ b ∈ vertices,G.Adj x a → G.Adj x b → a=b) :
    G.degreeIn vertices x ≤ 1 := by
  classical
  by_cases any : ∃ a ∈ vertices,G.Adj x a
  · obtain ⟨a,ha,xa⟩ := any
    have subset : vertices.filter (fun b => decide (G.Adj x b)) ⊆ [a] := by
      intro b hb
      have facts := List.mem_filter.mp hb
      have same := simple b facts.1 a ha (of_decide_eq_true facts.2) xa
      simpa using same
    have neighboursDistinct : (vertices.filter (fun b => decide (G.Adj x b))).Nodup := distinct.filter _
    have length := neighboursDistinct.length_le_of_subset subset
    simpa only [List.length_singleton,RamseyC9.Graph.degreeIn,List.countP_eq_length_filter] using length
  · have none : ∀ y ∈ vertices,¬ G.Adj x y := fun y hy edge => any ⟨y,hy,edge⟩
    rw [degree_zero G vertices x none]
    omega

theorem one_side_degree {N : Nat} (G : RamseyC9.Graph N) (left right : List (Fin N))
    (cap : Nat) (leftSize : left.length ≤ cap) (rightSize : right.length ≤ cap)
    (x : Fin N) (oneSide : ∀ a ∈ left,∀ b ∈ right,G.Adj x a → ¬ G.Adj x b) :
    G.degreeIn (left++right) x ≤ cap := by
  classical
  by_cases any : ∃ a ∈ left,G.Adj x a
  · obtain ⟨a,ha,xa⟩ := any
    have noRight : G.degreeIn right x=0 := degree_zero G right x (fun b hb => oneSide a ha b hb xa)
    have bound : G.degreeIn left x ≤ left.length := List.countP_le_length
    rw [G.degreeIn_append,noRight]
    omega
  · have noLeft : G.degreeIn left x=0 := degree_zero G left x (fun a ha edge => any ⟨a,ha,edge⟩)
    have bound : G.degreeIn right x ≤ right.length := List.countP_le_length
    rw [G.degreeIn_append,noLeft]
    omega

#check row_sum_le
#print axioms row_sum_le
#check count_rows_flip
#print axioms count_rows_flip
#check cross_symmetric
#print axioms cross_symmetric
#check independent_edges_zero
#print axioms independent_edges_zero
#check cut_edges_le
#print axioms cut_edges_le
#check actual_global_budget
#print axioms actual_global_budget
#check degree_zero
#print axioms degree_zero
#check simple_degree_le_one
#print axioms simple_degree_le_one
#check one_side_degree
#print axioms one_side_degree

end Erdos556External.CutEdgeBudget
