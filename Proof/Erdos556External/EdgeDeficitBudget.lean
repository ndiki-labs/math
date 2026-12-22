module
import all Erdos556External.CutEdgeBudget
import all Erdos556External.InitialHereditaryCore

/-! Christian Hissibini, private. Deficits count the missing edges
of a real induced graph. Summing three distinct rows overcounts at
most the three internal edges of the selected vertices. -/
namespace Erdos556External.EdgeDeficitBudget

open RamseyC9
set_option autoImplicit false

def missing {N : Nat} (G : Graph N) : Graph N where
  Adj u v := u≠v ∧ ¬G.Adj u v
  symmetric := fun edge => ⟨edge.1.symm,fun old => edge.2 (G.symmetric old)⟩
  loopless := fun _ edge => edge.1 rfl

theorem degrees_partition {N : Nat} (G : Graph N) (xs : List (Fin N)) (x : Fin N) :
    G.degreeIn xs x+(missing G).degreeIn xs x=xs.countP (fun y => decide (x≠y)) := by
  classical
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [Graph.degreeIn,List.countP_cons] at ih ⊢
    by_cases same : x=y
    · subst y
      simpa [missing,G.loopless x] using ih
    by_cases present : G.Adj x y
    · have noMissing : ¬(missing G).Adj x y := fun hit => hit.2 present
      rw [decide_eq_true present,decide_eq_false noMissing,decide_eq_true same]
      simp only [ite_true,ite_false,Bool.false_eq_true] at *
      omega
    · have absent : (missing G).Adj x y := ⟨same,present⟩
      rw [decide_eq_false present,decide_eq_true absent,decide_eq_true same]
      simp only [ite_true,ite_false,Bool.false_eq_true] at *
      omega

theorem edges_partition {N : Nat} (G : Graph N) (xs : List (Fin N)) (distinct : xs.Nodup) :
    G.edgeCountIn xs+(missing G).edgeCountIn xs=Nat.choose xs.length 2 := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih distinct.tail
    have fresh : x∉xs := (List.nodup_cons.mp distinct).1
    have row := degrees_partition G xs x
    have other : xs.countP (fun y => decide (x≠y))=xs.length := by
      apply List.countP_eq_length.mpr
      intro y hy
      exact decide_eq_true (fun same => fresh (same.symm ▸ hy))
    rw [other] at row
    have step : Nat.choose (xs.length+1) 2=xs.length+Nat.choose xs.length 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ xs.length 1
    simp only [Graph.edgeCountIn,List.length_cons,step]
    omega

theorem three_rows {N : Nat} (G : Graph N) (xs : List (Fin N)) (distinct : xs.Nodup)
    {a b c : Fin N} (ha : a∈xs) (hb : b∈xs) (hc : c∈xs)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    G.degreeIn xs a+G.degreeIn xs b+G.degreeIn xs c≤G.edgeCountIn xs+3 := by
  classical
  let small := [a,b,c]
  let rest := xs.filter (fun v => decide (v∉small))
  have once : small.Nodup := by simp [small,ab,ac,bc]
  have full : (small++rest).Nodup :=
    List.nodup_append.mpr ⟨once,distinct.filter _,by
      intro x inSmall y inRest eq
      have out := (List.mem_filter.mp inRest).2
      exact (of_decide_eq_true out) (eq ▸ inSmall)⟩
  have partition : (small++rest).Perm xs := by
    apply (List.perm_ext_iff_of_nodup full distinct).mpr
    intro x
    constructor
    · intro hx
      rcases List.mem_append.mp hx with outside | inside
      · simp only [small,List.mem_cons,List.not_mem_nil,or_false] at outside
        rcases outside with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      · exact (List.mem_filter.mp inside).1
    · intro hx
      by_cases selected : x∈small
      · exact List.mem_append_left _ selected
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true selected⟩)
  have rows (v : Fin N) : G.degreeIn xs v=G.degreeIn (small++rest) v :=
    partition.symm.countP_eq _
  have total := G.edgeCountIn_append small rest
  rw [G.edgeCountIn_perm partition] at total
  have inside := G.degree_sum small
  have smallCap := InitialHereditaryCore.complete_bound G small
  change G.edgeCountIn small≤3 at smallCap
  rw [rows a,rows b,rows c]
  simp only [G.degreeIn_append]
  simp only [small,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at total inside
  change G.degreeIn small a+(G.degreeIn small b+G.degreeIn small c)=2*G.edgeCountIn small at inside
  dsimp only [small] at inside smallCap ⊢
  omega

theorem sublist_edges {N : Nat} (G : Graph N) {small large : List (Fin N)}
    (inside : small.Sublist large) : G.edgeCountIn small≤G.edgeCountIn large := by
  classical
  induction inside with
  | slnil => exact Nat.le_refl _
  | cons v _ previous =>
    simp only [Graph.edgeCountIn]
    omega
  | cons_cons v sub previous =>
    have row : G.degreeIn _ v≤G.degreeIn _ v := sub.countP_le
    simp only [Graph.edgeCountIn]
    omega

#print axioms sublist_edges

#print axioms degrees_partition
#print axioms edges_partition
#print axioms three_rows

end Erdos556External.EdgeDeficitBudget
