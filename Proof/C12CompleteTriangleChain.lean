module
import all C12SkeletonTransport
import all C12SkeletonHereditaryCut

/-! Christian Hissibini, private. A triangle completely joined
to an eight-vertex chain already forces a cycle in the minimal
graph. All attachment pairs have positive spanning path witnesses. -/
namespace Erdos556External.C12CompleteTriangleChain

open RamseyC12 C12SixCliqueSkeletons C12SkeletonTransport C12CliqueExteriorPaths
open C12CliqueCutPacking C12SkeletonHereditaryCut
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def edge (a b : Fin 11) : Bool :=
  decide (a≠b ∧ (a.val<3 ∨ b.val<3 ∨ a.val+1=b.val ∨ b.val+1=a.val))

private def witnesses : List ((Fin 11×Fin 11) × Route 11 10) := [
  ((0,1),![0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]),
  ((0,2),![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2]),
  ((0,3),![0, 1, 2, 10, 9, 8, 7, 6, 5, 4, 3]),
  ((0,4),![0, 1, 3, 2, 10, 9, 8, 7, 6, 5, 4]),
  ((0,5),![0, 1, 3, 4, 2, 10, 9, 8, 7, 6, 5]),
  ((0,6),![0, 1, 3, 4, 5, 2, 10, 9, 8, 7, 6]),
  ((0,7),![0, 1, 3, 4, 5, 6, 2, 10, 9, 8, 7]),
  ((0,8),![0, 1, 3, 4, 5, 6, 7, 2, 10, 9, 8]),
  ((0,9),![0, 1, 3, 4, 5, 6, 7, 8, 2, 10, 9]),
  ((0,10),![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  ((1,2),![1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 2]),
  ((1,3),![1, 0, 2, 10, 9, 8, 7, 6, 5, 4, 3]),
  ((1,4),![1, 0, 3, 2, 10, 9, 8, 7, 6, 5, 4]),
  ((1,5),![1, 0, 3, 4, 2, 10, 9, 8, 7, 6, 5]),
  ((1,6),![1, 0, 3, 4, 5, 2, 10, 9, 8, 7, 6]),
  ((1,7),![1, 0, 3, 4, 5, 6, 2, 10, 9, 8, 7]),
  ((1,8),![1, 0, 3, 4, 5, 6, 7, 2, 10, 9, 8]),
  ((1,9),![1, 0, 3, 4, 5, 6, 7, 8, 2, 10, 9]),
  ((1,10),![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  ((2,3),![2, 0, 1, 10, 9, 8, 7, 6, 5, 4, 3]),
  ((2,4),![2, 0, 3, 1, 10, 9, 8, 7, 6, 5, 4]),
  ((2,5),![2, 0, 3, 4, 1, 10, 9, 8, 7, 6, 5]),
  ((2,6),![2, 0, 3, 4, 5, 1, 10, 9, 8, 7, 6]),
  ((2,7),![2, 0, 3, 4, 5, 6, 1, 10, 9, 8, 7]),
  ((2,8),![2, 0, 3, 4, 5, 6, 7, 1, 10, 9, 8]),
  ((2,9),![2, 0, 3, 4, 5, 6, 7, 8, 1, 10, 9]),
  ((2,10),![2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  ((3,4),![3, 0, 1, 2, 10, 9, 8, 7, 6, 5, 4]),
  ((3,5),![3, 0, 1, 4, 2, 10, 9, 8, 7, 6, 5]),
  ((3,6),![3, 0, 1, 4, 5, 2, 10, 9, 8, 7, 6]),
  ((3,7),![3, 0, 1, 4, 5, 6, 2, 10, 9, 8, 7]),
  ((3,8),![3, 0, 1, 4, 5, 6, 7, 2, 10, 9, 8]),
  ((3,9),![3, 0, 1, 4, 5, 6, 7, 8, 2, 10, 9]),
  ((3,10),![3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  ((4,5),![4, 0, 1, 3, 2, 10, 9, 8, 7, 6, 5]),
  ((4,6),![4, 0, 3, 1, 5, 2, 10, 9, 8, 7, 6]),
  ((4,7),![4, 0, 3, 1, 5, 6, 2, 10, 9, 8, 7]),
  ((4,8),![4, 0, 3, 1, 5, 6, 7, 2, 10, 9, 8]),
  ((4,9),![4, 0, 3, 1, 5, 6, 7, 8, 2, 10, 9]),
  ((4,10),![4, 0, 1, 3, 2, 5, 6, 7, 8, 9, 10]),
  ((5,6),![5, 0, 1, 3, 4, 2, 10, 9, 8, 7, 6]),
  ((5,7),![5, 0, 3, 4, 1, 6, 2, 10, 9, 8, 7]),
  ((5,8),![5, 0, 3, 4, 1, 6, 7, 2, 10, 9, 8]),
  ((5,9),![5, 0, 3, 4, 1, 6, 7, 8, 2, 10, 9]),
  ((5,10),![5, 0, 1, 3, 4, 2, 6, 7, 8, 9, 10]),
  ((6,7),![6, 0, 1, 3, 4, 5, 2, 10, 9, 8, 7]),
  ((6,8),![6, 0, 3, 4, 5, 1, 7, 2, 10, 9, 8]),
  ((6,9),![6, 0, 3, 4, 5, 1, 7, 8, 2, 10, 9]),
  ((6,10),![6, 0, 1, 3, 4, 5, 2, 7, 8, 9, 10]),
  ((7,8),![7, 0, 1, 3, 4, 5, 6, 2, 10, 9, 8]),
  ((7,9),![7, 0, 3, 4, 5, 6, 1, 8, 2, 10, 9]),
  ((7,10),![7, 0, 1, 3, 4, 5, 6, 2, 8, 9, 10]),
  ((8,9),![8, 0, 1, 3, 4, 5, 6, 7, 2, 10, 9]),
  ((8,10),![8, 0, 1, 3, 4, 5, 6, 7, 2, 9, 10]),
  ((9,10),![9, 0, 1, 3, 4, 5, 6, 7, 8, 2, 10])
]

private theorem all_pairs : ∀ a b : Fin 11,a<b → matchesTen edge witnesses a b=true := by decide +kernel

private theorem budget : ∀ n : Fin 46,36≤n.val →
    55+ceiling (n.val-11)+(n.val-11)≤ceiling n.val := by decide +kernel

private theorem excludes_realized (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (labels : Fin 11→Fin n.val) (once : Function.Injective labels)
    (real : ∀ a b,edge a b=true → G.adj (labels a) (labels b)=true) : False := by
  classical
  have cap (v : Fin n.val) (hv : v∈outside labels) : (attachments G labels v).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · exact pair_forbidden G avoid edge labels once real witnesses a b (all_pairs a b before)
        v (outside_spec.mp hv) ⟨attached ha,attached hb⟩
    exact pair_forbidden G avoid edge labels once real witnesses b a (all_pairs b a after)
      v (outside_spec.mp hv) ⟨attached hb,attached ha⟩
  have total := Finset.sum_le_sum (s:=outside labels) (fun v hv=>cap v hv)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  obtain ⟨size,_⟩ := C12CliqueHereditaryCut.cut_budget n 11 (by omega) G minimal labels once
  rw [size] at total
  have internal : (G.induced labels once).edgeCount≤55 := by
    rw [←Graph.edgeCountIn_finRange]
    exact (G.induced labels once).edgeCountIn_le_pairBudget (List.finRange 11)
  exact (Nat.not_lt_of_ge total)
    (cut_with_inner n 11 (n.val-11) 55 (by omega) (budget n large) G minimal labels once internal)

theorem excludes (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (f : Fin 3→Fin n.val) (once : Function.Injective f)
    (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (w : Fin 8→Fin n.val) (wOnce : Function.Injective w)
    (apart : ∀ i j,w i≠f j) (join : ∀ i j,G.adj (w i) (f j)=true)
    (chain : ∀ i j : Fin 8,j.val=i.val+1 → G.adj (w i) (w j)=true) : False := by
  let label (i : Fin 11) : Fin n.val :=
    if h : i.val<3 then f ⟨i.val,h⟩ else w ⟨i.val-3,by have := i.isLt;omega⟩
  have left (i : Fin 11) (h : i.val<3) : label i=f ⟨i.val,h⟩ := dite_eq_left h
  have right (i : Fin 11) (h : ¬i.val<3) :
      label i=w ⟨i.val-3,by have := i.isLt;omega⟩ := dite_eq_right h
  have labelsOnce : Function.Injective label := by
    intro a b eq
    by_cases ha : a.val<3 <;> by_cases hb : b.val<3
    · rw [left a ha,left b hb] at eq
      exact Fin.ext (congrArg (fun i : Fin 3=>i.val) (once eq))
    · rw [left a ha,right b hb] at eq
      exact (apart _ _ eq.symm).elim
    · rw [right a ha,left b hb] at eq
      exact (apart _ _ eq).elim
    rw [right a ha,right b hb] at eq
    have same := congrArg (fun i : Fin 8=>i.val) (wOnce eq)
    change a.val-3=b.val-3 at same
    exact Fin.ext (by omega)
  apply excludes_realized n large G minimal avoid label labelsOnce
  intro a b witness
  obtain ⟨different,near⟩ := of_decide_eq_true witness
  by_cases ha : a.val<3 <;> by_cases hb : b.val<3
  · rw [left a ha,left b hb]
    exact clique _ _ (fun eq=>different (Fin.ext (congrArg (fun i : Fin 3=>i.val) eq)))
  · rw [left a ha,right b hb,G.symm]
    exact join _ _
  · rw [right a ha,left b hb]
    exact join _ _
  rw [right a ha,right b hb]
  rcases near with aSmall | bSmall | ahead | after
  · exact (ha aSmall).elim
  · exact (hb bSmall).elim
  · exact chain _ _ (by change b.val-3=(a.val-3)+1;omega)
  rw [G.symm]
  exact chain _ _ (by change a.val-3=(b.val-3)+1;omega)

#print axioms excludes

end Erdos556External.C12CompleteTriangleChain
