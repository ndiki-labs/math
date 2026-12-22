module
import all RamseyC9.DegreePeeling
import all Erdos556.Statement

/-! Private #556, Christian Hissibini.
Count all actual unordered edges in three colours using degree sums.
For every colouring of K_(8m+1), recruit an actual colour with at least
ceil((32m^2+4m)/3) edges. No density assumption or cycle assumption.
-/
namespace Erdos556External.DominantColourDensity

open Erdos556

private theorem sum_three {V : Type u} (vertices : List V) (f g h : V → Nat) :
    (vertices.map f).sum+(vertices.map g).sum+(vertices.map h).sum=
      (vertices.map (fun x => f x+g x+h x)).sum := by
  induction vertices with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons] at ih ⊢; omega

theorem three_colour_degree {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (vertices : List (Fin N)) (x : Fin N) :
    (RamseyC9.colourGraph colour symmetric 0).degreeIn vertices x+
      (RamseyC9.colourGraph colour symmetric 1).degreeIn vertices x+
      (RamseyC9.colourGraph colour symmetric 2).degreeIn vertices x=
      vertices.countP (fun y => decide (x ≠ y)) := by
  classical
  induction vertices with
  | nil => rfl
  | cons y ys ih =>
    simp only [RamseyC9.Graph.degreeIn,List.countP_cons] at ih ⊢
    by_cases different : x ≠ y
    · have palette : colour x y=0 ∨ colour x y=1 ∨ colour x y=2 := by omega
      rcases palette with zero | one | two <;>
        simp_all [RamseyC9.colourGraph] <;> omega
    · simpa [RamseyC9.colourGraph,different] using ih

theorem distinct_other_count {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (x : Fin N) (member : x ∈ vertices) : vertices.countP (fun y => decide (x ≠ y))=vertices.length-1 := by
  classical
  have permutation := List.perm_cons_erase member
  have count := permutation.countP_eq (fun y => decide (x ≠ y))
  have tailCount : (vertices.erase x).countP (fun y => decide (x ≠ y))=(vertices.erase x).length := by
    apply List.countP_eq_length.mpr
    intro y hy
    have different : y ≠ x := (distinct.mem_erase_iff.mp hy).1
    exact decide_eq_true different.symm
  simp only [List.countP_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,Nat.zero_add] at count
  rw [tailCount,List.length_erase_of_mem member] at count
  exact count

theorem actual_edge_partition {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) :
    2*((RamseyC9.colourGraph colour symmetric 0).edgeCount+
      (RamseyC9.colourGraph colour symmetric 1).edgeCount+
      (RamseyC9.colourGraph colour symmetric 2).edgeCount)=N*(N-1) := by
  let all := List.finRange N
  let G := fun c : Fin 3 => RamseyC9.colourGraph colour symmetric c
  have each : ∀ x ∈ all,(G 0).degreeIn all x+(G 1).degreeIn all x+(G 2).degreeIn all x=N-1 := by
    intro x hx
    rw [three_colour_degree,distinct_other_count all (List.nodup_finRange N) x hx]
    simp [all]
  have rowSum := sum_three all ((G 0).degreeIn all) ((G 1).degreeIn all) ((G 2).degreeIn all)
  have constant : all.map (fun x => (G 0).degreeIn all x+(G 1).degreeIn all x+(G 2).degreeIn all x)=
      all.map (fun _ => N-1) := by
    apply List.map_congr_left
    intro x hx
    exact each x hx
  rw [constant] at rowSum
  change (all.map ((G 0).degreeIn all)).sum+(all.map ((G 1).degreeIn all)).sum+
    (all.map ((G 2).degreeIn all)).sum=(all.map (Function.const (Fin N) (N-1))).sum at rowSum
  rw [List.map_const,List.sum_replicate_nat] at rowSum
  have zero := (G 0).degree_sum all
  have one := (G 1).degree_sum all
  have two := (G 2).degree_sum all
  rw [(G 0).edgeCountIn_finRange] at zero
  rw [(G 1).edgeCountIn_finRange] at one
  rw [(G 2).edgeCountIn_finRange] at two
  have size : all.length=N := List.length_finRange
  rw [size] at rowSum
  change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=N*(N-1)
  omega

theorem recruit_dominant_colour (m : Nat) (colour : EdgeColouring (8*m+1))
    (symmetric : ∀ x y,colour x y=colour y x) :
    ∃ c : Fin 3,(32*m*m+4*m+2)/3 ≤ (RamseyC9.colourGraph colour symmetric c).edgeCount := by
  let G := fun c : Fin 3 => RamseyC9.colourGraph colour symmetric c
  have partition := actual_edge_partition colour symmetric
  change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=(8*m+1)*(8*m+1-1) at partition
  have square : (8*m)*(8*m)=64*(m*m) := by
    change (8*m)*(8*m)=(8*8)*(m*m)
    ac_rfl
  have total : (G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount=32*m*m+4*m := by
    rw [show 8*m+1-1=8*m by omega,Nat.add_mul,Nat.one_mul,square] at partition
    simp only [Nat.mul_assoc] at partition ⊢
    omega
  by_cases zero : (32*m*m+4*m+2)/3 ≤ (G 0).edgeCount
  · exact ⟨0,zero⟩
  by_cases one : (32*m*m+4*m+2)/3 ≤ (G 1).edgeCount
  · exact ⟨1,one⟩
  refine ⟨2,?_⟩
  change (32*m*m+4*m+2)/3 ≤ (G 2).edgeCount
  omega

#check three_colour_degree
#print axioms three_colour_degree
#check distinct_other_count
#print axioms distinct_other_count
#check actual_edge_partition
#print axioms actual_edge_partition
#check recruit_dominant_colour
#print axioms recruit_dominant_colour

end Erdos556External.DominantColourDensity
