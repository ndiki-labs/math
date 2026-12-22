module
import all Erdos556External.ExteriorPotential
import all RamseyC9.ShortCircumference

/-! Private #556, Christian Hissibini.
Elementary cases of the exterior bound: complete-graph cap for orders
at most 2m, and the bipartite cap at all required orders. Only large,
non-bipartite, two-connected blocks remain in the scientific premise.
Brandt/Kopylov are still OPEN. Helpers support this named consumer only.
-/
namespace Erdos556External.ExteriorLargeBlocks

open RamseyC9 ExteriorBlockReduction ExteriorPotential
set_option autoImplicit false

private theorem complete_list_bound {n : Nat} (G : Graph n) (vertices : List (Fin n)) :
    G.edgeCountIn vertices ≤ Nat.choose vertices.length 2 := by
  induction vertices with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have degree : G.degreeIn xs x ≤ xs.length := List.countP_le_length
    have step : Nat.choose (xs.length+1) 2=xs.length+Nat.choose xs.length 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ xs.length 1
    change G.degreeIn xs x+G.edgeCountIn xs ≤ Nat.choose (xs.length+1) 2
    rw [step]
    exact Nat.add_le_add degree ih

private theorem complete_bound {n : Nat} (G : Graph n) : G.edgeCount ≤ Nat.choose n 2 := by
  have bound := complete_list_bound G (List.finRange n)
  simpa only [G.edgeCountIn_finRange,List.length_finRange] using bound

private theorem triangle_double (t : Nat) : 2*triangle t=t*(t+1) := by
  simpa only [triangle,Nat.choose_one_right,Nat.mul_comm] using (Nat.add_one_mul_choose_eq t 1).symm

private theorem quarter_pair (c t : Nat) (room : t ≤ c+1) :
    (c+1+t)*(c+1+t)/4 ≤ triangle c+triangle t := by
  let z := c+1-t
  have parts : t+z=c+1 := by omega
  have doubleC := triangle_double c
  have doubleT := triangle_double t
  have scaled : 4*(triangle c+triangle t)=2*(c*(c+1))+2*(t*(t+1)) := by
    calc
      _ = 2*(2*triangle c)+2*(2*triangle t) := by ring
      _ = _ := by rw [doubleC,doubleT]
  have square : c*(c+1)+(c+1)=(c+1)*(c+1) := by ring
  have polynomial : 2*(c*(c+1))+2*(t*(t+1))+2*(c+1)=
      (c+1+t)*(c+1+t)+z*z+2*t := by
    calc
      _ = 2*(c*(c+1)+(c+1))+2*(t*(t+1)) := by ring
      _ = 2*((c+1)*(c+1))+2*(t*(t+1)) := by rw [square]
      _ = _ := by rw [← parts];ring
  have nonnegative : 2*z ≤ z*z+1 := by
    by_cases small : z ≤ 1
    · rcases (show z=0 ∨ z=1 by omega) with hz | hz
      · simp only [hz];decide
      · simp only [hz];decide
    · have product := Nat.mul_le_mul_left z (show 2 ≤ z by omega)
      rw [Nat.mul_comm z 2] at product
      omega
  omega

private theorem budget_above {c t : Nat} (large : c ≤ t) :
    budget c t=triangle c+triangle (t-c) := by
  by_cases small : t ≤ c
  · have same : t=c := by omega
    simp [same,budget,triangle]
  · exact ite_eq_right small

private theorem quarter_budget {m p : Nat} (two : 2 ≤ m) (lower : 2*m ≤ p) (upper : p ≤ 4*m) :
    p*p/4 ≤ budget (2*m-1) (p-1) := by
  have index : 2*m-1 ≤ p-1 := by omega
  rw [budget_above index]
  have rest : p-1-(2*m-1)=p-2*m := by omega
  rw [rest]
  have sum : 2*m-1+1+(p-2*m)=p := by omega
  simpa only [sum] using quarter_pair (2*m-1) (p-2*m) (by omega)

private theorem small_budget {m p : Nat} (two : 2 ≤ m) (small : p ≤ 2*m) :
    Nat.choose p 2 ≤ budget (2*m-1) (p-1) := by
  rw [budget,ite_eq_left (by omega)]
  by_cases zero : p=0
  · simp [zero,triangle]
  · have same : p-1+1=p := by omega
    simp only [triangle,same,Nat.le_refl]

/-- Real exterior bound with the unresolved premise filtered down to
large non-bipartite two-connected graphs, with exact cycle avoidance. -/
theorem source_bound_from_large_nonbipartite {N m : Nat} (two : 2 ≤ m)
    (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (lower : 2*m ≤ exterior.length) (upper : exterior.length ≤ 4*m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (cycleFree : ¬ Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeBound : ∀ p,2*m+1 ≤ p → p ≤ exterior.length → ∀ H : Graph p,
      H.IsTwoConnected → ¬ H.Bipartite → ¬ ContainsExact H (2*m+1) →
      H.edgeCount ≤ budget (2*m-1) (p-1)) :
    (colourGraph colour symmetric c).edgeCountIn exterior ≤
      Nat.choose (2*m) 2+Nat.choose (exterior.length-2*m+1) 2 := by
  apply source_exterior_bound two exterior distinct lower upper colour symmetric c cycleFree
  intro p size H connected avoid
  by_cases small : p ≤ 2*m
  · exact Nat.le_trans (complete_bound H) (small_budget two small)
  · by_cases bip : H.Bipartite
    · exact Nat.le_trans (H.edgeCount_le_quarter_of_bipartite bip) (quarter_budget two (by omega) (by omega))
    · exact largeBound p (by omega) size H connected bip avoid

#check source_bound_from_large_nonbipartite
#print axioms source_bound_from_large_nonbipartite

end Erdos556External.ExteriorLargeBlocks
