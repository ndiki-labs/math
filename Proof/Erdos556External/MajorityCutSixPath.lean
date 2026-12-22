module
import all Erdos556External.BipartiteSixPath
import all Erdos556External.CutEdgeBudget

/-! Private #556, Christian Hissibini. Actual six-edge paths from the
two-colour F-U cut of r85, uniform-tail forest construction. Neither
a majority colour, a core, nor a path is supplied. Part losses are
retained for the subsequent repeated extraction. -/
namespace Erdos556External.MajorityCutSixPath
open Erdos556 Erdos556Splices
set_option autoImplicit false

def cutGraph {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool) (c : Fin 3) : RamseyC9.Graph N where
  Adj x y := part x≠part y ∧ colour x y=c
  symmetric := fun h => ⟨Ne.symm h.1,(symmetric _ _).trans h.2⟩
  loopless := fun _ h => h.1 rfl

theorem deletion_budget_le (cutoff n : Nat) : RamseyC9.deletionBudget cutoff n≤cutoff*n := by
  induction n with
  | zero => simp [RamseyC9.deletionBudget]
  | succ n ih =>
    have low := Nat.min_le_left cutoff n
    rw [RamseyC9.deletionBudget,Nat.mul_succ]
    omega

theorem thirteen_product {a b : Nat} (left : 13≤a) (right : 13≤b) : 6*(a+b)<a*b := by
  have ae : a=(a-13)+13 := by omega
  have be : b=(b-13)+13 := by omega
  rw [ae,be]
  simp only [Nat.add_mul,Nat.mul_add]
  omega

private theorem row_partition {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green) (x : Fin N) (left : part x=true)
    (ys : List (Fin N)) (right : ∀ y∈ys,part y=false)
    (palette : ∀ y∈ys,colour x y=red ∨ colour x y=green) :
    (cutGraph colour symmetric part red).degreeIn ys x+
      (cutGraph colour symmetric part green).degreeIn ys x=ys.length := by
  classical
  induction ys with
  | nil => simp [RamseyC9.Graph.degreeIn]
  | cons y ys ih =>
    have next := ih (fun z hz => right z (List.mem_cons_of_mem y hz))
      (fun z hz => palette z (List.mem_cons_of_mem y hz))
    have side := right y (by simp)
    have colours := palette y (by simp)
    rcases colours with hr|hg
    · have ng : colour x y≠green := fun equal => different (hr.symm.trans equal)
      simpa [RamseyC9.Graph.degreeIn,List.countP_cons,cutGraph,left,side,hr,ng,different,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using congrArg Nat.succ next
    · have nr : colour x y≠red := fun equal => different (equal.symm.trans hg)
      simpa [RamseyC9.Graph.degreeIn,List.countP_cons,cutGraph,left,side,hg,nr,Ne.symm different,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using congrArg Nat.succ next

theorem actual_cut_partition {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green)
    (left right : List (Fin N))
    (leftPart : ∀ x∈left,part x=true) (rightPart : ∀ x∈right,part x=false)
    (palette : ∀ x∈left,∀ y∈right,colour x y=red ∨ colour x y=green) :
    (cutGraph colour symmetric part red).edgeCountIn (left++right)+
      (cutGraph colour symmetric part green).edgeCountIn (left++right)=left.length*right.length := by
  classical
  have independent (c : Fin 3) (xs : List (Fin N)) (b : Bool) (inside : ∀ x∈xs,part x=b) :
      (cutGraph colour symmetric part c).edgeCountIn xs=0 := by
    apply CutEdgeBudget.independent_edges_zero
    intro x hx y hy h
    exact h.1 ((inside x hx).trans (inside y hy).symm)
  rw [RamseyC9.Graph.edgeCountIn_append,RamseyC9.Graph.edgeCountIn_append,
    independent red left true leftPart,independent red right false rightPart,
    independent green left true leftPart,independent green right false rightPart]
  simp only [Nat.zero_add]
  induction left with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun z hz => leftPart z (List.mem_cons_of_mem x hz))
      (fun z hz y hy => palette z (List.mem_cons_of_mem x hz) y hy)
    have head := row_partition colour symmetric part red green different x (leftPart x (by simp))
      right rightPart (palette x (by simp))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem chain_colour {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool) (c : Fin 3)
    (vertices : List (Fin N))
    (chain : Chain (cutGraph colour symmetric part c).Adj vertices) :
    Chain (fun x y => colour x y=c) vertices := by
  induction chain with
  | nil => exact .nil
  | single x => exact .single x
  | cons adjacent _ ih => exact .cons adjacent.2 ih

/-- An actual majority-colour cut path with colour-prescribed endpoint
part, retaining support and removal budgets. All graph and finite-choice
premises are discharged from the actual cut and thirteen-per-part stock. -/
theorem recruit {N : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (part : Fin N → Bool)
    (red green : Fin 3) (different : red≠green)
    (left right : List (Fin N)) (distinct : (left++right).Nodup)
    (leftPart : ∀ x∈left,part x=true) (rightPart : ∀ x∈right,part x=false)
    (palette : ∀ x∈left,∀ y∈right,colour x y=red ∨ colour x y=green)
    (leftStock : 13≤left.length) (rightStock : 13≤right.length)
    (preferred : Fin 3 → Bool) :
    ∃ (c : Fin 3) (vertices : List (Fin N)) (start : Fin N),
      (c=red ∨ c=green) ∧ Simple (fun x y => colour x y=c) vertices ∧
      vertices.length=7 ∧ vertices.head?=some start ∧ part start=preferred c ∧
      vertices⊆left++right ∧
      (∀ b,(vertices.filter (fun x => decide (part x=b))).length≤4) ∧
      ∀ (i : Nat) (hi : i<vertices.length),
        part vertices[i]=(if i%2=0 then preferred c else !(preferred c)) := by
  have partition := actual_cut_partition colour symmetric part red green different left right leftPart rightPart palette
  have margin := thirteen_product leftStock rightStock
  have budget := deletion_budget_le 3 (left++right).length
  simp only [List.length_append] at budget
  have majority : ∃ c,(c=red ∨ c=green) ∧
      RamseyC9.deletionBudget 3 (left++right).length<(cutGraph colour symmetric part c).edgeCountIn (left++right) := by
    by_cases redMany : 3*(left.length+right.length)<(cutGraph colour symmetric part red).edgeCountIn (left++right)
    · exact ⟨red,Or.inl rfl,by simpa only [List.length_append] using lt_of_le_of_lt budget redMany⟩
    · refine ⟨green,Or.inr rfl,?_⟩
      simp only [List.length_append]
      omega
  obtain ⟨c,choice,surplus⟩ := majority
  obtain ⟨vertices,start,simple,size,first,correct,inside,loss,alternates⟩ := BipartiteSixPath.from_edge_surplus
    (cutGraph colour symmetric part c) part (fun _ _ h => h.1) (left++right) distinct surplus (preferred c)
  exact ⟨c,vertices,start,choice,⟨simple.1,chain_colour colour symmetric part c vertices simple.2⟩,
    size,first,correct,inside,loss,alternates⟩

#print axioms Erdos556External.MajorityCutSixPath.recruit
end Erdos556External.MajorityCutSixPath
