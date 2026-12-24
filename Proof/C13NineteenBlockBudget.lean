module
import all C13BicolourNineteenCircumference
import all Erdos556External.KopylovOdd
import all RamseyC9.BlockDecomposition
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Christian Hissibini, private. Budget the actual blocks of the dense
colour on nineteen vertices, in the first part of C13-BLOCK36-BRIDGES. -/
namespace Erdos556External.C13NineteenBlockBudget

open RamseyC9
open C13LongChordHole (isEdge)
set_option autoImplicit false

private theorem edgePairs19_length : (edgePairs 19).length=171 := by decide +kernel
private theorem edgePairs19_nodup : (edgePairs 19).Nodup := by decide +kernel

theorem dense_colour (colour : Erdos556.EdgeColouring 19) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (different : red≠green) (a b : Fin 19)
    (palette : ∀ u v,u≠v → ¬isEdge a b u v → colour u v=red ∨ colour u v=green) :
    85≤(colourGraph colour symm red).edgeCount ∨ 85≤(colourGraph colour symm green).edgeCount := by
  classical
  let paint (e : Fin 19 × Fin 19) := colour e.1 e.2
  let bad (e : Fin 19 × Fin 19) : Bool := decide (paint e≠red ∧ paint e≠green)
  let hole := if a<b then (a,b) else (b,a)
  have badBound : ((edgePairs 19).filter bad).length≤1 := by
    have one : (edgePairs 19).filter bad ⊆ [hole] := by
      intro e member
      have ord := edgePairs_lt_of_mem (List.mem_filter.mp member).1
      have missed : paint e≠red ∧ paint e≠green := of_decide_eq_true (List.mem_filter.mp member).2
      have hit : isEdge a b e.1 e.2 := by
        by_contra clear
        exact (palette e.1 e.2 (Fin.ne_of_lt ord) clear).elim missed.1 missed.2
      have eq : e=hole := by
        rcases hit with ⟨x,y⟩ | ⟨x,y⟩
        · have forward : a<b := x ▸ y ▸ ord
          simpa [hole,forward] using (Prod.ext x.symm y.symm : e=(a,b))
        · have reverse : ¬a<b := not_lt_of_ge (x ▸ y ▸ Fin.le_of_lt ord)
          simpa [hole,reverse] using (Prod.ext y.symm x.symm : e=(b,a))
      simpa using eq
    exact (List.Nodup.length_le_of_subset (edgePairs19_nodup.filter _)) one
  let count (c : Fin 3) (L : List (Fin 19 × Fin 19)) := L.countP fun e=>decide (paint e=c)
  have total (L : List (Fin 19 × Fin 19)) :
      count red L+count green L+(L.filter bad).length=L.length := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      by_cases r : paint e=red
      · simp [count,bad,r,different] at ih ⊢
        omega
      by_cases g : paint e=green
      · simp [count,bad,g,Ne.symm different] at ih ⊢
        omega
      simp [count,bad,r,g] at ih ⊢
      omega
  have edges (c : Fin 3) : (colourGraph colour symm c).edgeCount=count c (edgePairs 19) := by
    unfold Graph.edgeCount count
    apply List.countP_congr
    intro e mem
    simp [colourGraph,paint,Fin.ne_of_lt (edgePairs_lt_of_mem mem)]
  have all := total (edgePairs 19)
  rw [edgePairs19_length,←edges red,←edges green] at all
  omega

private theorem cap : ∀ s : Fin 20,(edgePairs s.val).length=s.val*(s.val-1)/2 := by decide +kernel

private theorem induced_short {n m : Nat} (G : Graph n) (B : VertexSubset n)
    (short : ¬G.HasCycleAtLeast m) : ¬(G.induced B.vertex).HasCycleAtLeast m := by
  rintro ⟨l,atLeast,f,inj,edges⟩
  exact short ⟨l,atLeast,B.vertex∘f,B.injective.comp inj,edges⟩

private theorem middle_budget : ∀ s : Fin 20,13≤s.val → s.val≤17 →
    2*max (Nat.choose 6 2+6*(s.val-6)) (Nat.choose 11 2+2*(s.val-12+1))+
      (20-s.val)*(19-s.val) ≤ 168 := by decide +kernel

private theorem sum_le_scale {α : Type} (L : List α) (w c : α→Nat) (k : Nat)
    (bounds : ∀ B∈L,2*w B≤k*c B) :
    2*(L.map w).sum≤k*(L.map c).sum := by
  induction L with
  | nil => simp
  | cons h L ih =>
    simpa only [List.map_cons,List.sum_cons,Nat.mul_add] using
      Nat.add_le_add (bounds h (by simp)) (ih (fun B mem=>bounds B (by simp [mem])))

private theorem member_le_sum {value : Nat} {terms : List Nat} (known : value∈terms) :
    value≤terms.sum := by
  induction terms with
  | nil => simp at known
  | cons term terms ih =>
    rcases List.mem_cons.mp known with same|tail
    · subst term
      simp only [List.sum_cons]
      omega
    have remaining := ih tail
    simp only [List.sum_cons]
    omega

theorem reduce (G : Graph 19) (dense : 85≤G.edgeCount) (short : ¬G.HasCycleAtLeast 13) :
    ∃ D : G.BlockDecomposition, ∃ B∈D.blocks,
      let H := G.induced B.vertex
      H.IsTwoConnected ∧ ((9≤B.order ∧ B.order≤12) ∨
        (18≤B.order ∧ 66+B.order≤H.edgeCount)) := by
  classical
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let cost (B : VertexSubset 19) := B.order-1
  let value (B : VertexSubset 19) := (G.induced B.vertex).edgeCount
  have room : (D.blocks.map cost).sum≤18 := D.vertex_budget
  have exactSum : (D.blocks.map value).sum=G.edgeCount := D.edge_sum.symm
  have capacity (B : VertexSubset 19) : 2*value B≤B.order*cost B := by
    have count : value B≤(edgePairs B.order).length := List.countP_le_length
    have h := cap ⟨B.order,by have := B.order_le; omega⟩
    change (edgePairs B.order).length=B.order*cost B/2 at h
    rw [h] at count
    omega
  obtain ⟨B,member,big⟩ : ∃ B∈D.blocks,9≤B.order := by
    by_contra! none
    have h := sum_le_scale D.blocks value cost 8 (fun B mem=>
      (capacity B).trans (Nat.mul_le_mul_right (cost B) (by have := none B mem;omega)))
    rw [exactSum] at h
    omega
  have upper := B.order_le
  have two := (D.connected B member).resolve_left (by omega)
  refine ⟨D,B,member,two,?_⟩
  by_cases low : B.order≤12
  · exact Or.inl ⟨big,low⟩
  let others := D.blocks.erase B
  have perm : (B::others).Perm D.blocks := (List.perm_cons_erase member).symm
  have costs := List.Perm.sum_eq (perm.map cost)
  have values := List.Perm.sum_eq (perm.map value)
  simp only [List.map_cons,List.sum_cons] at costs values
  have rest : (others.map cost).sum≤19-B.order := by
    change (B.order-1)+(others.map cost).sum=(D.blocks.map cost).sum at costs
    omega
  have cover : ∀ C∈others,C.order≤20-B.order := by
    intro C inside
    have incl := member_le_sum (List.mem_map_of_mem (f:=cost) inside)
    change C.order-1≤(others.map cost).sum at incl
    omega
  have tail := sum_le_scale others value cost (20-B.order)
    (fun C mem=>(capacity C).trans (Nat.mul_le_mul_right (cost C) (cover C mem)))
  have payment := tail.trans (Nat.mul_le_mul_left (20-B.order) rest)
  by_cases bigEnough : 18≤B.order
  · right
    refine ⟨bigEnough,?_⟩
    have smallTail : (20-B.order)*(19-B.order)=2*(19-B.order) := by
      rcases (show B.order=18 ∨ B.order=19 by omega) with h|h <;> rw [h]
    rw [smallTail] at payment
    rw [exactSum] at values
    change 66+B.order≤value B
    omega
  have localBound := Erdos556External.KopylovOdd.kopylov_odd (m:=6) (G.induced B.vertex)
    (by decide) (by omega) two (induced_short G B short)
  have limit := middle_budget ⟨B.order,by have := B.order_le;omega⟩ (by exact Nat.lt_of_not_ge low) (by exact Nat.le_of_lt_succ (Nat.lt_of_not_ge bigEnough))
  change 2*max (Nat.choose 6 2+6*(B.order-6)) (Nat.choose 11 2+2*(B.order-12+1))+
    (20-B.order)*(19-B.order)≤168 at limit
  have equality : B.order-2*6+1=B.order-12+1 := rfl
  simp only [show 2*6-1=11 by decide,equality] at localBound
  change value B≤_ at localBound
  rw [exactSum] at values
  omega

#print axioms dense_colour
#print axioms reduce
end Erdos556External.C13NineteenBlockBudget
