module
import all Erdos556External.OptimalCutIndices
import all Erdos556.TriangleFreeBound

/-! Private #556, Christian Hissibini. Structural weak-step bookkeeping.
Each weak step contributes its actual tail once; membership supplies the
literal step index needed by the two-cut lemma. No graph is enumerated.
-/
namespace Erdos556External.WeakTails

open Erdos556 Erdos556Splices OptimalWitnessOrder
universe u

noncomputable def weakOf {V : Type u} (strong : V → V → Prop) (x y : V) : Bool :=
  @decide (¬ strong x y) (Classical.propDecidable _)

theorem weakOf_symm {V : Type u} (strong : V → V → Prop)
    (symmetric : ∀ {x y},strong x y → strong y x) :
    ∀ x y,weakOf strong x y=weakOf strong y x := by
  classical
  intro x y
  apply Bool.eq_iff_iff.mpr
  simp only [weakOf,decide_eq_true_eq]
  exact ⟨fun h edge => h (symmetric edge),fun h edge => h (symmetric edge)⟩

def tails {V : Type u} (weak : V → V → Bool) : List V → List V
  | [] => []
  | [_] => []
  | x::y::xs => if weak x y then x::tails weak (y::xs) else tails weak (y::xs)

theorem tails_count {V : Type u} (weak : V → V → Bool) (vertices : List V) :
    (tails weak vertices).length=weakCount weak vertices := by
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => cases h : weak x y <;> simp [tails,weakCount,h,ih,Nat.add_comm]

theorem tails_sublist {V : Type u} (weak : V → V → Bool) (vertices : List V) :
    (tails weak vertices).Sublist vertices := by
  induction vertices with
  | nil => exact .refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact .cons _ (.refl _)
    | cons y ys =>
      cases h : weak x y
      · simpa [tails,h] using List.Sublist.cons x ih
      · simpa [tails,h] using List.Sublist.cons_cons x ih

theorem mem_tails_index {V : Type u} (weak : V → V → Bool) (vertices : List V)
    (u : V) (member : u ∈ tails weak vertices) :
    ∃ (i : Nat) (hi : i+1 < vertices.length), vertices[i]=u ∧ weak vertices[i] vertices[i+1]=true := by
  induction vertices with
  | nil => simp [tails] at member
  | cons x xs ih =>
    cases xs with
    | nil => simp [tails] at member
    | cons y ys =>
      have lift : u ∈ tails weak (y::ys) →
          ∃ (i : Nat) (hi : i+1 < (x::y::ys).length),
            (x::y::ys)[i]=u ∧ weak (x::y::ys)[i] (x::y::ys)[i+1]=true := by
        intro hu
        obtain ⟨i,hi,equal,weakStep⟩ := ih hu
        refine ⟨i+1,by simpa using Nat.succ_lt_succ hi,?_,?_⟩
        · exact equal
        · exact weakStep
      by_cases first : weak x y=true
      · have found : u=x ∨ u ∈ tails weak (y::ys) := by simpa only [tails,first,ite_true,List.mem_cons] using member
        rcases found with rfl | rest
        · exact ⟨0,by simp,rfl,first⟩
        · exact lift rest
      · apply lift
        simpa [tails,first] using member

theorem heads_nonadjacent {V : Type u} (edge strong : V → V → Prop)
    (edgeSymm : ∀ {x y},edge x y → edge y x)
    (strongSymm : ∀ {x y},strong x y → strong y x)
    (strongAllowed : ∀ {x y},strong x y → edge x y)
    (family : List V) (first last : V) (order : List V)
    (good : Good edge family first last order)
    (minimal : ∀ other,Good edge family first last other →
      weakCount (weakOf strong) order ≤ weakCount (weakOf strong) other)
    (i j : Nat) (hi : i+1 < order.length) (hj : j+1 < order.length) (different : i ≠ j)
    (weakOne : weakOf strong order[i] order[i+1]=true)
    (weakTwo : weakOf strong order[j] order[j+1]=true)
    (tailsStrong : strong order[i] order[j]) : ¬ edge order[i+1] order[j+1] := by
  classical
  have notWeak : weakOf strong order[i] order[j]=false := by simp [weakOf,tailsStrong]
  by_cases ordered : i < j
  · exact OptimalCutIndices.minimum_forbids_two_connections edge (weakOf strong)
      edgeSymm (weakOf_symm strong strongSymm) family first last order good minimal
      i j ordered hj weakOne weakTwo notWeak (strongAllowed tailsStrong)
  · have reverse : j < i := by omega
    intro connection
    exact OptimalCutIndices.minimum_forbids_two_connections edge (weakOf strong)
      edgeSymm (weakOf_symm strong strongSymm) family first last order good minimal
      j i reverse hi weakTwo weakOne (by simp [weakOf,strongSymm tailsStrong])
      (strongAllowed (strongSymm tailsStrong)) (edgeSymm connection)

#check tails_count
#print axioms tails_count
#check mem_tails_index
#print axioms mem_tails_index
#check heads_nonadjacent
#print axioms heads_nonadjacent

end Erdos556External.WeakTails
