module
import all C28ReachableCoveredBridge
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.C28TwoMoreBoundaryBridge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
set_option autoImplicit false
universe u

/-- In the exterior of a nonextendible path, a vertex outside the assigned rows
has a neighbor in an assigned row when the minimum degree pays for the path and
for every unassigned vertex. Connectivity then gives a one- or two-vertex bridge. -/
theorem find {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (P : Path G.Adj (p+1)) (absent : ¬Extends P)
    (left right : Outside P→Prop) (separate : ∀ z,left z → ¬right z)
    (crossing : ∃ a b,left a ∧ right b ∧ (GraphPathComponents.outsideGraph G P).Reachable a b)
    (positive : (p+2)/2<δ)
    (budget : (p+2)/2+Nat.card {z // ¬left z ∧ ¬right z}≤δ+2)
    (x y : Outside P) (different : x≠y)
    (missX : ¬left x ∧ ¬right x) (missY : ¬left y ∧ ¬right y)
    (isolated : ∀ z,¬left z → ¬right z → ¬G.Adj x.val z.val ∧ ¬G.Adj y.val z.val)
    (noCross : ∀ u v,left u → right v → ¬G.Adj u.val v.val)
    :
    (∃ a z b,left a ∧ (¬left z ∧ ¬right z) ∧ right b ∧ G.Adj a.val z.val ∧ G.Adj z.val b.val) ∨
    (∃ a z w b,left a ∧ (¬left z ∧ ¬right z) ∧ (¬left w ∧ ¬right w) ∧ right b ∧
      G.Adj a.val z.val ∧ G.Adj z.val w.val ∧ G.Adj w.val b.val) := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  have touched (z : Outside P) (noLeft : ¬left z) (noRight : ¬right z) :
      ∃ v,H.Adj z v ∧ (left v∨right v) := by
    by_contra! none
    let M := {v : Outside P // ¬left v ∧ ¬right v}
    let N := {v : Outside P // G.Adj z.val v.val}
    let send (v : N) : M := ⟨v.val,by
      have notAssigned := none v.val (show H.Adj z v.val from v.property)
      exact notAssigned⟩
    have enough := minimum z.val
    rw [degree_split P z.val] at enough
    change δ≤contacts P z.val+Fintype.card N at enough
    have capP := BicycleLengthBound.contacts_sparse G P absent z.val z.property
    have notTouching (v : N) : ¬left v.val ∧ ¬right v.val := (send v).property
    have except {a : Outside P} (gap : ∀ v : N,¬G.Adj a.val v.val.val) (same : z=a) : False := by
      have empty : IsEmpty N := ⟨fun v=>gap v (same ▸ v.property)⟩
      have count : Fintype.card N=0 := Fintype.card_eq_zero_iff.mpr empty
      omega
    by_cases sameX : z=x
    · exact except (fun v=>(isolated v.val (notTouching v).1 (notTouching v).2).1) sameX
    by_cases sameY : z=y
    · exact except (fun v=>(isolated v.val (notTouching v).1 (notTouching v).2).2) sameY
    let X : M := ⟨x,missX⟩
    let Y : M := ⟨y,missY⟩
    let Z : M := ⟨z,noLeft,noRight⟩
    let residual (i : Fin 3) : M := if i.val=0 then X else if i.val=1 then Y else Z
    have residualInj : Function.Injective residual := by
      intro i j same
      have equal := congrArg (fun t : M=>t.val) same
      fin_cases i <;> fin_cases j <;> simp [residual,X,Y,Z] at equal ⊢
      all_goals first | exact (different equal).elim | exact (different equal.symm).elim |
        exact (sameX equal).elim | exact (sameX equal.symm).elim | exact (sameY equal).elim | exact (sameY equal.symm).elim
    have apart (i : Fin 3) (v : N) : residual i≠send v := by
      intro eq
      have equal := congrArg (fun t : M=>t.val) eq
      fin_cases i
      · change x=v.val at equal
        exact (isolated z noLeft noRight).1 (by rw [equal]; exact v.property.symm)
      · change y=v.val at equal
        exact (isolated z noLeft noRight).2 (by rw [equal]; exact v.property.symm)
      change z=v.val at equal
      exact G.irrefl (equal.symm ▸ v.property)
    let encode : Fin 3 ⊕ N → M := Sum.elim residual send
    have injective : Function.Injective encode := by
      rintro (i|v) (j|w) equal
      · exact congrArg Sum.inl (residualInj equal)
      · exact (apart i w equal).elim
      · exact (apart j v equal.symm).elim
      exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : M=>t.val) equal))
    have capN := Fintype.card_le_of_injective encode injective
    rw [Fintype.card_sum,Fintype.card_fin] at capN
    have price : (p+2)/2+Fintype.card M≤δ+2 := by simpa only [Nat.card_eq_fintype_card] using budget
    omega
  exact C28ReachableCoveredBridge.exists_bridge H left right separate crossing
    touched noCross

#print axioms find
end Erdos556External.C28TwoMoreBoundaryBridge
