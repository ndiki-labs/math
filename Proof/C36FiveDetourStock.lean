module
public meta import Lean.PrivateName
import all Even20FiveDetourStock
import all CroppedUnorderedGapBudget
import all Odd34FiveGraph
import all C36FiveRecruitLeaf
import all Odd35StockSets
import all C38FiveLineCharge
import all Odd36FiveDetourRoutes


namespace Erdos556External.C36FiveDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36FiveDetourPlans
open Odd34FiveGraph (modelDegree total common)
open scoped BigOperators
set_option autoImplicit false
universe u

open Even20FiveDetourStock (Screen Allowed Tight Extra)

macro "c38FiveStockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20FiveDetourStock name.getId))

abbrev Leaves (M : Finset (Fin 11)) : Prop := C36FiveRecruitLeaf.Listed M ∨ Tight M ∨ Extra M

theorem impossible_or_leaf {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 5≤surplus) (stock : 34≤δ+surplus) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd36FiveDetourMissing.missing G Q).card≤8) (screen : Screen (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 6,Allowed h → ∀ i j : Fin 6,i<j →
      h.val ≤ i.val → j.val≤h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : Leaves (Odd36FiveDetourMissing.missing G Q) := by
  classical
  have positive : 0∉Odd36FiveDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  rcases (c38FiveStockFact% Erdos556External.Even20FiveDetourStock.choose) (Odd36FiveDetourMissing.missing G Q) positive small screen with ⟨D,valid,free⟩|parity
  · exfalso
    let row := (c38FiveStockFact% Erdos556External.Even20FiveDetourStock.StockPlan.row) D
    let plan := (c38FiveStockFact% Erdos556External.Even20FiveDetourStock.StockPlan.plan) D
    refine C38FiveLineCharge.impossible G minimum margin (q:=5) (by omega) long P Q apart standard
      row valid.1.injective ?_
    intro i j ordered z w zi zj wi wj
    have checked := valid.2 i j ordered
    change (match lookupRoute plan (row i) (row j) with
      | none => ∃ h : Fin 6,Allowed h ∧ h.val≤(row i).val ∧ (row j).val≤h.val+3
      | some route => OrderValid plan (row i) (row j) route) at checked
    cases rule : lookupRoute plan (row i) (row j) with
    | none =>
      rw [rule] at checked
      obtain ⟨h,allowed,first,last⟩ := checked
      exact noRepeat h allowed _ _ (valid.1 ordered) first last z w zi zj wi wj
    | some route =>
      rw [rule] at checked
      exact (detour (Odd36FiveDetourRoutes.insert G P Q apart plan free checked z zi zj)).elim

  exact parity

#print axioms impossible_or_leaf
end Erdos556External.C36FiveDetourStock
