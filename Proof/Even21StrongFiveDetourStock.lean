module
public meta import Lean.PrivateName
import all Even21FiveDetourStock
import all Even21StrongFiveLineCharge

namespace Erdos556External.Even21StrongFiveDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36FiveDetourPlans
open Odd34FiveGraph (modelDegree total common)
open scoped BigOperators
set_option autoImplicit false
universe u

open Even21FiveDetourStock (Screen Allowed Leaves)

macro "fiveStockPrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even21FiveDetourStock name.getId.eraseMacroScopes))

local notation "stockRow" => (fiveStockPrior% Erdos556External.Even21FiveDetourStock.StockPlan.row)
local notation "stockPlan" => (fiveStockPrior% Erdos556External.Even21FiveDetourStock.StockPlan.plan)
local notation "stockWindow" => (fiveStockPrior% Erdos556External.Even21FiveDetourStock.AtWindow)

theorem impossible_or_leaf {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (stock : 32≤δ) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd36FiveDetourMissing.missing G Q).card≤8) (screen : Screen (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 6,Allowed h → ∀ i j : Fin 6,i<j →
      h.val ≤ i.val → j.val≤h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : Leaves (Odd36FiveDetourMissing.missing G Q) := by
  classical
  have positive : 0∉Odd36FiveDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  rcases (fiveStockPrior% Erdos556External.Even21FiveDetourStock.choose) (Odd36FiveDetourMissing.missing G Q) positive small screen with ⟨D,valid,free⟩|parity
  · exfalso
    refine Even21StrongFiveLineCharge.impossible G minimum margin stock (q:=5) (by decide) P Q apart standard
      (stockRow D) valid.1.injective ?_
    intro i j ordered z w zi zj wi wj
    have checked := valid.2 i j ordered
    change (match lookupRoute (stockPlan D) (stockRow D i) (stockRow D j) with
      | none => stockWindow D i j
      | some order => OrderValid (stockPlan D) (stockRow D i) (stockRow D j) order) at checked
    cases rule : lookupRoute (stockPlan D) ((stockRow D) i) ((stockRow D) j) with
    | none =>
      rw [rule] at checked
      obtain ⟨h,allowed,first,last⟩ := checked
      exact noRepeat h allowed _ _ (valid.1 ordered) first last z w zi zj wi wj
    | some route =>
      rw [rule] at checked
      exact (detour (Odd36FiveDetourRoutes.insert G P Q apart (stockPlan D) free checked z zi zj)).elim

  exact parity

#print axioms impossible_or_leaf
end Erdos556External.Even21StrongFiveDetourStock
