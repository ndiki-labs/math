module
public meta import Lean.PrivateName
import all Odd29SixDetourStock9
import all Even21StrongFiveLineCharge
import all Odd27Strong13SixRecruitLeaf

namespace Erdos556External.Odd27Strong13SixDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixDetourPlans
open Odd29SixDetourStock9 (Allowed Screen)
open scoped BigOperators
set_option autoImplicit false
universe u

macro "odd29StockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd29SixDetourStock9 name.getId))

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ) (stock : 34≤δ) (long : 14≤p) (roof : p≤52)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd37SixDetourMissing.missing G Q).card≤11) (screen : Screen (Odd37SixDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 7,Allowed h → ∀ i j : Fin 7,i<j →
      h.val ≤ i.val → j.val ≤ h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  have positive : 0∉Odd37SixDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  by_cases exception : Odd29SixRecruitLeaf9.Listed (Odd37SixDetourMissing.missing G Q)
  · apply Odd27Strong13SixRecruitLeaf.exclude G minimum margin stock long roof P Q apart standard detour exception
    intro i j ordered near
    let h : Fin 7 := ⟨min i.val 3,by omega⟩
    have allowed : Allowed h := by change min i.val 3≤3; exact min_le_right ..
    have lower : h.val ≤ i.val := by change min i.val 3 ≤ i.val; exact min_le_left ..
    have upper : j.val ≤ h.val+3 := by change j.val ≤ min i.val 3+3; have t:=j.isLt; omega
    exact noRepeat h allowed i j ordered lower upper
  obtain ⟨D,valid,free⟩ := (odd29StockFact% Erdos556External.Odd29SixDetourStock9.choose) (Odd37SixDetourMissing.missing G Q) positive small screen exception
  let row := (odd29StockFact% Erdos556External.Odd29SixDetourStock9.StockPlan.row) D
  let plan := (odd29StockFact% Erdos556External.Odd29SixDetourStock9.StockPlan.plan) D
  refine Even21StrongFiveLineCharge.impossible G minimum (by omega) (by omega) (q:=6) (by decide) P Q apart standard
    row valid.1.injective ?_
  intro i j ordered z w zi zj wi wj
  have checked := valid.2 i j ordered
  change (match lookupRoute plan (row i) (row j) with
    | none => ∃ h : Fin 7,Allowed h ∧ h.val≤(row i).val ∧ (row j).val≤h.val+3
    | some route => OrderValid plan (row i) (row j) route) at checked
  cases rule : lookupRoute plan (row i) (row j) with
  | none =>
    rw [rule] at checked
    obtain ⟨h,allowed,first,last⟩ := checked
    exact noRepeat h allowed _ _ (valid.1 ordered) first last z w zi zj wi wj
  | some route =>
    rw [rule] at checked
    exact (detour (Odd36SixDetourRoutes.insert G P Q apart plan free checked z zi zj)).elim

#print axioms impossible
end Erdos556External.Odd27Strong13SixDetourStock
