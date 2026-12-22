module
public meta import Lean.PrivateName
import all C34SixCoreCharge
import all Odd29SixDetourStock9
import all C36FiveLineCharge
import all C34SixLineCharge
import all C34SixRecruitLeaf
import all C36SixStockSmall
import all C36SixMissingCharge

namespace Erdos556External.C34SixDetourStock

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd29SixDetourStock9 (Allowed Screen)
open Odd36SixDetourPlans
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "historicalSixStock%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd29SixDetourStock9 name.getId))

private def WindowRestriction {V : Type u} {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) : Prop :=
  ∀ h : Fin 7,Allowed h → ∀ i j : Fin 7,i<j →
    h.val ≤ i.val → j.val ≤ h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w

private theorem repel {V : Type u} [Fintype V] {p k : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (noRepeat : WindowRestriction P Q apart)
    (row : Fin k→Fin 7) (ordered : StrictMono row) (plan : Plan)
    (free : ∀ e∈plan.need,e∉Odd37SixDetourMissing.missing G Q)
    (witness : ∀ i j : Fin k,i<j →
      match lookupRoute plan (row i) (row j) with
      | none => ∃ h : Fin 7,Allowed h ∧ h.val≤(row i).val ∧ (row j).val≤h.val+3
      | some route => OrderValid plan (row i) (row j) route) :
    ∀ i j : Fin k,i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex (row i)) z.val.val → G.Adj (Q.vertex (row j)) z.val.val →
      G.Adj (Q.vertex (row i)) w.val.val → G.Adj (Q.vertex (row j)) w.val.val → z=w := by
  intro i j order z w zi zj wi wj
  have checked := witness i j order
  cases route : lookupRoute plan (row i) (row j) with
  | none =>
    rw [route] at checked
    obtain ⟨h,allowed,first,last⟩ := checked
    exact noRepeat h allowed _ _ (ordered order) first last z w zi zj wi wj
  | some path =>
    rw [route] at checked
    exact (detour (Odd36SixDetourRoutes.insert G P Q apart plan free checked z zi zj)).elim

private theorem payFive {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 30≤δ+surplus) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (noRepeat : WindowRestriction P Q apart)
    (row : Fin 5→Fin 7) (ordered : StrictMono row) (plan : Plan)
    (free : ∀ e∈plan.need,e∉Odd37SixDetourMissing.missing G Q)
    (witness : ∀ i j : Fin 5,i<j →
      match lookupRoute plan (row i) (row j) with
      | none => ∃ h : Fin 7,Allowed h ∧ h.val≤(row i).val ∧ (row j).val≤h.val+3
      | some route => OrderValid plan (row i) (row j) route)
    (holes : 3≤∑ i : Fin 5,Odd36SixDetourPlans.holes (Odd36SixDetourMissing.missing G Q) (row i)) :
    False := by
  apply C34SixCoreCharge.impossible G minimum margin stock long P Q apart standard detour row ordered
  · intro i j order z zi zj
    have checked := witness i j order
    cases eq : lookupRoute plan (row i) (row j) with
    | none =>
      rw [eq] at checked
      obtain ⟨h,_,low,high⟩ := checked
      omega
    | some route =>
      rw [eq] at checked
      exact (detour (Odd36SixDetourRoutes.insert G P Q apart plan free checked z zi zj)).elim
  · have payments := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
      (fun i _ => Odd36SixDetourMissing.deficit G Q (row i))
    rw [Finset.sum_add_distrib] at payments
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at payments
    omega
  exact repel G P Q apart detour noRepeat row ordered plan free witness

theorem impossible {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (floor : 5≤surplus) (degreeFloor : 24≤δ) (stock : 30≤δ+surplus) (long : 14≤p) (roof : p≤31)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd37SixDetourMissing.missing G Q).card≤11) (screen : Screen (Odd37SixDetourMissing.missing G Q))
    (noRepeat : WindowRestriction P Q apart) : False := by
  classical
  let M := Odd37SixDetourMissing.missing G Q
  have positive : 0∉M := Odd36SixDetourMissing.positive G Q
  by_cases exception : Odd29SixRecruitLeaf9.Listed M
  · apply C34SixRecruitLeaf.exclude G minimum margin floor degreeFloor stock long roof P Q apart standard detour exception
    intro i j ordered near
    let h : Fin 7 := ⟨min i.val 3,by omega⟩
    have allowed : Allowed h := by change min i.val 3≤3; exact min_le_right ..
    have lower : h.val ≤ i.val := by change min i.val 3 ≤ i.val; exact min_le_left ..
    have upper : j.val ≤ h.val+3 := by change j.val≤min i.val 3+3; have t:=j.isLt;omega
    exact noRepeat h allowed i j ordered lower upper
  by_cases smallMask : M.card≤3
  · rcases C36SixStockSmall.choose M positive smallMask with ⟨D,valid,free,saved⟩|⟨D,valid,free⟩
    · exact payFive G minimum margin stock long P Q apart standard detour noRepeat D.row valid.1
        D.plan free valid.2 saved
    exact C34SixLineCharge.impossible G minimum margin degreeFloor floor P Q apart standard
      D.row valid.1.injective (repel G P Q apart detour noRepeat D.row valid.1 D.plan free valid.2)
  obtain ⟨D,valid,free⟩ := (historicalSixStock% Erdos556External.Odd29SixDetourStock9.choose)
    M positive small screen exception
  let row := (historicalSixStock% Erdos556External.Odd29SixDetourStock9.StockPlan.row) D
  let plan := (historicalSixStock% Erdos556External.Odd29SixDetourStock9.StockPlan.plan) D
  exact payFive G minimum margin stock long P Q apart standard detour noRepeat row valid.1 plan free valid.2
    (C36SixMissingCharge.three positive (by omega) row valid.1.injective)

#print axioms impossible
end Erdos556External.C34SixDetourStock
