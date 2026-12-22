module
import all C46StockFiveLineCharge
import all Odd35StockSets
import all Odd36SixDetourRoutes
import all Odd36SixDetourMissing

namespace Erdos556External.C46StockSixDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixDetourPlans
open scoped BigOperators
set_option autoImplicit false
universe u

private structure StockPlan where
  lines : List (Fin 7)
  need : List (Fin 16)
  routes : List ((Fin 7 × Fin 7) × List (Option (Fin 7)))

private def StockPlan.row (D : StockPlan) (i : Fin 5) : Fin 7 :=
  D.lines[i.val]?.getD 0

private def StockPlan.plan (D : StockPlan) : Plan := ⟨fun _=>0,fun _=>0,0,0,D.need,D.routes⟩

def Allowed (h : Fin 7) : Prop := h=0 ∨ h=3

instance (h : Fin 7) : Decidable (Allowed h) := by unfold Allowed; infer_instance

private def AtWindow (D : StockPlan) (i j : Fin 5) : Prop :=
  ∃ h : Fin 7,Allowed h ∧ h.val≤(D.row i).val ∧ (D.row j).val≤h.val+3

private instance (D : StockPlan) (i j : Fin 5) : Decidable (AtWindow D i j) := by
  unfold AtWindow
  infer_instance

private def PairValid (D : StockPlan) (i j : Fin 5) : Prop :=
  match lookupRoute D.plan (D.row i) (D.row j) with
  | none => AtWindow D i j
  | some order => OrderValid D.plan (D.row i) (D.row j) order

private instance (D : StockPlan) (i j : Fin 5) : Decidable (PairValid D i j) := by
  unfold PairValid
  split <;> infer_instance

private def Valid (D : StockPlan) : Prop :=
  StrictMono D.row ∧ ∀ i j : Fin 5,i<j → PairValid D i j

private instance (D : StockPlan) : Decidable (Valid D) := by
  unfold Valid StrictMono
  infer_instance

private def catalog : List StockPlan := [
  ⟨[2, 3, 4, 5, 6], [7, 13], [((2,4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]), ((2,6), [some 0, some 1, some 4, some 5, some 3, some 2, none, some 6]), ((2,5), [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6])]⟩,
  ⟨[2, 3, 4, 5, 6], [8, 14], [((2,6), [some 0, some 1, some 5, some 4, some 3, some 2, none, some 6]), ((2,4), [some 0, some 1, some 5, some 4, none, some 2, some 3, some 6]), ((2,5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [6, 11], [((2,4), [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]), ((0,4), [some 0, none, some 4, some 3, some 1, some 2, some 5, some 6]), ((1,4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6])]⟩,
  ⟨[1, 3, 4, 5, 6], [2, 4, 12], [((1,6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]), ((1,4), [some 0, some 3, some 2, some 1, none, some 4, some 5, some 6]), ((1,5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6])]⟩,
  ⟨[1, 3, 4, 5, 6], [3, 13], [((1,6), [some 0, some 4, some 5, some 3, some 2, some 1, none, some 6]), ((1,4), [some 0, some 4, none, some 1, some 2, some 3, some 5, some 6]), ((1,5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 5], [2, 9, 15], [((0,5), [some 0, none, some 5, some 4, some 3, some 2, some 1, some 6]), ((1,5), [some 0, some 3, some 2, some 1, none, some 5, some 4, some 6]), ((2,5), [some 0, some 3, some 4, some 5, none, some 2, some 1, some 6])]⟩,
  ⟨[0, 1, 2, 3, 5], [6, 12], [((0,5), [some 0, none, some 5, some 4, some 3, some 1, some 2, some 6]), ((2,5), [some 0, some 1, some 3, some 4, some 5, none, some 2, some 6]), ((1,5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6])]⟩,
  ⟨[1, 3, 4, 5, 6], [4, 10, 14], [((1,6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]), ((1,5), [some 0, some 1, none, some 5, some 4, some 2, some 3, some 6]), ((1,4), [some 0, some 5, some 4, none, some 1, some 2, some 3, some 6])]⟩,
  ⟨[0, 1, 2, 3, 5], [3, 7, 9], [((0,5), [some 0, none, some 5, some 4, some 3, some 2, some 1, some 6]), ((2,5), [some 0, some 1, some 4, some 3, some 2, none, some 5, some 6]), ((1,5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [2, 8], [((2,4), [some 0, some 3, some 4, none, some 2, some 1, some 5, some 6]), ((0,4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6]), ((1,4), [some 0, some 3, some 2, some 1, none, some 4, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 5], [1, 7, 14], [((0,5), [some 0, none, some 5, some 4, some 1, some 2, some 3, some 6]), ((2,5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]), ((1,5), [some 0, some 2, some 1, none, some 5, some 4, some 3, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [1, 9, 13], [((0,4), [some 0, none, some 4, some 5, some 3, some 2, some 1, some 6]), ((2,4), [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]), ((1,4), [some 0, some 2, some 1, none, some 4, some 3, some 5, some 6])]⟩,
  ⟨[1, 3, 4, 5, 6], [2, 11, 12], [((1,6), [some 0, some 3, some 4, some 5, some 2, some 1, none, some 6]), ((1,4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]), ((1,5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6])]⟩,
  ⟨[2, 3, 4, 5, 6], [4, 6, 15], [((2,4), [some 0, some 1, some 3, some 2, none, some 4, some 5, some 6]), ((2,6), [some 0, some 5, some 4, some 3, some 1, some 2, none, some 6]), ((2,5), [some 0, some 1, some 3, some 2, none, some 5, some 4, some 6])]⟩,
  ⟨[1, 3, 4, 5, 6], [4, 11, 15], [((1,6), [some 0, some 5, some 4, some 3, some 2, some 1, none, some 6]), ((1,4), [some 0, some 1, none, some 4, some 3, some 2, some 5, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩,
  ⟨[0, 1, 2, 3, 5], [6, 10, 14], [((0,5), [some 0, none, some 5, some 4, some 2, some 1, some 3, some 6]), ((2,5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]), ((1,5), [some 0, some 1, none, some 5, some 4, some 2, some 3, some 6])]⟩,
  ⟨[0, 1, 2, 3, 5], [3, 9, 14], [((0,5), [some 0, none, some 5, some 4, some 3, some 2, some 1, some 6]), ((2,5), [some 0, some 1, some 2, none, some 5, some 4, some 3, some 6]), ((1,5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[1, 3, 4, 5, 6], [2, 10, 13], [((1,6), [some 0, some 3, some 5, some 4, some 2, some 1, none, some 6]), ((1,4), [some 0, some 3, some 2, some 1, none, some 4, some 5, some 6]), ((1,5), [some 0, some 3, some 4, some 2, some 1, none, some 5, some 6])]⟩
]

private def edges : List (Fin 16) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem edgeMem (e : Fin 16) (positive : e≠0) : e∈edges := by
  have cases : e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 ∨ e=14 ∨ e=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def Screen (M : Finset (Fin 16)) : Prop := 2*M.card+holes M 3≤15

private instance (M : Finset (Fin 16)) : Decidable (Screen M) := by unfold Screen; infer_instance

private def cost (e : Fin 16) : Nat := 2+if incidents 3 e then 1 else 0

private theorem positiveCost (e : Fin 16) : 0<cost e := by unfold cost; omega

private def hits (cap : Nat) (rules : List (List (Fin 16))) : Bool :=
  match rules with
  | [] => true
  | rule::rest =>
    rule.any fun e => if pay : cost e ≤ cap then
      hits (cap-cost e) (rest.filter (fun edgeList=> !(edgeList.contains e)))
      else false
termination_by cap
decreasing_by have := positiveCost e; omega

private theorem sumCost (M : Finset (Fin 16)) :
    (∑ e∈M,cost e)=2*M.card+holes M 3 := by
  unfold cost holes
  rw [Finset.sum_add_distrib, Finset.card_filter]
  simp [Nat.mul_comm]

private theorem hits_of_cover (cap : Nat) (rules : List (List (Fin 16)))
    (M : Finset (Fin 16)) (weighted : (∑ e∈M,cost e)≤cap)
    (cover : ∀ rule∈rules,∃ e∈rule,e∈M) : hits cap rules=true := by
  induction cap using Nat.strong_induction_on generalizing rules M with
  | ind cap ih =>
    cases rules with
    | nil => simp [hits]
    | cons rule rest =>
      obtain ⟨e,inRule,eM⟩ := cover rule List.mem_cons_self
      have keep := Finset.sum_erase_add M cost eM
      have pay : cost e≤cap := by omega
      have less : cap-cost e<cap := by have := positiveCost e; omega
      rw [hits]
      refine List.any_eq_true.mpr ⟨e,inRule,?_⟩
      rw [dif_pos pay]
      apply ih (cap-cost e) less _ (M.erase e) (by omega)
      intro row mem
      have filter := List.mem_filter.mp mem
      obtain ⟨f,inRow,fM⟩ := cover row (List.mem_cons_of_mem _ filter.1)
      have ne : f≠e := by
        intro eq
        subst f
        have absent := filter.2
        simp [inRow] at absent
      exact ⟨f,inRow,Finset.mem_erase.mpr ⟨ne,fM⟩⟩

private theorem choose (M : Finset (Fin 16)) (_positive : 0∉M) (_small : M.card≤7)
    (screen : Screen M) : ∃ D : StockPlan,Valid D ∧ ∀ e∈D.plan.need,e∉M := by
  classical
  by_contra absent
  have cover : ∀ rule∈catalog.map StockPlan.need,∃ e∈rule,e∈M := by
    intro rule inRules
    obtain ⟨D,inCat,rfl⟩ := List.mem_map.mp inRules
    have audit : (catalog.all fun D=>decide (Valid D))=true := by decide +kernel
    have valid := of_decide_eq_true (List.all_eq_true.mp audit D inCat)
    by_contra! none
    exact absent ⟨D,valid,none⟩
  have weighted : (∑ e∈M,cost e)≤15 := (sumCost M).symm ▸ screen
  have found := hits_of_cover 15 _ M weighted cover
  have blocked : hits 15 (catalog.map StockPlan.need)=false := by decide +kernel
  rw [blocked] at found
  contradiction

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ) (stock : 38≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd37SixDetourMissing.missing G Q).card≤7) (screen : Screen (Odd37SixDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 7,Allowed h → ∀ i j : Fin 7,i<j →
      h.val ≤ i.val → j.val≤h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  have positive : 0∉Odd37SixDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  obtain ⟨D,valid,free⟩ := choose (Odd37SixDetourMissing.missing G Q) positive small screen
  refine C46StockFiveLineCharge.impossible G minimum margin stock (q:=6) (by decide) P Q apart standard
    D.row valid.1.injective ?_
  intro i j ordered z w zi zj wi wj
  have checked := valid.2 i j ordered
  unfold PairValid at checked
  cases rule : lookupRoute D.plan (D.row i) (D.row j) with
  | none =>
    rw [rule] at checked
    obtain ⟨h,allowed,first,last⟩ := checked
    exact noRepeat h allowed _ _ (valid.1 ordered) first last z w zi zj wi wj
  | some route =>
    rw [rule] at checked
    exact (detour (Odd36SixDetourRoutes.insert G P Q apart D.plan free checked z zi zj)).elim

#print axioms impossible
end Erdos556External.C46StockSixDetourStock
