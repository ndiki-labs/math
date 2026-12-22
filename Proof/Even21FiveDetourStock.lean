module
import all CroppedUnorderedGapBudget
import all Odd34FiveGraph
import all Even21FiveRecruitLeaf
import all Odd35StockSets
import all Even21FiveLineCharge7
import all Odd36FiveDetourRoutes


namespace Erdos556External.Even21FiveDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36FiveDetourPlans
open Odd34FiveGraph (modelDegree total common)
open scoped BigOperators
set_option autoImplicit false
universe u

def Screen (M : Finset (Fin 11)) : Prop :=
  10≤modelDegree M 0+modelDegree M 1+modelDegree M 2+modelDegree M 3 ∧
  10≤modelDegree M 1+modelDegree M 2+modelDegree M 3+modelDegree M 4 ∧
  10≤modelDegree M 2+modelDegree M 3+modelDegree M 4+modelDegree M 5 ∧
  20≤total M+modelDegree M 2+modelDegree M 3 ∧
  (common M → 23≤total M+modelDegree M 2+modelDegree M 3) ∧
  (¬common M → modelDegree M 2+modelDegree M 3≤6)

instance (M : Finset (Fin 11)) : Decidable (Screen M) := by unfold Screen; infer_instance


private structure StockPlan where
  lines : List (Fin 6)
  need : List (Fin 11)
  routes : List ((Fin 6 × Fin 6) × List (Option (Fin 6)))

private def StockPlan.row (D : StockPlan) (i : Fin 5) : Fin 6 :=
  D.lines[i.val]?.getD 0

private def StockPlan.plan (D : StockPlan) : Plan := ⟨fun _=>0,fun _=>0,0,0,0,D.need,D.routes⟩

def Allowed (h : Fin 6) : Prop := h.val≤2

instance (h : Fin 6) : Decidable (Allowed h) := by unfold Allowed; infer_instance

private def AtWindow (D : StockPlan) (i j : Fin 5) : Prop :=
  ∃ h : Fin 6,Allowed h ∧ h.val≤(D.row i).val ∧ (D.row j).val≤h.val+3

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
  ⟨[0, 1, 2, 3, 4], [7], [((0,4), [some 0, none, some 4, some 3, some 2, some 1, some 5])]⟩,
  ⟨[1, 2, 3, 4, 5], [3], [((1,5), [some 0, some 4, some 3, some 2, some 1, none, some 5])]⟩,
  ⟨[0, 1, 2, 3, 4], [6, 10], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5])]⟩,
  ⟨[0, 1, 2, 3, 4], [5, 9], [((0,4), [some 0, none, some 4, some 3, some 1, some 2, some 5])]⟩,
  ⟨[1, 2, 3, 4, 5], [2, 8], [((1,5), [some 0, some 3, some 4, some 2, some 1, none, some 5])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 6], [((1,5), [some 0, some 2, some 3, some 4, some 1, none, some 5])]⟩,
  ⟨[0, 1, 2, 3, 4], [5, 8, 10], [((0,4), [some 0, none, some 4, some 2, some 1, some 3, some 5])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 5, 8], [((1,5), [some 0, some 2, some 4, some 3, some 1, none, some 5])]⟩
]

private def edges : List (Fin 11) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private theorem edgeMem (e : Fin 11) (positive : e≠0) : e∈edges := by
  have cases : e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def Tight (M : Finset (Fin 11)) : Prop :=
  M={2,3,5,6,7,8,9} ∨ M={2,3,4,5,6,7,8,9}

instance (M : Finset (Fin 11)) : Decidable (Tight M) := by unfold Tight; infer_instance

def Extra (M : Finset (Fin 11)) : Prop := M={1,2,3,7,9,10}

instance (M : Finset (Fin 11)) : Decidable (Extra M) := by unfold Extra;infer_instance

def Leaves (M : Finset (Fin 11)) : Prop := Even21FiveRecruitLeaf.Listed M ∨ Tight M ∨ Extra M

instance (M : Finset (Fin 11)) : Decidable (Leaves M) := by unfold Leaves; infer_instance

private def checks (n : Fin 9) : Bool :=
  (Odd35StockSets.enumerate n.val edges).all fun row=>
    catalog.any (fun D=> !(D.need.any (fun e=>row.contains e))) || decide (¬Screen row.toFinset ∨ Leaves row.toFinset)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem checked (n : Fin 9) : checks n=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem choose (M : Finset (Fin 11)) (positive : 0∉M) (small : M.card≤8)
    (screen : Screen M) :
    (∃ D : StockPlan,Valid D ∧ ∀ e∈D.plan.need,e∉M) ∨ Leaves M := by
  by_cases exactParity : Leaves M
  · exact .inr exactParity
  left
  obtain ⟨row,listed,theRow⟩ := Odd35StockSets.covers M.card edges M rfl
    (fun e h=>edgeMem e (fun eq=>positive (eq ▸ h)))
  have found := List.all_eq_true.mp (checked ⟨M.card,by omega⟩) row listed
  simp only [Bool.or_eq_true,decide_eq_true_eq,theRow] at found
  obtain ⟨D,mem,free⟩ := List.any_eq_true.mp (found.resolve_right (fun no=>no.elim (fun notScreen=>notScreen screen) exactParity))
  have audit : (catalog.all fun D=>decide (Valid D))=true := by decide +kernel
  refine ⟨D,of_decide_eq_true (List.all_eq_true.mp audit D mem),?_⟩
  intro e needed gone
  have inRow : e∈row := by simpa [←theRow] using gone
  have conflict : D.need.any (fun e=>row.contains e)=true :=
    List.any_eq_true.mpr ⟨e,needed,List.contains_iff_mem.mpr inRow⟩
  rw [conflict] at free
  cases free

theorem impossible_or_leaf {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+7≤4*δ) (stock : 36≤δ) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd36FiveDetourMissing.missing G Q).card≤8) (screen : Screen (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 6,Allowed h → ∀ i j : Fin 6,i<j →
      h.val ≤ i.val → j.val≤h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : Leaves (Odd36FiveDetourMissing.missing G Q) := by
  classical
  have positive : 0∉Odd36FiveDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  rcases choose (Odd36FiveDetourMissing.missing G Q) positive small screen with ⟨D,valid,free⟩|parity
  · exfalso
    refine Even21FiveLineCharge7.impossible G minimum margin stock (q:=5) (by decide) P Q apart standard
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
      exact (detour (Odd36FiveDetourRoutes.insert G P Q apart D.plan free checked z zi zj)).elim

  exact parity

#print axioms impossible_or_leaf
end Erdos556External.Even21FiveDetourStock
