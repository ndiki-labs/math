module
import all Odd35StockSets
import all Even22FiveLineCharge10
import all Odd36SixDetourRoutes
import all Odd36SixDetourMissing
import all Even22SixRecruitLeaf10

namespace Erdos556External.Even22SixDetourStock10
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

def Allowed (h : Fin 7) : Prop := h.val≤3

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
  ⟨[0, 1, 2, 3, 4], [8], [((0,4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [12], [((1,5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [3], [((1,5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [7, 13], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [6, 11], [((0,4), [some 0, none, some 4, some 3, some 1, some 2, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [10, 14], [((1,5), [some 0, some 1, none, some 5, some 4, some 2, some 3, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [2, 15], [((1,5), [some 0, some 3, some 2, some 1, none, some 5, some 4, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 9], [((1,5), [some 0, some 2, some 3, some 4, some 5, none, some 1, some 6])]⟩,
  ⟨[2, 3, 4, 5, 6], [4, 6], [((2,6), [some 0, some 5, some 4, some 3, some 1, some 2, none, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [9, 13], [((0,4), [some 0, none, some 4, some 5, some 3, some 2, some 1, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 14], [((1,5), [some 0, some 2, some 1, none, some 5, some 4, some 3, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [2, 10], [((1,5), [some 0, some 3, some 4, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [11, 15], [((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 7], [((1,5), [some 0, some 2, some 3, some 4, some 1, none, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [4, 15], [((1,5), [some 0, some 5, none, some 1, some 2, some 3, some 4, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [6, 10, 13], [((0,4), [some 0, none, some 4, some 2, some 1, some 3, some 5, some 6])]⟩
]
private def edges : List (Fin 16) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem edgeMem (e : Fin 16) (positive : e≠0) : e∈edges := by
  have cases : e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 ∨ e=14 ∨ e=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def windowSlot (h i : Fin 4) : Fin 7 := ⟨h.val+i.val,by have a:=h.isLt;have b:=i.isLt;omega⟩

def Screen (M : Finset (Fin 16)) : Prop :=
  2*M.card+holes M 3≤21 ∧ ∀ h : Fin 4,(∑ i : Fin 4,holes M (windowSlot h i))≤13

private instance (M : Finset (Fin 16)) : Decidable (Screen M) := by unfold Screen; infer_instance

private def cost (e : Fin 16) : Nat := 2+if incidents 3 e then 1 else 0

private theorem positiveCost (e : Fin 16) : 0<cost e := by unfold cost; omega

private def leafSearch (cap : Nat) (pool : List (Fin 16)) (chosen : Finset (Fin 16)) : Bool :=
  match pool with
  | [] => decide (Screen chosen ∧ ¬Even22SixRecruitLeaf10.Listed chosen)
  | e::rest => leafSearch cap rest chosen ||
    (if cost e≤cap then leafSearch (cap-cost e) rest (insert e chosen) else false)

private theorem leafSearch_of_cover (cap : Nat) (pool : List (Fin 16)) (M chosen : Finset (Fin 16))
    (weighted : (∑ e∈M,cost e)≤cap) (inside : ∀ e∈M,e∈pool)
    (screen : Screen (chosen∪M)) (notLeaf : ¬Even22SixRecruitLeaf10.Listed (chosen∪M)) :
    leafSearch cap pool chosen=true := by
  induction pool generalizing cap M chosen with
  | nil =>
    have empty : M=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e h=>by simpa using inside e h)
    simpa [leafSearch,empty] using decide_eq_true (And.intro screen notLeaf)
  | cons e rest ih =>
    rw [leafSearch,Bool.or_eq_true]
    by_cases seen : e∈M
    · right
      have sum := Finset.sum_erase_add M cost seen
      have fits : cost e≤cap := by omega
      rw [ite_eq_left fits]
      have union : insert e chosen ∪ M.erase e=chosen∪M := by
        ext f
        by_cases same : f=e
        · subst f
          simp [seen]
        simp [same]
      apply ih (cap-cost e) (M.erase e) (insert e chosen) (by omega)
      · intro f hf
        have data := Finset.mem_erase.mp hf
        exact (List.mem_cons.mp (inside f data.2)).resolve_left data.1
      · simpa only [union] using screen
      · simpa only [union] using notLeaf
    left
    exact ih cap M chosen weighted
      (fun f hf=>(List.mem_cons.mp (inside f hf)).resolve_left (fun eq=>seen (eq ▸ hf))) screen notLeaf

private def hits (cap : Nat) (rules : List (List (Fin 16))) (chosen : Finset (Fin 16)) : Bool :=
  match rules with
  | [] => leafSearch cap edges chosen
  | rule::rest =>
    rule.any fun e => if pay : cost e ≤ cap then
      hits (cap-cost e) (rest.filter (fun edgeList=> !(edgeList.contains e))) (insert e chosen)
      else false
termination_by cap
decreasing_by have := positiveCost e; omega

private theorem sumCost (M : Finset (Fin 16)) :
    (∑ e∈M,cost e)=2*M.card+holes M 3 := by
  unfold cost holes
  rw [Finset.sum_add_distrib, Finset.card_filter]
  simp [Nat.mul_comm]

private theorem hits_of_cover (cap : Nat) (rules : List (List (Fin 16)))
    (M chosen : Finset (Fin 16)) (weighted : (∑ e∈M,cost e)≤cap)
    (cover : ∀ rule∈rules,∃ e∈rule,e∈M) (pool : ∀ e∈M,e∈edges)
    (screen : Screen (chosen∪M)) (none : ¬Even22SixRecruitLeaf10.Listed (chosen∪M)) :
    hits cap rules chosen=true := by
  induction cap using Nat.strong_induction_on generalizing rules M chosen with
  | ind cap ih =>
    cases rules with
    | nil =>
      rw [hits]
      exact leafSearch_of_cover cap edges M chosen weighted pool screen none
    | cons rule rest =>
      obtain ⟨e,inRule,eM⟩ := cover rule List.mem_cons_self
      have keep := Finset.sum_erase_add M cost eM
      have pay : cost e≤cap := by omega
      have less : cap-cost e<cap := by have := positiveCost e; omega
      rw [hits]
      refine List.any_eq_true.mpr ⟨e,inRule,?_⟩
      rw [dite_eq_left pay]
      have eq : insert e chosen ∪ M.erase e=chosen∪M := by
        ext f
        by_cases same : f=e
        · subst f
          simp [eM]
        simp [same]
      apply ih (cap-cost e) less _ (M.erase e) (insert e chosen) (by omega)
      · intro row mem
        have filter := List.mem_filter.mp mem
        obtain ⟨f,inRow,fM⟩ := cover row (List.mem_cons_of_mem _ filter.1)
        have ne : f≠e := by
          intro eq
          subst f
          have absent := filter.2
          simp [inRow] at absent
        exact ⟨f,inRow,Finset.mem_erase.mpr ⟨ne,fM⟩⟩
      · exact fun e h=>pool e (Finset.mem_of_mem_erase h)
      · simpa only [eq] using screen
      · simpa only [eq] using none

private theorem choose (M : Finset (Fin 16)) (positive : 0∉M) (_small : M.card≤10)
    (screen : Screen M) (none : ¬Even22SixRecruitLeaf10.Listed M) : ∃ D : StockPlan,Valid D ∧ ∀ e∈D.plan.need,e∉M := by
  classical
  by_contra absent
  have cover : ∀ rule∈catalog.map StockPlan.need,∃ e∈rule,e∈M := by
    intro rule inRules
    obtain ⟨D,inCat,rfl⟩ := List.mem_map.mp inRules
    have audit : (catalog.all fun D=>decide (Valid D))=true := by decide +kernel
    have valid := of_decide_eq_true (List.all_eq_true.mp audit D inCat)
    by_contra! none
    exact absent ⟨D,valid,none⟩
  have weighted : (∑ e∈M,cost e)≤21 := (sumCost M).symm ▸ screen.1
  have found := hits_of_cover 21 _ M ∅ weighted cover (fun e h=>edgeMem e (fun eq=>positive (eq ▸ h)))
    (by simpa using screen) (by simpa using none)
  have blocked : hits 21 (catalog.map StockPlan.need) ∅=false := by decide +kernel
  rw [blocked] at found
  contradiction

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ) (stock : 35≤δ) (roof : p≤41)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd37SixDetourMissing.missing G Q).card≤10) (screen : Screen (Odd37SixDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 7,Allowed h → ∀ i j : Fin 7,i<j →
      h.val ≤ i.val → j.val ≤ h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  have positive : 0∉Odd37SixDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  by_cases exception : Even22SixRecruitLeaf10.Listed (Odd37SixDetourMissing.missing G Q)
  · apply Even22SixRecruitLeaf10.exclude G minimum margin stock roof P Q apart standard detour exception
    intro i j ordered near
    let h : Fin 7 := ⟨min i.val 3,by omega⟩
    have allowed : Allowed h := by change min i.val 3≤3; exact min_le_right ..
    have lower : h.val ≤ i.val := by change min i.val 3 ≤ i.val; exact min_le_left ..
    have upper : j.val ≤ h.val+3 := by change j.val ≤ min i.val 3+3; have t:=j.isLt; omega
    exact noRepeat h allowed i j ordered lower upper
  obtain ⟨D,valid,free⟩ := choose (Odd37SixDetourMissing.missing G Q) positive small screen exception
  refine Even22FiveLineCharge10.impossible G minimum margin (by omega) (q:=6) (by decide) P Q apart standard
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
end Erdos556External.Even22SixDetourStock10
