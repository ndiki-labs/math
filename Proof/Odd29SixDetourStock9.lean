module
import all Odd35StockSets
import all Odd29SixFiveLineCharge9
import all Odd36SixDetourRoutes
import all Odd36SixDetourMissing
import all Odd29SixRecruitLeaf9

namespace Erdos556External.Odd29SixDetourStock9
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
  ⟨[0, 1, 2, 3, 4], [6, 10, 13], [((0,4), [some 0, none, some 4, some 2, some 1, some 3, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 13, 15], [((1,5), [some 0, some 2, some 1, none, some 5, some 3, some 4, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 6, 15], [((1,5), [some 0, some 2, some 3, some 1, none, some 5, some 4, some 6])]⟩
]

private def edges : List (Fin 16) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private theorem edgeMem (e : Fin 16) (positive : e≠0) : e∈edges := by
  have cases : e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 ∨ e=8 ∨ e=9 ∨ e=10 ∨ e=11 ∨ e=12 ∨ e=13 ∨ e=14 ∨ e=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def windowSlot (h i : Fin 4) : Fin 7 := ⟨h.val+i.val,by have a:=h.isLt;have b:=i.isLt;omega⟩

def Screen (M : Finset (Fin 16)) : Prop :=
  2*M.card+holes M 3≤23 ∧ ∀ h : Fin 4,(∑ i : Fin 4,holes M (windowSlot h i))≤14

private instance (M : Finset (Fin 16)) : Decidable (Screen M) := by unfold Screen; infer_instance

private def cost (e : Fin 16) : Nat := 2+if incidents 3 e then 1 else 0

private theorem positiveCost (e : Fin 16) : 0<cost e := by unfold cost; omega

private def leafSearch (cap : Nat) (pool : List (Fin 16)) (chosen : Finset (Fin 16)) : Bool :=
  match pool with
  | [] => decide (Screen chosen ∧ ¬Odd29SixRecruitLeaf9.Listed chosen)
  | e::rest => leafSearch cap rest chosen ||
    (if cost e≤cap then leafSearch (cap-cost e) rest (insert e chosen) else false)

private theorem leafSearch_of_cover (cap : Nat) (pool : List (Fin 16)) (M chosen : Finset (Fin 16))
    (weighted : (∑ e∈M,cost e)≤cap) (inside : ∀ e∈M,e∈pool)
    (screen : Screen (chosen∪M)) (notLeaf : ¬Odd29SixRecruitLeaf9.Listed (chosen∪M)) :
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
    (screen : Screen (chosen∪M)) (none : ¬Odd29SixRecruitLeaf9.Listed (chosen∪M)) :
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

private abbrev Frame := Nat × List (List (Fin 16)) × Finset (Fin 16)

private def stepFrames (frame : Frame) : List Frame :=
  let ⟨cap,rules,chosen⟩ := frame
  match rules with
  | [] => [frame]
  | rule::rest => rule.filterMap fun e => if cost e≤cap then
      some ((cap-cost e),rest.filter (fun L=> !(L.contains e)),insert e chosen) else none

private def descend : Nat → List Frame → List Frame
  | 0, frames => frames
  | depth+1, frames => descend depth (frames.flatMap stepFrames)

private theorem hits_step (frame : Frame)
    (sub : ∀ f∈stepFrames frame,hits f.1 f.2.1 f.2.2=false) :
    hits frame.1 frame.2.1 frame.2.2=false := by
  obtain ⟨cap,rules,chosen⟩ := frame
  cases rules with
  | nil => exact sub ⟨cap,[],chosen⟩ (by simp [stepFrames])
  | cons rule rest =>
    rw [hits]
    apply List.any_eq_false.mpr
    intro e eRule
    by_cases pay : cost e≤cap
    · have mem : ⟨cap-cost e,rest.filter (fun L=> !(L.contains e)),insert e chosen⟩∈stepFrames ⟨cap,rule::rest,chosen⟩ := by
        unfold stepFrames
        exact List.mem_filterMap.mpr ⟨e,eRule,by simp [pay]⟩
      rw [dite_eq_left pay]
      have closed := sub _ mem
      change hits (cap-cost e) (rest.filter (fun L=> !(L.contains e))) (insert e chosen)=false at closed
      rw [closed]
      decide
    simp [pay]

private theorem hits_descend (depth : Nat) (frames : List Frame)
    (sub : ∀ f∈descend depth frames,hits f.1 f.2.1 f.2.2=false) :
    ∀ f∈frames,hits f.1 f.2.1 f.2.2=false := by
  induction depth generalizing frames with
  | zero => exact sub
  | succ j ih =>
    intro f mem
    apply hits_step f
    intro g entry
    exact ih (frames.flatMap stepFrames) sub g (List.mem_flatMap.mpr ⟨f,mem,entry⟩)

private def frame0 : Frame := (3, [[11, 15], [4, 15]], {1,2,3,6,7,8,9,10,12})
private theorem pass0 : hits frame0.1 frame0.2.1 frame0.2.2=false := by decide +kernel

private def frame1 : Frame := (2, [[11, 15], [4, 15]], {1,2,3,6,7,8,10,12,13})
private theorem pass1 : hits frame1.1 frame1.2.1 frame1.2.2=false := by decide +kernel

private def frame2 : Frame := (3, [[11, 15], [4, 15]], {1,2,3,6,7,8,9,10,12})
private theorem pass2 : hits frame2.1 frame2.2.1 frame2.2.2=false := by decide +kernel

private def frame3 : Frame := (2, [[11, 15], [4, 15], [1, 13, 15]], {2,3,6,7,8,9,10,12,14})
private theorem pass3 : hits frame3.1 frame3.2.1 frame3.2.2=false := by decide +kernel

private def frame4 : Frame := (4, [], {1,3,6,7,8,9,10,12,15})
private theorem pass4 : hits frame4.1 frame4.2.1 frame4.2.2=false := by decide +kernel

private def frame5 : Frame := (3, [], {1,3,6,7,8,10,12,13,15})
private theorem pass5 : hits frame5.1 frame5.2.1 frame5.2.2=false := by decide +kernel

private def frame6 : Frame := (4, [], {1,3,6,7,8,9,10,12,15})
private theorem pass6 : hits frame6.1 frame6.2.1 frame6.2.2=false := by decide +kernel

private def frame7 : Frame := (3, [], {3,6,7,8,9,10,12,14,15})
private theorem pass7 : hits frame7.1 frame7.2.1 frame7.2.2=false := by decide +kernel

private def frame8 : Frame := (2, [[11, 15], [4, 15]], {1,2,3,6,7,8,9,12,14})
private theorem pass8 : hits frame8.1 frame8.2.1 frame8.2.2=false := by decide +kernel

private def frame9 : Frame := (1, [[11, 15], [4, 15]], {1,2,3,6,7,8,12,13,14})
private theorem pass9 : hits frame9.1 frame9.2.1 frame9.2.2=false := by decide +kernel

private def frame10 : Frame := (2, [[4, 15], [1, 13, 15]], {2,3,6,7,8,9,11,12,14})
private theorem pass10 : hits frame10.1 frame10.2.1 frame10.2.2=false := by decide +kernel

private def frame11 : Frame := (2, [], {2,3,6,7,8,9,12,14,15})
private theorem pass11 : hits frame11.1 frame11.2.1 frame11.2.2=false := by decide +kernel

private def frame12 : Frame := (3, [[2, 10]], {1,3,6,7,8,9,12,14,15})
private theorem pass12 : hits frame12.1 frame12.2.1 frame12.2.2=false := by decide +kernel

private def frame13 : Frame := (2, [[2, 10]], {1,3,6,7,8,12,13,14,15})
private theorem pass13 : hits frame13.1 frame13.2.1 frame13.2.2=false := by decide +kernel

private def frame14 : Frame := (2, [], {2,3,6,7,8,9,12,14,15})
private theorem pass14 : hits frame14.1 frame14.2.1 frame14.2.2=false := by decide +kernel

private def frame15 : Frame := (3, [], {3,6,7,8,9,10,12,14,15})
private theorem pass15 : hits frame15.1 frame15.2.1 frame15.2.2=false := by decide +kernel

private def frame16 : Frame := (4, [[9, 13]], {1,2,3,4,7,8,10,11,12})
private theorem pass16 : hits frame16.1 frame16.2.1 frame16.2.2=false := by decide +kernel

private def frame17 : Frame := (3, [[9, 13], [4, 15]], {1,2,3,6,7,8,10,11,12})
private theorem pass17 : hits frame17.1 frame17.2.1 frame17.2.2=false := by decide +kernel

private def frame18 : Frame := (4, [[1, 14], [1, 13, 15], [1, 6, 15]], {2,3,4,7,8,9,10,11,12})
private theorem pass18 : hits frame18.1 frame18.2.1 frame18.2.2=false := by decide +kernel

private def frame19 : Frame := (3, [[1, 14], [4, 15], [1, 13, 15]], {2,3,6,7,8,9,10,11,12})
private theorem pass19 : hits frame19.1 frame19.2.1 frame19.2.2=false := by decide +kernel

private def frame20 : Frame := (5, [[9, 13]], {1,3,4,7,8,10,11,12,15})
private theorem pass20 : hits frame20.1 frame20.2.1 frame20.2.2=false := by decide +kernel

private def frame21 : Frame := (4, [[9, 13]], {1,3,6,7,8,10,11,12,15})
private theorem pass21 : hits frame21.1 frame21.2.1 frame21.2.2=false := by decide +kernel

private def frame22 : Frame := (5, [[1, 14]], {3,4,7,8,9,10,11,12,15})
private theorem pass22 : hits frame22.1 frame22.2.1 frame22.2.2=false := by decide +kernel

private def frame23 : Frame := (4, [[1, 14]], {3,6,7,8,9,10,11,12,15})
private theorem pass23 : hits frame23.1 frame23.2.1 frame23.2.2=false := by decide +kernel

private def frame24 : Frame := (3, [[9, 13], [6, 10, 13]], {1,2,3,4,7,8,11,12,14})
private theorem pass24 : hits frame24.1 frame24.2.1 frame24.2.2=false := by decide +kernel

private def frame25 : Frame := (2, [[9, 13], [4, 15]], {1,2,3,6,7,8,11,12,14})
private theorem pass25 : hits frame25.1 frame25.2.1 frame25.2.2=false := by decide +kernel

private def frame26 : Frame := (3, [[6, 10, 13], [1, 13, 15], [1, 6, 15]], {2,3,4,7,8,9,11,12,14})
private theorem pass26 : hits frame26.1 frame26.2.1 frame26.2.2=false := by decide +kernel

private def frame27 : Frame := (2, [[4, 15], [1, 13, 15]], {2,3,6,7,8,9,11,12,14})
private theorem pass27 : hits frame27.1 frame27.2.1 frame27.2.2=false := by decide +kernel

private def frame28 : Frame := (4, [[9, 13], [2, 10], [6, 10, 13]], {1,3,4,7,8,11,12,14,15})
private theorem pass28 : hits frame28.1 frame28.2.1 frame28.2.2=false := by decide +kernel

private def frame29 : Frame := (3, [[9, 13], [2, 10]], {1,3,6,7,8,11,12,14,15})
private theorem pass29 : hits frame29.1 frame29.2.1 frame29.2.2=false := by decide +kernel

private def frame30 : Frame := (4, [[2, 10], [6, 10, 13]], {3,4,7,8,9,11,12,14,15})
private theorem pass30 : hits frame30.1 frame30.2.1 frame30.2.2=false := by decide +kernel

private def frame31 : Frame := (3, [[2, 10]], {3,6,7,8,9,11,12,14,15})
private theorem pass31 : hits frame31.1 frame31.2.1 frame31.2.2=false := by decide +kernel

private def frame32 : Frame := (2, [[4, 15]], {1,2,3,6,8,10,11,12,13})
private theorem pass32 : hits frame32.1 frame32.2.1 frame32.2.2=false := by decide +kernel

private def frame33 : Frame := (2, [], {1,2,3,6,8,10,12,13,15})
private theorem pass33 : hits frame33.1 frame33.2.1 frame33.2.2=false := by decide +kernel

private def frame34 : Frame := (2, [[11, 15], [4, 15]], {1,2,3,6,8,9,10,12,13})
private theorem pass34 : hits frame34.1 frame34.2.1 frame34.2.2=false := by decide +kernel

private def frame35 : Frame := (1, [[11, 15], [1, 7], [4, 15]], {2,3,6,8,9,10,12,13,14})
private theorem pass35 : hits frame35.1 frame35.2.1 frame35.2.2=false := by decide +kernel

private def frame36 : Frame := (5, [], {1,3,6,8,10,12,13,15})
private theorem pass36 : hits frame36.1 frame36.2.1 frame36.2.2=false := by decide +kernel

private def frame37 : Frame := (3, [], {1,3,6,8,9,10,12,13,15})
private theorem pass37 : hits frame37.1 frame37.2.1 frame37.2.2=false := by decide +kernel

private def frame38 : Frame := (2, [[1, 7]], {3,6,8,9,10,12,13,14,15})
private theorem pass38 : hits frame38.1 frame38.2.1 frame38.2.2=false := by decide +kernel

private def frame39 : Frame := (1, [[4, 15]], {1,2,3,6,8,11,12,13,14})
private theorem pass39 : hits frame39.1 frame39.2.1 frame39.2.2=false := by decide +kernel

private def frame40 : Frame := (1, [], {1,2,3,6,8,12,13,14,15})
private theorem pass40 : hits frame40.1 frame40.2.1 frame40.2.2=false := by decide +kernel

private def frame41 : Frame := (1, [[1, 7], [4, 15]], {2,3,6,8,9,11,12,13,14})
private theorem pass41 : hits frame41.1 frame41.2.1 frame41.2.2=false := by decide +kernel

private def frame42 : Frame := (1, [[1, 7]], {2,3,6,8,9,12,13,14,15})
private theorem pass42 : hits frame42.1 frame42.2.1 frame42.2.2=false := by decide +kernel

private def frame43 : Frame := (1, [], {1,2,3,6,8,12,13,14,15})
private theorem pass43 : hits frame43.1 frame43.2.1 frame43.2.2=false := by decide +kernel

private def frame44 : Frame := (2, [], {1,3,6,8,10,12,13,14,15})
private theorem pass44 : hits frame44.1 frame44.2.1 frame44.2.2=false := by decide +kernel

private def frame45 : Frame := (1, [[1, 7]], {2,3,6,8,9,12,13,14,15})
private theorem pass45 : hits frame45.1 frame45.2.1 frame45.2.2=false := by decide +kernel

private def frame46 : Frame := (2, [[1, 7]], {3,6,8,9,10,12,13,14,15})
private theorem pass46 : hits frame46.1 frame46.2.1 frame46.2.2=false := by decide +kernel

private def frame47 : Frame := (3, [], {1,2,3,4,8,10,11,12,13})
private theorem pass47 : hits frame47.1 frame47.2.1 frame47.2.2=false := by decide +kernel

private def frame48 : Frame := (2, [[4, 15]], {1,2,3,6,8,10,11,12,13})
private theorem pass48 : hits frame48.1 frame48.2.1 frame48.2.2=false := by decide +kernel

private def frame49 : Frame := (3, [[1, 14], [1, 7], [1, 6, 15]], {2,3,4,8,9,10,11,12,13})
private theorem pass49 : hits frame49.1 frame49.2.1 frame49.2.2=false := by decide +kernel

private def frame50 : Frame := (2, [[1, 14], [1, 7], [4, 15]], {2,3,6,8,9,10,11,12,13})
private theorem pass50 : hits frame50.1 frame50.2.1 frame50.2.2=false := by decide +kernel

private def frame51 : Frame := (4, [], {1,3,4,8,10,11,12,13,15})
private theorem pass51 : hits frame51.1 frame51.2.1 frame51.2.2=false := by decide +kernel

private def frame52 : Frame := (3, [], {1,3,6,8,10,11,12,13,15})
private theorem pass52 : hits frame52.1 frame52.2.1 frame52.2.2=false := by decide +kernel

private def frame53 : Frame := (4, [[1, 14], [1, 7]], {3,4,8,9,10,11,12,13,15})
private theorem pass53 : hits frame53.1 frame53.2.1 frame53.2.2=false := by decide +kernel

private def frame54 : Frame := (3, [[1, 14], [1, 7]], {3,6,8,9,10,11,12,13,15})
private theorem pass54 : hits frame54.1 frame54.2.1 frame54.2.2=false := by decide +kernel

private def frame55 : Frame := (2, [], {1,2,3,4,8,11,12,13,14})
private theorem pass55 : hits frame55.1 frame55.2.1 frame55.2.2=false := by decide +kernel

private def frame56 : Frame := (1, [[4, 15]], {1,2,3,6,8,11,12,13,14})
private theorem pass56 : hits frame56.1 frame56.2.1 frame56.2.2=false := by decide +kernel

private def frame57 : Frame := (2, [[1, 7], [1, 6, 15]], {2,3,4,8,9,11,12,13,14})
private theorem pass57 : hits frame57.1 frame57.2.1 frame57.2.2=false := by decide +kernel

private def frame58 : Frame := (1, [[1, 7], [4, 15]], {2,3,6,8,9,11,12,13,14})
private theorem pass58 : hits frame58.1 frame58.2.1 frame58.2.2=false := by decide +kernel

private def frame59 : Frame := (3, [[2, 10]], {1,3,4,8,11,12,13,14,15})
private theorem pass59 : hits frame59.1 frame59.2.1 frame59.2.2=false := by decide +kernel

private def frame60 : Frame := (2, [[2, 10]], {1,3,6,8,11,12,13,14,15})
private theorem pass60 : hits frame60.1 frame60.2.1 frame60.2.2=false := by decide +kernel

private def frame61 : Frame := (3, [[2, 10], [1, 7]], {3,4,8,9,11,12,13,14,15})
private theorem pass61 : hits frame61.1 frame61.2.1 frame61.2.2=false := by decide +kernel

private def frame62 : Frame := (2, [[2, 10], [1, 7]], {3,6,8,9,11,12,13,14,15})
private theorem pass62 : hits frame62.1 frame62.2.1 frame62.2.2=false := by decide +kernel

private theorem blockedHits : hits 23 (catalog.map StockPlan.need) ∅=false := by
  let root : Frame := (23,catalog.map StockPlan.need,∅)
  have leaves : descend 9 [root]=[frame0,frame1,frame2,frame3,frame4,frame5,frame6,frame7,frame8,frame9,frame10,frame11,frame12,frame13,frame14,frame15,frame16,frame17,frame18,frame19,frame20,frame21,frame22,frame23,frame24,frame25,frame26,frame27,frame28,frame29,frame30,frame31,frame32,frame33,frame34,frame35,frame36,frame37,frame38,frame39,frame40,frame41,frame42,frame43,frame44,frame45,frame46,frame47,frame48,frame49,frame50,frame51,frame52,frame53,frame54,frame55,frame56,frame57,frame58,frame59,frame60,frame61,frame62] := by decide +kernel
  apply hits_descend 9 [root] _ root (by simp)
  intro f listed
  rw [leaves] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass27
  · exact pass28
  · exact pass29
  · exact pass30
  · exact pass31
  · exact pass32
  · exact pass33
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39
  · exact pass40
  · exact pass41
  · exact pass42
  · exact pass43
  · exact pass44
  · exact pass45
  · exact pass46
  · exact pass47
  · exact pass48
  · exact pass49
  · exact pass50
  · exact pass51
  · exact pass52
  · exact pass53
  · exact pass54
  · exact pass55
  · exact pass56
  · exact pass57
  · exact pass58
  · exact pass59
  · exact pass60
  · exact pass61
  · exact pass62

private theorem choose (M : Finset (Fin 16)) (positive : 0∉M) (_small : M.card≤11)
    (screen : Screen M) (none : ¬Odd29SixRecruitLeaf9.Listed M) : ∃ D : StockPlan,Valid D ∧ ∀ e∈D.plan.need,e∉M := by
  classical
  by_contra absent
  have cover : ∀ rule∈catalog.map StockPlan.need,∃ e∈rule,e∈M := by
    intro rule inRules
    obtain ⟨D,inCat,rfl⟩ := List.mem_map.mp inRules
    have audit : (catalog.all fun D=>decide (Valid D))=true := by decide +kernel
    have valid := of_decide_eq_true (List.all_eq_true.mp audit D inCat)
    by_contra! none
    exact absent ⟨D,valid,none⟩
  have weighted : (∑ e∈M,cost e)≤23 := (sumCost M).symm ▸ screen.1
  have found := hits_of_cover 23 _ M ∅ weighted cover (fun e h=>edgeMem e (fun eq=>positive (eq ▸ h)))
    (by simpa using screen) (by simpa using none)
  have blocked := blockedHits
  rw [blocked] at found
  contradiction

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ) (stock : 45≤δ) (roof : p≤56)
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
  · apply Odd29SixRecruitLeaf9.exclude G minimum margin stock roof P Q apart standard detour exception
    intro i j ordered near
    let h : Fin 7 := ⟨min i.val 3,by omega⟩
    have allowed : Allowed h := by change min i.val 3≤3; exact min_le_right ..
    have lower : h.val ≤ i.val := by change min i.val 3 ≤ i.val; exact min_le_left ..
    have upper : j.val ≤ h.val+3 := by change j.val ≤ min i.val 3+3; have t:=j.isLt; omega
    exact noRepeat h allowed i j ordered lower upper
  obtain ⟨D,valid,free⟩ := choose (Odd37SixDetourMissing.missing G Q) positive small screen exception
  refine Odd29SixFiveLineCharge9.impossible G minimum margin (by omega) (q:=6) (by decide) P Q apart standard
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
end Erdos556External.Odd29SixDetourStock9
