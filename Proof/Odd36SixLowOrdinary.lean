module
public meta import Lean.PrivateName
import all Odd36SixDetourRoutes
import all Odd36SixDetourMissing

namespace Erdos556External.Odd36SixLowOrdinary

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd36SixDetourPlans
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

def hinges : List (Fin 16) := [1,6,7,8,9,10,11,12]

def chooseEnds (pair : Fin 3) : Fin 7×Fin 7 :=
  if pair=0 then (0,2) else if pair=1 then (0,3) else (1,3)

def thirdOK (pair : Fin 3) : Option (Fin 7) → Bool
  | none => true
  | some k =>
    let i := (chooseEnds pair).1
    let j := (chooseEnds pair).2
    decide (k≠i ∧ k.val+1≠i.val ∧ i.val+1≠k.val ∧ k≠j ∧ k.val+1≠j.val ∧ j.val+1≠k.val)

private structure Entry where
  left : Fin 7
  right : Fin 7
  need : List (Fin 16)
  order : List (Option (Fin 7))

private def Entry.plan (E : Entry) : Plan := ⟨fun _=>0,fun _=>0,0,0,E.need,[]⟩

private def catalog : List Entry := [
  ⟨0,2,[6],[some 0,none,some 2,some 1,some 3,some 4,some 5,some 6]⟩,
  ⟨1,3,[10],[some 0,some 1,none,some 3,some 2,some 4,some 5,some 6]⟩,
  ⟨0,3,[7],[some 0,none,some 3,some 2,some 1,some 4,some 5,some 6]⟩,
  ⟨0,2,[7, 8],[some 0,none,some 2,some 3,some 4,some 1,some 5,some 6]⟩,
  ⟨3,6,[11],[some 0,some 1,some 2,some 5,some 4,some 3,none,some 6]⟩,
  ⟨0,5,[9],[some 0,none,some 5,some 4,some 3,some 2,some 1,some 6]⟩,
  ⟨1,3,[1],[some 0,some 2,some 1,none,some 3,some 4,some 5,some 6]⟩,
  ⟨0,3,[6, 10],[some 0,none,some 3,some 1,some 2,some 4,some 5,some 6]⟩,
  ⟨0,2,[8, 9],[some 0,none,some 2,some 3,some 4,some 5,some 1,some 6]⟩,
  ⟨1,5,[12],[some 0,some 1,none,some 5,some 4,some 3,some 2,some 6]⟩
]

private def hits (pair : Fin 3) (third : Option (Fin 7)) (x : Fin 7) : Bool :=
  decide (x=(chooseEnds pair).1 ∨ x=(chooseEnds pair).2 ∨ third=some x)

private def wins (losses : List (Fin 16)) (pair : Fin 3) (third : Option (Fin 7))
    (E : Entry) : Bool :=
  (!(E.need.any fun e=>losses.contains e)) && hits pair third E.left && hits pair third E.right

def Border (losses : Finset (Fin 16)) (pair : Fin 3) (third : Option (Fin 7)) : Prop :=
  losses={6,8} ∧ pair=0 ∧ (third=some 4 ∨ third=some 6)

private instance (losses : Finset (Fin 16)) (pair : Fin 3) (third : Option (Fin 7)) :
    Decidable (Border losses pair third) := by unfold Border; infer_instance

macro "lowEnum%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd36SixDetourPlans name.getId))

private def checks (n : Nat) : Bool :=
  ((lowEnum% Erdos556External.Odd36SixDetourPlans.enumerate) n hinges).all fun row =>
    decide (∀ (pair : Fin 3) (third : Option (Fin 7)),
      thirdOK pair third=true → (third=none → row.toFinset=(∅ : Finset (Fin 16))) →
      Border row.toFinset pair third ∨ catalog.any (wins row pair third)=true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked : checks 0=true ∧ checks 1=true ∧ checks 2=true := by decide +kernel

noncomputable def Missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) : Finset (Fin 16) :=
  (Odd36SixDetourMissing.missing G Q).filter fun e => hinges.contains e

theorem size {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) :
    (Missing G Q).card+contacts Q (Q.vertex 1)+contacts Q (Q.vertex 2)≤12 := by
  classical
  let M := Odd36SixDetourMissing.missing G Q
  let A := M.filter (fun e=>incidents 1 e)
  let B := M.filter (fun e=>incidents 2 e)
  have cover : Missing G Q⊆A∪B := by
    intro e inMissing
    obtain ⟨mem,localEdge⟩ := Finset.mem_filter.mp inMissing
    have prove : ∀ e : Fin 16,hinges.contains e=true →
        incidents 1 e=true ∨ incidents 2 e=true := by decide +kernel
    rcases prove e localEdge with first|second
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨mem,first⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨mem,second⟩))
  have sub := Finset.card_le_card cover
  have union := Finset.card_union_le A B
  have one := Odd36SixDetourMissing.deficit G Q 1
  have two := Odd36SixDetourMissing.deficit G Q 2
  change contacts Q (Q.vertex 1)+A.card≤6 at one
  change contacts Q (Q.vertex 2)+B.card≤6 at two
  omega

theorem extend_or_border {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (w : Exterior P Q apart) (pair : Fin 3) (third : Option (Fin 7))
    (first : G.Adj (Q.vertex (chooseEnds pair).1) w.val.val)
    (last : G.Adj (Q.vertex (chooseEnds pair).2) w.val.val)
    (other : ∀ x,third=some x → G.Adj (Q.vertex x) w.val.val)
    (valid : thirdOK pair third=true) (small : (Missing G Q).card≤2)
    (none : third=none → Missing G Q=∅) :
    OutsideExtension P Q ∨ Border (Missing G Q) pair third := by
  classical
  let M := Missing G Q
  obtain ⟨row,inside,exactRow⟩ := (lowEnum% Erdos556External.Odd36SixDetourPlans.enumerate_covers)
    M.card hinges M rfl (fun e mem=>List.contains_iff_mem.mp (Finset.mem_filter.mp mem).2)
  change M.card≤2 at small
  have amount : M.card=0 ∨ M.card=1 ∨ M.card=2 := by omega
  have check : checks M.card=true := by
    rcases amount with n|n|n
    · simpa [n] using checked.1
    · simpa [n] using checked.2.1
    simpa [n] using checked.2.2
  have found := of_decide_eq_true (List.all_eq_true.mp check row inside)
  rcases found pair third valid (fun h=>exactRow.trans (none h)) with border|opened
  · change OutsideExtension P Q ∨ Border M pair third
    exact .inr (exactRow ▸ border)
  obtain ⟨E,inCat,entry⟩ := List.any_eq_true.mp opened
  have audit : (catalog.all fun e=>decide (OrderValid e.plan e.left e.right e.order ∧
      ∀ k∈e.need,hinges.contains k=true))=true := by decide +kernel
  have data := of_decide_eq_true (List.all_eq_true.mp audit E inCat)
  obtain ⟨⟨free,a⟩,b⟩ := Bool.and_eq_true_iff.mp entry |>.imp_left Bool.and_eq_true_iff.mp
  have allow (k : Fin 16) (needed : k∈E.plan.need) : k∉Odd37SixDetourMissing.missing G Q := by
    intro missing
    have mem : k∈M := Finset.mem_filter.mpr ⟨missing,data.2 k needed⟩
    have found : k∈row := by simpa [←exactRow] using mem
    simp only [Bool.not_eq_true',List.any_eq_false] at free
    exact free k needed (List.contains_iff_mem.mpr found)
  have reach (x : Fin 7) (hit : hits pair third x=true) : G.Adj (Q.vertex x) w.val.val := by
    rcases (of_decide_eq_true hit) with xLeft|xRight|thirdHit
    · exact xLeft.symm ▸ first
    · exact xRight.symm ▸ last
    exact other x thirdHit
  exact .inl (Odd36SixDetourRoutes.insert G P Q apart E.plan allow data.1 w
    (reach E.left a) (reach E.right b))

#print axioms extend_or_border
end Erdos556External.Odd36SixLowOrdinary
