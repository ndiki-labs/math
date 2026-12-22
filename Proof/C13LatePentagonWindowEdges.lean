module
public meta import Lean.PrivateName
import all C13PathsOnDisjointSets
import all C13TerminalPentagonAnchors
import all C13PentagonPairTerminalCut
import all C13RimCutContacts
import Mathlib.Data.Fintype.Pi

/-! Christian Hissibini, private. Two terminal endpoints carrying double
attachments to different pentagons force every edge of the rim cut to
join the middle vertices of those attachment pairs. -/
namespace Erdos556External.C13LatePentagonWindowEdges

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13PentagonAlignment
open C12ShortCircumference (relation)
open C13PathsOnDisjointSets (On connect closes)
open C13RimCutContacts (count)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "lateTerminalPairRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonEightContacts name.getId))

abbrev middle (a : Fin 5) : Fin 5 := a

private abbrev Arc (a b : Fin 5) (d : Nat) : Prop :=
  cycleStep a d=b ∨ cycleStep b d=a

private def Witness (a b u v : Fin 5) (l : Fin 8) : Prop :=
  ∃ x y k h : Fin 5,x∈pair a ∧ y∈pair b ∧ Arc x u k.val ∧ Arc v y h.val ∧
    k.val+h.val+l.val+3=13

private instance (a b u v : Fin 5) (l : Fin 8) : Decidable (Witness a b u v l) := by
  unfold Witness Arc
  infer_instance

private theorem fits_arcs :
    ∀ a b u v : Fin 5,∀ l : Fin 8,l.val=6 →
      ¬(u=middle a ∧ v=middle b) → Witness a b u v l := by decide +kernel

private theorem closes_from_cut {n m l : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pFree : Disjoint (Set.range P.vertices) (Set.range F))
    (qFree : Disjoint (Set.range Q.vertices) (Set.range F))
    {x y : Fin m} (returnPath : (relation (G.induced F F.injective)).SimplePath l x y)
    (length : l=6) {a b u v : Fin 5}
    (pTouches : pair a=touches P (F x)) (qTouches : pair b=touches Q (F y))
    (edge : (relation G).Adj (P.vertices u) (Q.vertices v))
    (usable : ¬(u=middle a ∧ v=middle b)) : G.ContainsCycle 13 := by
  have room : l<8 := by omega
  obtain ⟨i,j,k,h,hi,hj,firstTurn,lastTurn,total⟩ :=
    fits_arcs a b u v ⟨l,room⟩ length usable
  obtain ⟨first⟩ := C13PathsOnDisjointSets.rim G P k.isLt firstTurn
  obtain ⟨last⟩ := C13PathsOnDisjointSets.rim G Q h.isLt lastTurn
  let centre := connect first last apart edge
  rw [pTouches] at hi
  rw [qTouches] at hj
  let terminal : On (relation G) l (F y) (F x) (Set.range F) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective returnPath.reverse,fun t=>⟨returnPath.reverse.vertex t,rfl⟩⟩
  have fresh : Disjoint (Set.range P.vertices ∪ Set.range Q.vertices) (Set.range F) := by
    rw [Set.disjoint_union_left]
    exact ⟨pFree,qFree⟩
  let joined := connect centre terminal fresh ((touches_iff Q _ _).mp hj)
  have close : (relation G).Adj (F x) (P.vertices i) := (relation G).symmetric ((touches_iff P _ _).mp hi)
  have conclusion := closes G joined close
  have exactLength : (k.val+1+h.val)+1+l+1=13 := by change k.val+h.val+l+3=13 at total;omega
  rwa [exactLength] at conclusion

private theorem at_six {n m l : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pFree : Disjoint (Set.range P.vertices) (Set.range F))
    (qFree : Disjoint (Set.range Q.vertices) (Set.range F))
    {x y : Fin m} (returnPath : (relation (G.induced F F.injective)).SimplePath l x y)
    (length : l=6) (left : (touches P (F x)).card=2) (right : (touches Q (F y)).card=2) :
    count P Q≤1 := by
  classical
  have xFresh : outside P (F x) := fun i equal=>Set.disjoint_left.mp pFree ⟨i,equal⟩ ⟨x,rfl⟩
  have yFresh : outside Q (F y) := fun i equal=>Set.disjoint_left.mp qFree ⟨i,equal⟩ ⟨y,rfl⟩
  obtain ⟨a,ha⟩ := (lateTerminalPairRow% Erdos556External.C13PentagonEightContacts.row_pair) G P short xFresh left
  obtain ⟨b,hb⟩ := (lateTerminalPairRow% Erdos556External.C13PentagonEightContacts.row_pair) G Q short yFresh right
  have single {u v : Fin 5} (edge : (relation G).Adj (P.vertices u) (Q.vertices v)) :
      u=middle a ∧ v=middle b := by
    by_contra bad
    exact avoid (closes_from_cut G P Q F apart pFree qFree returnPath length ha hb edge bad)
  have within (u : Fin 5) : touches Q (P.vertices u)⊆{middle b} := by
    intro v hv
    have hv' := (relation G).symmetric ((touches_iff Q _ _).mp hv)
    exact Finset.mem_singleton.mpr (single hv').2
  have without (u : Fin 5) (neq : u≠middle a) : touches Q (P.vertices u)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hv' := (relation G).symmetric ((touches_iff Q _ _).mp hv)
    exact neq (single hv').1
  unfold count
  have charge (u : Fin 5) : (touches Q (P.vertices u)).card≤ if u=middle a then 1 else 0 := by
    by_cases now : u=middle a
    · have h := Finset.card_le_card (within u)
      simpa [now] using h
    simp [now,without u now]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>charge i)
  have paid : (Finset.univ : Finset (Fin 5)).filter (fun u=>u=middle a)={middle a} := by
    ext i
    simp
  rw [←Finset.sum_filter,paid] at total
  simpa using total

theorem at_most_one {n m l : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pFree : Disjoint (Set.range P.vertices) (Set.range F))
    (qFree : Disjoint (Set.range Q.vertices) (Set.range F))
    {x y : Fin m} (returnPath : (relation (G.induced F F.injective)).SimplePath l x y)
    (length : l=4 ∨ l=6 ∨ l=7) (left : (touches P (F x)).card=2) (right : (touches Q (F y)).card=2) :
    count P Q≤1 := by
  rcases length with h|h|h
  · exact C13PentagonPairTerminalCut.at_most_one G P Q F short avoid apart pFree qFree
      returnPath (Or.inl h) left right
  · exact at_six G P Q F short avoid apart pFree qFree returnPath h left right
  exact C13PentagonPairTerminalCut.at_most_one G P Q F short avoid apart pFree qFree
    returnPath (Or.inr h) left right

macro "lateAnchorWindow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalPentagonAnchors name.getId))

private theorem arc_two : ∀ a b : Fin 5, ∃ i∈pair a,∃ j∈pair b,Arc j i 2 := by
  decide +kernel

theorem disjoint_double {n m l : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (clean : Disjoint (Set.range P.vertices) (Set.range F))
    {x y : Fin m} (route : (relation (G.induced F F.injective)).SimplePath l x y)
    (length : l=8 ∨ l=9) (px : (touches P (F x)).card=2) (py : (touches P (F y)).card=2) :
    G.ContainsCycle 13 := by
  rcases length with rfl|rfl
  · exact C13PentagonEightContacts.closes G P F short clean px py route
  have fresh (z : Fin m) : outside P (F z) := fun j eq=>
    Set.disjoint_left.mp clean ⟨j,eq⟩ ⟨z,rfl⟩
  obtain ⟨a,ha⟩ := (lateTerminalPairRow% Erdos556External.C13PentagonEightContacts.row_pair) G P short (fresh x) px
  obtain ⟨b,hb⟩ := (lateTerminalPairRow% Erdos556External.C13PentagonEightContacts.row_pair) G P short (fresh y) py
  obtain ⟨i,hi,j,hj,turn⟩ := arc_two a b
  rw [ha] at hi
  rw [hb] at hj
  exact (lateAnchorWindow% Erdos556External.C13TerminalPentagonAnchors.with_return) G P F clean route
    ((touches_iff P _ _).mp hi) ((touches_iff P _ _).mp hj) turn (by decide) (by decide)

#print axioms at_most_one
#print axioms disjoint_double
end Erdos556External.C13LatePentagonWindowEdges
