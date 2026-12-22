module
public meta import Lean.PrivateName
import all Odd36SixDetourScore
import all Odd36SixDetourMissing

namespace Erdos556External.Odd33SixRecruitExceptions
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open Odd36SixDetourPlans
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def left (i : Fin 4) : Fin 7 := ⟨i.val,by have := i.isLt;omega⟩
private def right (i : Fin 4) : Fin 7 := ⟨3+i.val,by have := i.isLt;omega⟩
def masks (i : Fin 3) : Finset (Fin 16) :=
  if i=0 then {1,3,6,8,10,12,13,15} else if i=1 then {1,3,4,8,10,11,12,13,15} else {1,3,6,7,8,9,10,12,15}

private def p0 : Plan := ⟨left,right,3,4,[7, 11],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,3),[some 0,none,some 3,some 2,some 1,some 4,some 5,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5,some 6]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5,some 6]),((3,6),[some 0,some 1,some 2,some 5,some 4,some 3,none,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 6])]⟩
private def p1 : Plan := ⟨left,right,3,4,[6, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5,some 6]),((0,3),[some 0,none,some 3,some 2,some 1,some 4,some 5,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5,some 6]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 6])]⟩
private def p2 : Plan := ⟨left,right,3,4,[11, 13],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5,some 6]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5,some 6]),((3,6),[some 0,some 1,some 2,some 5,some 4,some 3,none,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,6),[some 0,some 1,some 2,some 3,some 5,some 4,none,some 6]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 6])]⟩

private def plan (i : Fin 3) : Plan := if i=0 then p0 else if i=1 then p1 else p2

macro "six33Inc%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "six33Sum%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour `Erdos556External.Odd39SixDetour.sum_seven))

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (long : 10≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (pattern : ∃ k : Fin 3,Odd36SixDetourMissing.missing G Q=masks k)
    (noRepeat : ∀ i j : Fin 7,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  obtain ⟨k,eq⟩ := pattern
  let D := plan k
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let cp (i : Fin 7) := contacts P (Q.vertex i)
  let cq (i : Fin 7) := contacts Q (Q.vertex i)
  have verified : Valid D := by
    have checked : ∀ k : Fin 3,Valid (plan k) := by decide +kernel
    exact checked k
  have free : ∀ e∈D.need,e∉Odd37SixDetourMissing.missing G Q := by
    change ∀ e∈D.need,e∉Odd36SixDetourMissing.missing G Q
    rw [eq]
    have checked : ∀ k : Fin 3,∀ e∈(plan k).need,e∉masks k := by decide +kernel
    exact checked k
  have pairRepeat (side : Bool) (shape : AtWindow D side) (i j : Fin 4) (ordered : i<j) :
      ∀ z w : Z,
      G.Adj (Q.vertex (pick D side i)) z.val.val → G.Adj (Q.vertex (pick D side j)) z.val.val →
      G.Adj (Q.vertex (pick D side i)) w.val.val → G.Adj (Q.vertex (pick D side j)) w.val.val → z=w := by
    apply noRepeat _ _ (verified.1 side ordered)
    rcases shape with earlier|later
    · rw [earlier i,earlier j]
      omega
    rw [later i,later j]
    omega
  have bound (side : Bool) := (Odd36SixDetourScore.score G P Q apart D side verified free detour
    (pairRepeat side)).1
  let count (side : Bool) (i : Fin 4) :=
    Fintype.card {z : Z // G.Adj (Q.vertex (pick D side i)) z.val.val}
  have split (side : Bool) :
      4*δ≤(∑ i : Fin 4,cp (pick D side i))+(∑ i : Fin 4,cq (pick D side i))+
        (∑ i : Fin 4,count side i) := by
    let w (i : Fin 4) : Outside P := ⟨Q.vertex (pick D side i),fun j=>apart j (pick D side i)⟩
    have each (i : Fin 4) : δ≤cp (pick D side i)+cq (pick D side i)+count side i := by
      have bill := minimum (w i).val
      rw [ShortWindowDetours.two_path_degree_split G P Q apart (w i),exterior_rows G P Q apart w i] at bill
      exact bill
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun i _=>each i)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul] using sum
  have early := split false
  have late := split true
  have eScore := bound false
  have lScore := bound true
  have leftEq : pick D false=left := by
    have checked : ∀ k : Fin 3,∀ i : Fin 4,pick (plan k) false i=left i := by decide +kernel
    exact funext (checked k)
  have rightEq : pick D true=right := by
    have checked : ∀ k : Fin 3,∀ i : Fin 4,pick (plan k) true i=right i := by decide +kernel
    exact funext (checked k)
  rw [leftEq,Odd36SixDetourScore.sum_four,Odd36SixDetourScore.sum_four] at early
  rw [rightEq,Odd36SixDetourScore.sum_four,Odd36SixDetourScore.sum_four] at late
  change 4*δ≤(cp 0+cp 1+cp 2+cp 3)+(cq 0+cq 1+cq 2+cq 3)+(∑ i,count false i) at early
  change 4*δ≤(cp 3+cp 4+cp 5+cp 6)+(cq 3+cq 4+cq 5+cq 6)+(∑ i,count true i) at late
  have whole := contacts_total G P Q apart standard
  change (∑ i,cp i)≤p+7 at whole
  rw [six33Sum%] at whole
  have sparse := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3) (fun i=>apart i 3)
  change 2*cp 3≤p+2 at sparse
  have total := Odd36SixDetourMissing.card_exact G Q
  change 2*(Odd36SixDetourMissing.missing G Q).card+(∑ i : Fin 7,cq i)=42 at total
  rw [eq] at total
  have deficit := Odd36SixDetourMissing.deficit G Q 3
  change cq 3+holes (Odd36SixDetourMissing.missing G Q) 3≤6 at deficit
  rw [eq] at deficit
  have maskDegree : ∀ k : Fin 3, 2*(masks k).card+holes (masks k) 3≥18 := by decide +kernel
  have math := maskDegree k
  have weighted : (∑ i : Fin 7,cq i)+cq 3≤30 := by omega
  rw [six33Sum%] at weighted
  have loss : (residue D false).card+(residue D true).card≤4 := by
    have checked : ∀ k : Fin 3,(residue (plan k) false).card+(residue (plan k) true).card≤4 := by decide +kernel
    exact checked k
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  change (∑ i,count false i)≤Fintype.card Z+(residue D false).card at eScore
  change (∑ i,count true i)≤Fintype.card Z+(residue D true).card at lScore
  omega

#print axioms exclude
end Erdos556External.Odd33SixRecruitExceptions
