module
public meta import Lean.PrivateName
import all Odd28TriangleFanBudgetFar10
import all Odd33TriangleDouble9
import all Odd34TriangleFourRecruit10

namespace Erdos556External.Odd28TriangleFarDetour10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c57FarFourSets%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension
    `Erdos556External.TwoPathExtension.four_sets_bound))

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ) (pathLong : 52≤p)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (qlo : 3≤q) (qhi : q≤6) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_contra! refused
  obtain ⟨noStandard,noDetour⟩ := refused
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A := firstRows T 0 qlo
  let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  have members (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    Fintype.card_of_subtype _ (by simp [S])
  have has (r : Fin 4) (z : Z) (hit : z∈S r) : row r z := (Finset.mem_filter.mp hit).2
  have near (r s : Fin 4) (step : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z mem
    obtain ⟨one,two⟩ := Finset.mem_inter.mp mem
    exact consecutive_disjoint G P Q apart noDetour 0 qlo r s step z ⟨has r z one,has s z two⟩
  have sparse (r s : Fin 4) (gap : r.val+1<s.val) : (S r∩S s).card≤1 := by
    by_contra! many
    let C := {z : Z // z∈S r∩S s}
    have size : Fintype.card C=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨pick⟩ : Nonempty (Fin 2 ↪ C) := Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin,size];omega)
    let fan : FourRowNonconsecutive.Witnesses row 2 :=
      ⟨r,s,gap,fun a=>(pick a).val,fun _ _ eq=>pick.injective (Subtype.ext eq),
        fun a=>has r _ (Finset.mem_inter.mp (pick a).property).1,
        fun a=>has s _ (Finset.mem_inter.mp (pick a).property).2⟩
    obtain ⟨bill,_⟩ := Odd28TriangleFanBudgetFar10.cover G minimum margin pathLong free
      P Q apart noStandard noDetour 0 qlo fan
    have one := Odd33TriangleDouble9.charge_one G Q (fan.vertices 0).val.val free
    have two := Odd33TriangleDouble9.charge_one G Q (fan.vertices 1).val.val free
    have mid := Odd34TriangleFourRecruit10.pair_bound G free Q (Q.step ⟨1,by omega⟩)
    change contacts Q (Q.vertex ⟨1,by omega⟩)+contacts Q (Q.vertex ⟨2,by omega⟩)≤q+1 at mid
    change q+14≤contacts Q (fan.vertices 0).val.val+contacts Q (fan.vertices 1).val.val+
      contacts Q (Q.vertex ⟨1,by omega⟩)+contacts Q (Q.vertex ⟨2,by omega⟩) at bill
    omega
  have a := near 0 1 (by decide)
  have b := near 1 2 (by decide)
  have c := near 2 3 (by decide)
  have d := sparse 0 2 (by decide)
  have e := sparse 0 3 (by decide)
  have f := sparse 1 3 (by decide)
  have unionSize := Finset.card_le_univ (((S 0∪S 1)∪S 2)∪S 3)
  have ledger := (c57FarFourSets%) (S 0) (S 1) (S 2) (S 3)
  have out : (S 0).card+(S 1).card+(S 2).card+(S 3).card≤Fintype.card Z+3 := by omega
  let E := Q.window (D:=3) ⟨0,by omega⟩
  have eApart : ∀ i j,P.vertex i≠E.vertex j := fun i j=>apart i _
  have total := OddDiagonalGapBudget.total G P E eApart noStandard
  have onP : fourSum (fun r=>contacts P (A r).val)+11≤p+4 := by
    have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    have same (r : Fin 4) : E.vertex r=(A r).val := rfl
    have exactBound : fourSum (fun r=>contacts P (A r).val)+(p+3+1)/(3+2)≤p+3+1 := by
      simpa [same,four,fourSum,Nat.add_assoc] using total
    omega
  have first := Odd34TriangleFourRecruit10.pair_bound G free Q (Q.step ⟨0,by omega⟩)
  have last := Odd34TriangleFourRecruit10.pair_bound G free Q (Q.step ⟨2,by omega⟩)
  change contacts Q (A 0).val+contacts Q (A 1).val≤q+1 at first
  change contacts Q (A 2).val+contacts Q (A 3).val≤q+1 at last
  have budget := four_split G minimum P Q apart A
  simp only [fourSum] at budget
  rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
    exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at budget
  change _≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
    Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at budget
  rw [members 0,members 1,members 2,members 3] at budget
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  simp only [fourSum] at onP budget
  omega

#print axioms extend
end Erdos556External.Odd28TriangleFarDetour10
