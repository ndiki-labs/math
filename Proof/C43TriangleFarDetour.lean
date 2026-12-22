module
import all C43TriangleFarBudget
import all Odd33TriangleDouble9
import all Odd34TriangleFourRecruit10
import all FourRowNoDoubleFan
import all OddDiagonalGapBudget

namespace Erdos556External.C43TriangleFarDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (payment : (7≤surplus ∧ 29≤p) ∨ (8≤surplus ∧ 24≤p))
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
  have saved (s : Nat) (short : s≤5) : surplus+(p+s+1)/5≥s+9 := by
    rcases payment with ⟨lower,room⟩ | ⟨lower,room⟩ <;> omega
  have outer : 13≤surplus+(p+4)/5 := by
    rcases payment with ⟨lower,room⟩ | ⟨lower,room⟩ <;> omega
  have none : ¬Nonempty (FourRowNonconsecutive.Witnesses row 2) := by
    rintro ⟨fan⟩
    obtain ⟨bill,_⟩ := C43TriangleFarBudget.cover G minimum margin saved free
      P Q apart noStandard noDetour 0 qlo fan
    have one := Odd33TriangleDouble9.charge_one G Q (fan.vertices 0).val.val free
    have two := Odd33TriangleDouble9.charge_one G Q (fan.vertices 1).val.val free
    have mid := Odd34TriangleFourRecruit10.pair_bound G free Q (Q.step ⟨1,by omega⟩)
    change contacts Q (Q.vertex ⟨1,by omega⟩)+contacts Q (Q.vertex ⟨2,by omega⟩)≤q+1 at mid
    change q+10≤contacts Q (fan.vertices 0).val.val+contacts Q (fan.vertices 1).val.val+
      contacts Q (Q.vertex ⟨1,by omega⟩)+contacts Q (Q.vertex ⟨2,by omega⟩) at bill
    omega
  have out := FourRowNoDoubleFan.score_le G P Q apart noDetour 0 qlo none
  change fourSum (fun r=>Fintype.card {z // row r z})≤Fintype.card Z+2 at out
  simp only [fourSum] at out
  let E := Q.window (D:=3) ⟨0,by omega⟩
  have eApart : ∀ i j,P.vertex i≠E.vertex j := fun i j=>apart i _
  have total := OddDiagonalGapBudget.total G P E eApart noStandard
  have onP : fourSum (fun r=>contacts P (A r).val)+(p+4)/5≤p+4 := by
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
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  simp only [fourSum] at onP budget
  omega

#print axioms extend
end Erdos556External.C43TriangleFarDetour
