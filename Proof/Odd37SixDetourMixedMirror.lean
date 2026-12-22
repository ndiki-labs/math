module
import all Odd37SixDetourMixed

namespace Erdos556External.Odd37SixDetourMixed
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

theorem extend_right {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P)
    (b c : Exterior P Q apart) (different : b.val≠c.val)
    (w0 : G.Adj b.val.val (Q.vertex 0)) (w2 : G.Adj b.val.val (Q.vertex 2))
    (w4 : G.Adj b.val.val (Q.vertex 4)) (w6 : G.Adj b.val.val (Q.vertex 6))
    (c4 : G.Adj c.val.val (Q.vertex 4)) (c6 : G.Adj c.val.val (Q.vertex 6))
    (cThree : G.Adj c.val.val (Q.vertex 0) ∨ G.Adj c.val.val (Q.vertex 1) ∨ G.Adj c.val.val (Q.vertex 2))
    (cCap : contacts Q c.val.val≤3)
    (allFour : ∀ j : Fin 7,j≠4→G.Adj (Q.vertex 4) (Q.vertex j))
    (evenFive : ∀ j : Fin 7,j.val%2=0→G.Adj (Q.vertex 5) (Q.vertex j)) :
    OutsideExtension P Q := by
  let symm : ∀ x y,G.Adj x y→G.Adj y x := fun _ _ h=>h.symm
  let reverse (j : Fin 7) : Fin 7 := ⟨6-j.val,by omega⟩
  let R : Path G.Adj 7 := PathExtension.reversed symm Q
  have apartR (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠R.vertex j := apart i (reverse j)
  let bR : Exterior P R apartR := ⟨b.val,fun j=>b.property (reverse j)⟩
  let cR : Exterior P R apartR := ⟨c.val,fun j=>c.property (reverse j)⟩
  have sizeCap : contacts R cR.val.val≤3 := by
    change contacts (PathExtension.reversed symm Q) c.val.val≤3
    rwa [PathExtension.contacts_reversed]
  have universal (j : Fin 7) (ne : j≠2) : G.Adj (R.vertex 2) (R.vertex j) := by
    change G.Adj (Q.vertex 4) (Q.vertex (reverse j))
    apply allFour
    intro eq
    apply ne
    apply Fin.ext
    have index : 6-j.val=(4 : Fin 7).val := congrArg Fin.val eq
    omega
  have paired (j : Fin 7) (even : j.val%2=0) : G.Adj (R.vertex 1) (R.vertex j) := by
    change G.Adj (Q.vertex 5) (Q.vertex (reverse j))
    apply evenFive
    change (6-j.val)%2=0
    omega
  have third : G.Adj cR.val.val (R.vertex 4) ∨ G.Adj cR.val.val (R.vertex 5)
      ∨ G.Adj cR.val.val (R.vertex 6) := by
    rcases cThree with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    exact Or.inl h
  obtain ⟨d,lo,hi,W,start,finish,away⟩ :=
    extend_left G minimum margin P R apartR noStandard bR cR different w6 w4 w2 w0
      c6 c4 third sizeCap universal paired
  refine ⟨d,lo,hi,PathExtension.reversed symm W,?_,?_,?_⟩
  · have index : (⟨6+d-0,by omega⟩ : Fin (6+d+1))=⟨6+d,by omega⟩ :=
      Fin.ext (Nat.sub_zero _)
    change W.vertex ⟨6+d-0,by omega⟩=Q.vertex 0
    rw [index]
    exact finish.trans (show R.vertex ⟨6,by decide⟩=Q.vertex 0 from rfl)
  · have index : (⟨6+d-(6+d),by omega⟩ : Fin (6+d+1))=⟨0,by omega⟩ :=
      Fin.ext (Nat.sub_self _)
    change W.vertex ⟨6+d-(6+d),by omega⟩=Q.vertex 6
    rw [index]
    exact start.trans (show R.vertex ⟨0,by decide⟩=Q.vertex 6 from rfl)
  intro i j
  exact away i ⟨6+d-j.val,by omega⟩

end Erdos556External.Odd37SixDetourMixed
#print axioms Erdos556External.Odd37SixDetourMixed.extend_right
