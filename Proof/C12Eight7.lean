module
import all C12Eight7Core
import all C12Eight7Book
namespace Erdos556External.C12Eight7
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

private theorem book (a : Nat) (small : a<3) : C14Eight.verified 7 5 a 11 43 := by
  have cases : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact z7_5_0
  · exact z7_5_1
  exact z7_5_2

theorem shorten {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (7+1)) (Q : Path G.Adj (8+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (11-7)) (i j : Fin (7+1)) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ) :
    ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 8) ∧
      ∀ i j,P.vertex i≠R.vertex j :=
  core G minimum P Q apart absent i j gap enter leave (book i.val (by omega)) (by decide) (by omega)

#print axioms shorten
end Erdos556External.C12Eight7
