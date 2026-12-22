module
import all C14EightCore
import all C14EightBook106
import all C14EightBook116
import all C14EightBook117

namespace Erdos556External.C14Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

private theorem book106 (i : Nat) (small : i<5) :
    verified 10 6 i 11 49 := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact z10_6_0
  · exact z10_6_1
  · exact z10_6_2
  · exact z10_6_3
  · exact z10_6_4

private theorem book116 (i : Nat) (small : i<6) :
    verified 11 6 i 9 35 := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact z11_6_0
  · exact z11_6_1
  · exact z11_6_2
  · exact z11_6_3
  · exact z11_6_4
  · exact z11_6_5

private theorem book117 (i : Nat) (small : i<5) :
    verified 11 7 i 11 49 := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact z11_7_0
  · exact z11_7_1
  · exact z11_7_2
  · exact z11_7_3
  · exact z11_7_4

theorem shorten {V : Type u} [Fintype V] {δ p w : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (13-p)) (i j : Fin (p+1)) (gap : i.val+w=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (shape : (p=11 ∧ w=6 ∧ Fintype.card V<3*δ+9) ∨
      (((p=10 ∧ w=6) ∨ (p=11 ∧ w=7)) ∧ 49+3*Fintype.card V<11*δ+3*(p+10))) :
    ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 8) ∧
      ∀ i j,P.vertex i≠R.vertex j := by
  rcases shape with ⟨rfl,rfl,lo⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,lo⟩
  · exact core G minimum P Q apart absent i j gap enter leave
      (book116 i.val (by omega)) (by decide) (by omega)
  · exact core G minimum P Q apart absent i j gap enter leave
      (book106 i.val (by omega)) (by decide) lo
  exact core G minimum P Q apart absent i j gap enter leave
    (book117 i.val (by omega)) (by decide) lo

#print axioms shorten
end Erdos556External.C14Eight
