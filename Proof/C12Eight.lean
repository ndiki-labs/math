module
import all C12EightCore
import all C12EightWingless8
import all C12EightWingless9
import all C12EightArmed8
import all C12EightArmed9

namespace Erdos556External.C12Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

private theorem book0 (p i : Nat) (long : 8≤p) (short : p≤9) (small : i+5≤p) :
    verified p i 0 9 (3*p+2) := by
  have kinds : p=8 ∨ p=9 := by omega
  rcases kinds with rfl|rfl
  · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact z8_0_0
    · exact z8_1_0
    · exact z8_2_0
    · exact z8_3_0
  · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact z9_0_0
    · exact z9_1_0
    · exact z9_2_0
    · exact z9_3_0
    · exact z9_4_0

private theorem book1 (p i : Nat) (long : 8≤p) (short : p≤9) (small : i+5≤p) :
    verified p i 1 10 (3*p+11) := by
  have kinds : p=8 ∨ p=9 := by omega
  rcases kinds with rfl|rfl
  · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact z8_0_1
    · exact z8_1_1
    · exact z8_2_1
    · exact z8_3_1
  · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact z9_0_1
    · exact z9_1_1
    · exact z9_2_1
    · exact z9_3_1
    · exact z9_4_1

private theorem book2 (p i : Nat) (long : 8≤p) (short : p≤9) (small : i+5≤p) :
    verified p i 2 10 (3*p+11) := by
  have kinds : p=8 ∨ p=9 := by omega
  rcases kinds with rfl|rfl
  · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact z8_0_2
    · exact z8_1_2
    · exact z8_2_2
    · exact z8_3_2
  · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact z9_0_2
    · exact z9_1_2
    · exact z9_2_2
    · exact z9_3_2
    · exact z9_4_2

theorem shorten {V : Type u} [Fintype V] {δ p : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (11-p)) (i j : Fin (p+1)) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (long : 8≤p) (short : p≤9) (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ) :
    ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 8) ∧
      ∀ i j,P.vertex i≠R.vertex j := by
  classical
  by_cases left : G.Adj (Q.vertex 0) (Q.vertex 7)
  · exact core G minimum P Q apart absent i j gap enter leave
      (book1 p i.val long short (by omega)) (by decide) (fun _=>left)
      (fun h=>by omega) (fun h=>by omega) (by omega)
  by_cases right : G.Adj (Q.vertex 1) (Q.vertex 8)
  · exact core G minimum P Q apart absent i j gap enter leave
      (book2 p i.val long short (by omega)) (by decide) (fun h=>by omega)
      (fun _=>right) (fun h=>by omega) (by omega)
  exact core G minimum P Q apart absent i j gap enter leave
    (book0 p i.val long short (by omega)) (by decide) (fun h=>by omega)
    (fun h=>by omega) (fun _=>⟨left,right⟩) (by omega)

#print axioms shorten
end Erdos556External.C12Eight
