module
import all C16ShortenBase
import all C16NineRows
import all C16Splice

namespace Erdos556External.C16Shorten
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
universe u

theorem shorten {V : Type u} [Fintype V] {δ p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+1≤4*δ)
    (stock : 11≤δ) (long : 10≤p) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (wide : 3≤q)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬ExtendsBy P (15-p))
    (i j : Fin (p+1)) (gap : i.val+7=j.val ∨ i.val+8=j.val)
    (small : p=13 → i.val+7=j.val → Fintype.card V<3*δ+9)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) :
    ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
      ∀ a b,P.vertex a≠R.vertex b := by
  have standard : ¬Extends P := by
    rintro ⟨d,lo,hi,T,first,last⟩
    exact absent ⟨d,lo,by omega,T,first,last⟩
  have reduced : ∃ r,3≤r ∧ r≤(if p≤11 then 9 else 8) ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
      ∀ a b,P.vertex a≠R.vertex b := by
    by_cases early : p≤11
    · rw [ite_eq_left early]
      exact C16ShortenNine.shorten_nine (fun {_ _} e=>e.symm) (fun _ e=>G.irrefl e)
        minimum margin long early P Q wide apart standard
    rw [ite_eq_right early]
    exact C18ShortenEight.shorten_with_reserve G minimum margin (by omega) (by omega) (by omega)
      P Q wide apart standard
  obtain ⟨r,low,high,R,first,last,clean⟩ := reduced
  by_cases short : r≤7
  · exact ⟨r,low,short,R,first,last,clean⟩
  by_cases room : i.val+(r+2)≤j.val+(15-p)
  · exact False.elim (absent (C16Splice.insert G P R clean i j (by omega) (by omega) room
      (by rwa [first]) (by rwa [last])))
  have p13 : p=13 := by split at high <;> omega
  have r8 : r=8 := by split at high <;> omega
  have seven : i.val+7=j.val := by omega
  have size := small p13 seven
  subst p r
  obtain ⟨n,lo,hi,T,start,finish,support⟩ := C16NineRows.shorten G minimum size P R clean standard
  exact ⟨n,lo,hi,T,start.trans first,finish.trans last,support⟩

#print axioms shorten
end Erdos556External.C16Shorten
