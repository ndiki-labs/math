module
import all C10SevenCore
import all C10SevenBook56
import all C10SevenBook7

namespace Erdos556External.C10Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

private def reversePath {V : Type u} {q : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) where
  vertex i := Q.vertex ⟨q-i.val,by omega⟩
  injective := by
    intro i j same
    have values := congrArg Fin.val (Q.injective same)
    apply Fin.ext
    have hb := j.isLt
    have ha := i.isLt
    change q-i.val=q-j.val at values
    omega
  step i := by
    have bound := i.isLt
    have edge := (Q.step ⟨q-i.val-1,by omega⟩).symm
    change G.Adj (Q.vertex ⟨q-i.val,_⟩) (Q.vertex ⟨q-(i.val+1),_⟩)
    convert edge using 2; apply Fin.ext; simp; omega


private theorem first {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) :
    (reversePath G P).vertex 0=P.vertex (Fin.last p) := by
  exact congrArg P.vertex (Fin.ext (show p-0=p from Nat.sub_zero p))

private theorem last {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) :
    (reversePath G P).vertex (Fin.last p)=P.vertex 0 := by
  exact congrArg P.vertex (Fin.ext (show p-p=0 from Nat.sub_self p))

private theorem early (p i : Nat) (long : 5≤p) (short : p≤7) (small : 2*i+4≤p) :
    Chain p i 0 := by
  have kinds : p=5 ∨ p=6 ∨ p=7 := by omega
  rcases kinds with rfl|rfl|rfl
  · have e : i=0 := by omega
    rw [e]
    exact chain5_0
  · have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · exact chain6_0
    exact chain6_1
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with rfl|rfl
  · exact chain7_0
  exact chain7_1

theorem shorten {V : Type u} [Fintype V] {δ p : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (7+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (9-p)) (i j : Fin (p+1)) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 7)) (P.vertex j))
    (long : 5≤p) (short : p≤7) (ord : Fintype.card V≤3*δ+8) (margin : Fintype.card V+1≤4*δ) (stock : 6≤δ) :
    ∃ r,3≤r ∧ r≤6 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 7) ∧
      ∀ i j,P.vertex i≠R.vertex j := by
  by_cases left : 2*i.val+4≤p
  · exact core G minimum P Q apart absent i j gap enter leave long short ord margin stock
      (early _ _ long short left)
  let R := reversePath G P
  let S := reversePath G Q
  let a : Fin (p+1) := ⟨p-j.val,by omega⟩
  let b : Fin (p+1) := ⟨p-i.val,by omega⟩
  have sep (x y) : R.vertex x≠S.vertex y := apart _ _
  have avoid : ¬ExtendsBy R (9-p) := by
    rintro ⟨d,pos,small,T,one,two⟩
    refine absent ⟨d,pos,small,reversePath G T,?_,?_⟩
    · exact (first G T).trans (two.trans (last G P))
    exact (last G T).trans (one.trans (first G P))
  have inR : R.vertex a=P.vertex j :=
    congrArg P.vertex (Fin.ext (show p-(p-j.val)=j.val by omega))
  have outR : R.vertex b=P.vertex i :=
    congrArg P.vertex (Fin.ext (show p-(p-i.val)=i.val by omega))
  have one : G.Adj (R.vertex a) (S.vertex 0) := by
    rw [inR,show S.vertex 0=Q.vertex (Fin.last 7) from first G Q]
    exact leave.symm
  have two : G.Adj (S.vertex (Fin.last 7)) (R.vertex b) := by
    rw [outR,show S.vertex (Fin.last 7)=Q.vertex 0 from last G Q]
    exact enter.symm
  obtain ⟨r,lo,hi,T,start,stop,fresh⟩ := core G minimum R S sep avoid a b
    (by dsimp only [a,b];omega) one two long short ord margin stock
    (early _ _ long short (by dsimp only [a];omega))
  refine ⟨r,lo,hi,reversePath G T,?_,?_,?_⟩
  · exact (first G T).trans (stop.trans (last G Q))
  · exact (last G T).trans (start.trans (first G Q))
  intro x y
  let z : Fin (p+1) := ⟨p-x.val,by omega⟩
  have eq : R.vertex z=P.vertex x :=
    congrArg P.vertex (Fin.ext (show p-(p-x.val)=x.val by omega))
  rw [←eq]
  exact fresh _ _

#print axioms shorten
end Erdos556External.C10Seven
