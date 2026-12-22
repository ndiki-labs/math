module
import all RamseyC9.KopylovNine
import all Erdos556External.ExteriorBlockReduction

/-! Private #556, Christian Hissibini. Actual easy closure for KR4.4:
a simple path and three new distinct connector vertices give the exact
cycle length d+4. Recruitment of these contacts is separate. Candidate.
-/
namespace Erdos556External.SimplePathClosure
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem one_avoids {N : Nat} {H : Graph N} {a b : Fin N} (edge : H.Adj a b)
    (v : Fin N) (first : a≠v) (second : b≠v) : ∀ i,(Graph.SimplePath.one edge).vertex i≠v := by
  intro i
  change (if i.val=0 then a else b)≠v
  split
  · exact first
  · exact second

private theorem snoc_avoids {N d : Nat} {H : Graph N} {a b : Fin N}
    (P : H.SimplePath d a b) (finish : Fin N) (fresh : ∀ i,P.vertex i≠finish)
    (edge : H.Adj b finish) (v : Fin N) (old : ∀ i,P.vertex i≠v) (last : finish≠v) :
    ∀ i,(P.snoc finish fresh edge).vertex i≠v := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using last
  | cast i => simpa only [Graph.SimplePath.snoc,Fin.lastCases_castSucc] using old i

theorem close_through_three_clean_vertices {N d : Nat} (H : Graph N) {a b : Fin N}
    (P : H.SimplePath d a b) (positive : 1≤d) (x u y : Fin N)
    (xOutside : ∀ i,x≠P.vertex i) (uOutside : ∀ i,u≠P.vertex i) (yOutside : ∀ i,y≠P.vertex i)
    (xu : x≠u) (xy : x≠y) (uy : u≠y)
    (first : H.Adj b x) (second : H.Adj x u) (third : H.Adj u y) (last : H.Adj y a) :
    ContainsExact H (d+4) := by
  have end_ne_start : b≠a := by
    intro equal
    have same : P.vertex (Fin.last d)=P.vertex ⟨0,by omega⟩ := P.last.trans (equal.trans P.first.symm)
    have indices := P.injective same
    have values := congrArg (fun i : Fin (d+1) => i.val) indices
    change d=0 at values
    omega
  have bU : b≠u := Ne.symm (by simpa only [P.last] using uOutside (Fin.last d))
  have bY : b≠y := Ne.symm (by simpa only [P.last] using yOutside (Fin.last d))
  have xA : x≠a := by simpa only [P.first] using xOutside ⟨0,by omega⟩
  have uA : u≠a := by simpa only [P.first] using uOutside ⟨0,by omega⟩
  have yA : y≠a := by simpa only [P.first] using yOutside ⟨0,by omega⟩
  let Q1 := Graph.SimplePath.one first
  have freshU : ∀ i,Q1.vertex i≠u := one_avoids first u bU xu
  let Q2 := Q1.snoc u freshU second
  have freshY : ∀ i,Q2.vertex i≠y := snoc_avoids Q1 u freshU second y (one_avoids first y bY xy) uy
  let Q3 := Q2.snoc y freshY third
  have freshA : ∀ i,Q3.vertex i≠a := snoc_avoids Q2 y freshY third a
    (snoc_avoids Q1 u freshU second a (one_avoids first a end_ne_start xA) uA) yA
  let Q4 := Q3.snoc a freshA last
  have prefix_ne_end : ∀ i : Fin (d+1),i.val<d → P.vertex i≠b := by
    intro i before equal
    have same := P.injective (equal.trans P.last.symm)
    have values := congrArg (fun j : Fin (d+1) => j.val) same
    change i.val=d at values
    omega
  have apart : ∀ i j,i.val<d → j.val<4 → P.vertex i≠Q4.vertex j := by
    intro i j beforeI beforeJ
    induction j using Fin.lastCases with
    | last => change 4<4 at beforeJ;omega
    | cast j =>
      simp only [Q4,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      induction j using Fin.lastCases with
      | last => simpa only [Q3,Graph.SimplePath.snoc,Fin.lastCases_last] using Ne.symm (yOutside i)
      | cast j =>
        simp only [Q3,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
        induction j using Fin.lastCases with
        | last => simpa only [Q2,Graph.SimplePath.snoc,Fin.lastCases_last] using Ne.symm (uOutside i)
        | cast j =>
          simp only [Q2,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
          induction j using Fin.lastCases with
          | last =>
            change P.vertex i≠x
            exact Ne.symm (xOutside i)
          | cast j =>
            have only : j=0 := Fin.ext (show j.val=0 by have := j.isLt;omega)
            subst j
            change P.vertex i≠b
            exact prefix_ne_end i beforeI
  exact H.cycle_of_two_paths P Q4 (by omega) (by omega) apart

#check close_through_three_clean_vertices
end Erdos556External.SimplePathClosure
