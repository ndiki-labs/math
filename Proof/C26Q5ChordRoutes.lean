module
import all C28LongChordRoute

namespace Erdos556External.C26Q5ChordRoutes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
set_option autoImplicit false
universe u

private def present (a b c : Bool) (i j : Fin 6) : Bool :=
  decide (i.val+1=j.val ∨ j.val+1=i.val ∨
    (a=true ∧ ((i=1 ∧ j=3) ∨ (i=3 ∧ j=1))) ∨
    (b=true ∧ ((i=2 ∧ j=4) ∨ (i=4 ∧ j=2))) ∨
    (c=true ∧ ((i=3 ∧ j=5) ∨ (i=5 ∧ j=3))))

private theorem actual {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (a b c : Bool) (edgeA : a=true→G.Adj (Q.vertex 1) (Q.vertex 3))
    (edgeB : b=true→G.Adj (Q.vertex 2) (Q.vertex 4))
    (edgeC : c=true→G.Adj (Q.vertex 3) (Q.vertex 5)) :
    ∀ i j,present a b c i j=true → G.Adj (Q.vertex i) (Q.vertex j) := by
  have next (x y : Fin 6) (step : x.val+1=y.val) : G.Adj (Q.vertex x) (Q.vertex y) := by
    let k : Fin 5 := ⟨x.val,by have high:=y.isLt;omega⟩
    have left : k.castSucc=x := Fin.ext rfl
    have right : k.succ=y := Fin.ext step
    have edge := Q.step k
    change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at edge
    simpa only [left,right] using edge
  intro i j hit
  rcases (of_decide_eq_true hit) with hi|hj|⟨aOn,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨bOn,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨cOn,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact next i j hi
  · exact (next j i hj).symm
  · exact edgeA aOn
  · exact (edgeA aOn).symm
  · exact edgeB bOn
  · exact (edgeB bOn).symm
  · exact edgeC cOn
  exact (edgeC cOn).symm

theorem avoid13 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (e24 : G.Adj (Q.vertex 2) (Q.vertex 4))
    (z : Exterior P Q apart) : ¬(G.Adj (Q.vertex 1) z.val.val ∧ G.Adj (Q.vertex 3) z.val.val) :=
  C28LongChordRoute.excludes_attach (bits:=88225296) G P Q apart (present false true false)
    (actual G Q false true false (fun h=>Bool.noConfusion h) (fun _=>e24) (fun h=>Bool.noConfusion h)) (1,3) (by decide +kernel) absent z

theorem avoid24 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (e13 : G.Adj (Q.vertex 1) (Q.vertex 3))
    (z : Exterior P Q apart) : ¬(G.Adj (Q.vertex 2) z.val.val ∧ G.Adj (Q.vertex 4) z.val.val) :=
  C28LongChordRoute.excludes_attach (bits:=88482576) G P Q apart (present true false false)
    (actual G Q true false false (fun _=>e13) (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h)) (2,4) (by decide +kernel) absent z

theorem avoid14 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (e24 : G.Adj (Q.vertex 2) (Q.vertex 4))
    (e35 : G.Adj (Q.vertex 3) (Q.vertex 5)) (z : Exterior P Q apart) :
    ¬(G.Adj (Q.vertex 1) z.val.val ∧ G.Adj (Q.vertex 4) z.val.val) :=
  C28LongChordRoute.excludes_attach (bits:=87180816) G P Q apart (present false true true)
    (actual G Q false true true (fun h=>Bool.noConfusion h) (fun _=>e24) (fun _=>e35)) (1,4) (by decide +kernel) absent z

theorem avoid02 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (witness : G.Adj (Q.vertex 1) (Q.vertex 3))
    (z : Exterior P Q apart) : ¬(G.Adj (Q.vertex 0) z.val.val ∧ G.Adj (Q.vertex 2) z.val.val) :=
  C28LongChordRoute.excludes_attach (bits:=88281696) G P Q apart (present true false false)
    (actual G Q true false false (fun _=>witness) (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h)) (0,2)
    (by decide +kernel) absent z

theorem avoid24Of35 {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (witness : G.Adj (Q.vertex 3) (Q.vertex 5))
    (z : Exterior P Q apart) : ¬(G.Adj (Q.vertex 2) z.val.val ∧ G.Adj (Q.vertex 4) z.val.val) :=
  C28LongChordRoute.excludes_attach (bits:=87319056) G P Q apart (present false false true)
    (actual G Q false false true (fun h=>Bool.noConfusion h) (fun h=>Bool.noConfusion h) (fun _=>witness)) (2,4)
    (by decide +kernel) absent z

#print axioms avoid13
#print axioms avoid24
#print axioms avoid14
end Erdos556External.C26Q5ChordRoutes
