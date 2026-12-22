module
import all Erdos556External.GraphBicycles

namespace Erdos556External.Odd32RebaseTriangle
open SimpleGraph Erdos556.OddWindows GraphBicycles
set_option autoImplicit false

theorem advance {V : Type} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (long : 3≤p) (x c : V) (xc : G.Adj x c)
    (up : G.Adj x (P.vertex 0)) (down : G.Adj x (P.vertex (Fin.last p)))
    (back : G.Adj (P.vertex (Fin.last p)) c)
    (freshX : ∀ k,P.vertex k≠x) (freshC : ∀ k,P.vertex k≠c) :
    HasLength G (p+1+1+1) := by
  classical
  let b := P.vertex (Fin.last p)
  let base : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [x,b,c]
    ⟨by simp [List.nodup_cons,b,Ne.symm (freshX (Fin.last p)),G.ne_of_adj xc,freshC],
      .cons down (.cons back (.single _))⟩ rfl
  let T : OddBase G 1 :=
    ⟨by decide,by decide,base,xc.symm,fun _ positive _ _ => positive⟩
  let new : Path G.Adj (p+1+1) :=
    { vertex := fun k=>if h:k.val=0 then x else P.vertex ⟨k.val-1,by have := k.isLt;omega⟩
      injective := by
        intro a b same
        dsimp only at same
        split at same <;> split at same <;> rename_i ha hb
        · exact Fin.ext (ha.trans hb.symm)
        · exact False.elim (freshX _ same.symm)
        · exact False.elim (freshX _ same)
        · have eq := congrArg Fin.val (P.injective same)
          change a.val-1=b.val-1 at eq
          exact Fin.ext (by omega)
      step := by
        intro k
        have h := k.isLt
        by_cases first : k.val=0
        · simpa [first] using up
        have right : k.val+1-1=(k.val-1)+1 := by omega
        simpa only [dite_eq_right first,dite_eq_right (by omega : k.val+1≠0),right] using
          P.step ⟨k.val-1,by omega⟩ }
  let B : Bicycle T (p+1) :=
    { long := by omega
      standard := new
      first := by simp [new,T,base,Erdos556.IndexedPaths.ofList]
      last := by
        have nonzero : p+1≠0 := by omega
        simp [new,T,base,Erdos556.IndexedPaths.ofList,nonzero,b,Fin.last]
      clean := by
        intro i j same
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have eq : new.vertex i=c := same
          have values : new.vertex i≠c := by
            dsimp only [new]
            split
            · exact G.ne_of_adj xc
            exact freshC _
          exact values eq }
  exact ⟨1,p+1,T,⟨B⟩,rfl⟩

#print axioms advance
end Erdos556External.Odd32RebaseTriangle
