module
import all Odd33TriangleEnds
import all Erdos556External.PathSegmentSplice

namespace Erdos556External.Odd32CycleJoins
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase BicycleCyclePair
open scoped Classical
set_option autoImplicit false

theorem replace {V : Type} [Fintype V] (G : SimpleGraph V) {p q : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (i j : Fin (p+1))
    (order : i.val<j.val) (pos : 0<q) (size : p-j.val+i.val+q+1=65)
    (first : Q.vertex 0=P.vertex i) (last : Q.vertex (Fin.last q)=P.vertex j)
    (closing : G.Adj (P.vertex (Fin.last p)) (P.vertex 0))
    (fresh : ∀ t : Fin (q+1),0<t.val → t.val<q → ∀ k,P.vertex k≠Q.vertex t) :
    (labelled G).HasCycleLength 65 := by
  obtain ⟨R,starts,ends,_⟩ := PathSegmentSplice.replace_segment P Q pos i j order first last fresh
  let path := labelledPath G R
  have close : (labelled G).Adj ((Fintype.equivFin V) (R.vertex (Fin.last (p-j.val+i.val+q))))
      ((Fintype.equivFin V) (R.vertex 0)) := by
    change G.Adj _ _
    simp only [Equiv.symm_apply_apply]
    exact ends.symm ▸ starts.symm ▸ closing
  have found : (labelled G).HasCycleLength (p-j.val+i.val+q+1) :=
    ⟨path.vertex,path.injective,(labelled G).cycle_embedding_of_closed_path path close⟩
  rwa [size] at found

theorem slice {V : Type} [Fintype V] (G : SimpleGraph V) {p q : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (i j : Fin (p+1))
    (order : i.val<j.val) (pos : 0<q) (size : j.val-i.val+q=65)
    (first : Q.vertex 0=P.vertex j) (last : Q.vertex (Fin.last q)=P.vertex i)
    (fresh : ∀ t : Fin (q+1),0<t.val → t.val<q → ∀ k,P.vertex k≠Q.vertex t) :
    (labelled G).HasCycleLength 65 := by
  let R : Path G.Adj (j.val-i.val+1) :=
    { vertex := fun t => P.vertex ⟨i.val+t.val,by have := t.isLt; have := j.isLt; omega⟩
      injective := by
        intro a b same
        have eq := congrArg Fin.val (P.injective same)
        apply Fin.ext
        change i.val+a.val=i.val+b.val at eq
        omega
      step := by
        intro t
        have := t.isLt
        have := j.isLt
        simpa only [Nat.add_assoc] using P.step ⟨i.val+t.val,by omega⟩ }
  have enter : Q.vertex 0=R.vertex (Fin.last (j.val-i.val)) := by
    rw [first]
    apply congrArg P.vertex
    apply Fin.ext
    change j.val=i.val+(j.val-i.val)
    omega
  have leave : Q.vertex (Fin.last q)=R.vertex 0 := last
  have proof := Odd33TriangleEnds.close_with G R Q (by omega) pos enter leave
    (fun t lo hi k => fresh t lo hi _)
  rwa [size] at proof


theorem between {V : Type} (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (i j : Fin (p+1)) (apart : i≠j) (inside : List V)
    (single : inside.Nodup) (fresh : ∀ x∈inside,∀ k,P.vertex k≠x)
    (chain : Erdos556Splices.Chain G.Adj (P.vertex i::(inside++[P.vertex j]))) :
    ∃ R : Path G.Adj (inside.length+1+1),
      R.vertex 0=P.vertex i ∧ R.vertex (Fin.last (inside.length+1))=P.vertex j ∧
      ∀ t : Fin (inside.length+1+1),0<t.val → t.val< inside.length+1 → ∀ k,P.vertex k≠R.vertex t := by
  let route := P.vertex i::(inside++[P.vertex j])
  have notIn (k : Fin (p+1)) : P.vertex k∉inside :=
    fun h=>fresh (P.vertex k) h k rfl
  have distinct : P.vertex i≠P.vertex j := fun eq=>apart (P.injective eq)
  have once : route.Nodup := by
    simp [route,List.nodup_cons,List.nodup_append,single,notIn,distinct]
    intro a ha eq
    exact notIn j (eq ▸ ha)
  have length : route.length=inside.length+1+1 := by simp [route,Nat.add_assoc]
  let R := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ length
  refine ⟨R,rfl,?_,?_⟩
  · change route[inside.length+1]'(by rw [length]; omega)=P.vertex j
    simp [route,List.getElem_append_right]
  · intro t lo hi k
    rcases t with ⟨t,ht⟩
    cases t with
    | zero => change 0<0 at lo; omega
    | succ t =>
      have bound : t< inside.length := by change t+1< inside.length+1 at hi; omega
      have eq : R.vertex ⟨t+1,ht⟩=inside[t] := by
        change route[t+1]'(by rw [length]; exact ht)=inside[t]
        simp [route,List.getElem_append_left,bound]
      rw [eq]
      exact fresh _ (List.getElem_mem _) k

#print axioms replace
#print axioms slice
#print axioms between

theorem slice_list {V : Type} [Fintype V] (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (i j : Fin (p+1)) (ord : i.val<j.val) (inside : List V)
    (size : j.val-i.val+(inside.length+1)=65) (once : inside.Nodup)
    (fresh : ∀ x∈inside,∀ k,P.vertex k≠x)
    (chain : Erdos556Splices.Chain G.Adj (P.vertex j::(inside++[P.vertex i]))) :
    (labelled G).HasCycleLength 65 := by
  obtain ⟨R,first,last,clear⟩ := between G P j i (fun h=>Nat.ne_of_lt ord (congrArg Fin.val h.symm))
    inside once fresh chain
  exact slice G P R i j ord (by omega) size first last clear


theorem replace_list {V : Type} [Fintype V] (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (i j : Fin (p+1)) (ord : i.val<j.val) (inside : List V)
    (size : p-j.val+i.val+(inside.length+1)+1=65) (once : inside.Nodup)
    (fresh : ∀ x∈inside,∀ k,P.vertex k≠x)
    (chain : Erdos556Splices.Chain G.Adj (P.vertex i::(inside++[P.vertex j])))
    (closing : G.Adj (P.vertex (Fin.last p)) (P.vertex 0)) :
    (labelled G).HasCycleLength 65 := by
  obtain ⟨R,first,last,clear⟩ := between G P i j (fun h=>Nat.ne_of_lt ord (congrArg Fin.val h))
    inside once fresh chain
  exact replace G P R i j ord (by omega) size first last closing clear

#print axioms replace_list
#print axioms slice_list
end Erdos556External.Odd32CycleJoins
