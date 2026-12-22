module
import all C12SixCliqueSkeletons
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. A witnessed path in a six-clique
skeleton is transported to the actual graph before closing the cycle. -/
namespace Erdos556External.C12SkeletonTransport

open RamseyC12 C12SixCliqueSkeletons
set_option autoImplicit false

theorem close {n s k l : Nat} (G : Graph n) (size : k+l+1=12)
    (labels : Fin s→Fin n) (once : Function.Injective labels)
    (path : Route s k) (pathOnce : Function.Injective path)
    (realEdges : ∀ i : Fin k,G.adj (labels (path i.castSucc)) (labels (path i.succ))=true)
    (extra : Fin l→Fin n) (positive : 1≤l) (extraOnce : Function.Injective extra)
    (fresh : ∀ i j,labels i≠extra j)
    (tailEdges : ∀ i j : Fin l,j.val=i.val+1 → G.adj (extra i) (extra j)=true)
    (entry : G.adj (labels (path ⟨k,by omega⟩)) (extra ⟨0,by omega⟩)=true)
    (exit : G.adj (extra ⟨l-1,by omega⟩) (labels (path ⟨0,by omega⟩))=true) :
    ContainsC12 G := by
  let word (i : Fin 12) : Fin n :=
    if h : i.val≤k then labels (path ⟨i.val,by omega⟩)
    else extra ⟨i.val-(k+1),by have hi:=i.isLt;omega⟩
  have inPath (i : Fin 12) (h : i.val≤k) :
      word i=labels (path ⟨i.val,by omega⟩) := dite_eq_left h
  have inExtra (i : Fin 12) (h : ¬i.val≤k) :
      word i=extra ⟨i.val-(k+1),by have hi:=i.isLt;omega⟩ := dite_eq_right h
  refine ⟨word,?_,?_⟩
  · intro i j eq
    by_cases pi : i.val≤k <;> by_cases pj : j.val≤k
    · rw [inPath i pi,inPath j pj] at eq
      exact Fin.ext (congrArg (fun t : Fin (k+1)=>t.val) (pathOnce (once eq)))
    · rw [inPath i pi,inExtra j pj] at eq
      exact False.elim (fresh _ _ eq)
    · rw [inExtra i pi,inPath j pj] at eq
      exact False.elim (fresh _ _ eq.symm)
    rw [inExtra i pi,inExtra j pj] at eq
    have same := congrArg (fun t : Fin l=>t.val) (extraOnce eq)
    change i.val-(k+1)=j.val-(k+1) at same
    exact Fin.ext (by omega)
  intro i j next
  have iTop := i.isLt
  have jTop := j.isLt
  by_cases pathStep : i.val<k
  · have target : j.val=i.val+1 := by omega
    rw [inPath i (by omega),inPath j (by omega)]
    let t : Fin k := ⟨i.val,pathStep⟩
    have jLabel : (⟨j.val,by omega⟩ : Fin (k+1))=t.succ := Fin.ext target
    rw [jLabel]
    exact realEdges t
  by_cases boundary : i.val=k
  · have target : j.val=k+1 := by omega
    rw [inPath i (by omega),inExtra j (by omega)]
    have first : (⟨i.val,by omega⟩ : Fin (k+1))=⟨k,by omega⟩ := Fin.ext boundary
    have second : (⟨j.val-(k+1),by omega⟩ : Fin l)=⟨0,by omega⟩ := Fin.ext (by change j.val-(k+1)=0;omega)
    simpa only [first,second] using entry
  by_cases tailStep : i.val<11
  · have dest : j.val=i.val+1 := by omega
    rw [inExtra i (by omega),inExtra j (by omega)]
    exact tailEdges _ _ (by change j.val-(k+1)=i.val-(k+1)+1;omega)
  have wrap : j.val=0 := by omega
  rw [inExtra i (by omega),inPath j (by omega)]
  have first : (⟨i.val-(k+1),by omega⟩ : Fin l)=⟨l-1,by omega⟩ := Fin.ext (by change i.val-(k+1)=l-1;omega)
  have second : (⟨j.val,by omega⟩ : Fin (k+1))=⟨0,by omega⟩ := Fin.ext wrap
  simpa only [first,second] using exit

theorem pair_forbidden {n s : Nat} (G : Graph n) (avoid : ¬ContainsC12 G)
    (edge : Fin s→Fin s→Bool) (labels : Fin s→Fin n) (once : Function.Injective labels)
    (real : ∀ a b,edge a b=true → G.adj (labels a) (labels b)=true)
    (table : List ((Fin s × Fin s) × Route s 10)) (a b : Fin s)
    (checked : matchesTen edge table a b=true)
    (v : Fin n) (outside : ∀ i,v≠labels i) :
    ¬(G.adj v (labels a)=true ∧ G.adj v (labels b)=true) := by
  rintro ⟨left,right⟩
  obtain ⟨path,pathOnce,first,last,steps⟩ := certifiedTen edge table checked
  apply avoid
  exact close G (k := 10) (l := 1) (by decide) labels once path pathOnce
    (fun i=>real _ _ (steps i)) (fun _=>v) (by decide) (fun _ _ _=>Subsingleton.elim _ _)
    (fun i _=>(outside i).symm) (by intro i j e;have hi:=i.isLt;have hj:=j.isLt;omega)
    (by change G.adj (labels (path 10)) v=true;rw [last,G.symm];exact right)
    (by change G.adj v (labels (path 0))=true;rw [first];exact left)

theorem triangle_pair_forbidden {n : Nat} (G : Graph n) (avoid : ¬ContainsC12 G)
    (labels : Fin 15→Fin n) (once : Function.Injective labels)
    (real : ∀ a b,mixedEdge a b=true → G.adj (labels a) (labels b)=true)
    (a b : Fin 4) (order : a≤b)
    (v w : Fin n) (apart : v≠w)
    (outsideV : ∀ i,v≠labels i) (outsideW : ∀ i,w≠labels i)
    (attV : ∀ i,inTriangle a i=true → G.adj v (labels i)=true)
    (attW : ∀ i,inTriangle b i=true → G.adj w (labels i)=true) : G.adj v w≠true := by
  intro link
  obtain ⟨path,pathOnce,first,last,steps⟩ := certifiedNine a b order
  let extra : Fin 2→Fin n := ![w,v]
  apply avoid
  refine close G (k := 9) (l := 2) (by decide) labels once path pathOnce
    (fun i=>real _ _ (steps i)) extra (by decide) ?_ ?_ ?_ ?_ ?_
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [extra]
  · intro i j
    fin_cases j
    · exact (outsideW i).symm
    exact (outsideV i).symm
  · intro i j next
    have ii : i=0 := Fin.ext (show i.val=0 by have hj:=j.isLt;omega)
    have jj : j=1 := Fin.ext (show j.val=1 by have hi:=i.isLt;omega)
    subst i j
    exact (G.symm _ _).trans link
  · exact (G.symm _ _).trans (attW _ last)
  exact attV _ first

#print axioms close
#print axioms pair_forbidden
#print axioms triangle_pair_forbidden

end Erdos556External.C12SkeletonTransport
