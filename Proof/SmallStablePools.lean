module
import all Erdos556External.CliqueKernelClosure

namespace Erdos556External.SmallStablePools
open Erdos556 CommonNeighbourPools DistinctRepresentatives
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 32768

def Limited {N : Nat} (colour : EdgeColouring N) (red : Fin 3)
    (A family : List (Fin N)) : Prop :=
  ∀ x∈family,∀ a∈A,∀ b∈A,colour x a≠red→colour x b≠red→a=b

theorem joint {N m : Nat} (colour : EdgeColouring N) (red : Fin 3)
    (A family : List (Fin N)) (nd : A.Nodup) (fy : family.Nodup)
    (room : m+1≤A.length) (many : m+2≤family.length) (limit : Limited colour red A family) :
    ∃ a∈family,∃ b∈family,a≠b ∧ m≤(common A colour red a b).length := by
  classical
  let S := A.take (m+1)
  have sz : S.length=m+1 := by simp [S,Nat.min_eq_left room]
  have inc : S⊆A := fun _ h=>List.mem_of_mem_take h
  have cover (i : Fin family.length) : ∃ j : Fin S.length,∀ x∈S,colour family[i] x≠red→x=S[j] := by
    by_cases h : ∃ j : Fin S.length,colour family[i] S[j]≠red
    · obtain ⟨j,hj⟩:=h
      exact ⟨j,fun x hx bad=>limit _ (List.getElem_mem _) x (inc hx) _
        (inc (List.getElem_mem _)) bad hj⟩
    refine ⟨⟨0,by omega⟩,?_⟩
    intro x hx bad
    obtain ⟨k,ok,eq⟩:=List.getElem_of_mem hx
    exact (h ⟨⟨k,ok⟩,by change colour family[i] S[k]≠red;rw [eq];exact bad⟩).elim
  choose f hf using cover
  have clash : ¬Function.Injective f := by
    intro inj
    have le:=(List.nodup_ofFn.mpr inj).length_le_of_subset
      (show List.ofFn f ⊆ List.finRange S.length from fun _ _=>List.mem_finRange _)
    simp only [List.length_ofFn,List.length_finRange] at le
    omega
  unfold Function.Injective at clash
  push Not at clash
  obtain ⟨i,j,eq,diff⟩:=clash
  refine ⟨family[i],List.getElem_mem _,family[j],List.getElem_mem _,?_,?_⟩
  · exact fun h=>diff (Fin.ext (fy.eq_of_getElem_eq _ _ h))
  let L := available S [S[f i]]
  have size:=available_budget S [S[f i]] (nd.take)
  have sub : L ⊆ common A colour red family[i] family[j] := by
    intro x hx
    obtain ⟨xs,out⟩:=(mem_available _ _ _).mp hx
    have missed : x≠S[f i] := fun h=>out (List.mem_singleton.mpr h)
    have xi : colour family[i] x=red := of_not_not (fun bad=>missed (hf i x xs bad))
    have xj : colour family[j] x=red := of_not_not (fun bad=>missed
      ((hf j x xs bad).trans (congrArg (fun u : Fin S.length=>S[u]) eq.symm)))
    exact (mem_common _ _ _ _ _ _).mpr ⟨inc xs,xi,xj⟩
  have unique : L.Nodup := (show S.Nodup from nd.take).filter _
  have le:=unique.length_le_of_subset sub
  change S.length≤L.length+1 at size
  omega

private theorem select_one_small {V : Type} (n : Nat) (positive : 0<n)
    (choices : Fin n → List V) (distinct : ∀ i,(choices i).Nodup)
    (firstRoom : 0<(choices ⟨0,positive⟩).length)
    (otherRoom : ∀ i : Fin n,i.val≠0 → n≤(choices i).length) :
    ∃ chosen : Fin n → V,Function.Injective chosen ∧ ∀ i,chosen i∈choices i := by
  classical
  obtain ⟨first,firstIn,_⟩ := ThreeTransitions.chooseFresh (choices ⟨0,positive⟩) []
    (distinct _) (by simpa using firstRoom)
  let fixed := fun i : Fin n => if i.val=0 then some first else none
  have fixedDistinct : ∀ i j a,fixed i=some a → fixed j=some a → i=j := by
    intro i j a hi hj
    have zi : i.val=0 := by
      by_cases zero : i.val=0
      · exact zero
      · simp [fixed,zero] at hi
    have zj : j.val=0 := by
      by_cases zero : j.val=0
      · exact zero
      · simp [fixed,zero] at hj
    exact Fin.ext (zi.trans zj.symm)
  have fixedMember : ∀ i a,fixed i=some a → a∈choices i := by
    intro i a hi
    by_cases zero : i.val=0
    · have atZero : i=⟨0,positive⟩ := Fin.ext zero
      subst i
      have same : first=a := by simpa [fixed] using hi
      exact same ▸ firstIn
    · simp [fixed,zero] at hi
  have enough : ∀ i,fixed i=none → n≤(choices i).length := by
    intro i absent
    apply otherRoom i
    intro zero
    simp [fixed,zero] at absent
  obtain ⟨chosen,injective,inside,_⟩ := selectWithFixed n choices fixed distinct fixedDistinct fixedMember enough
  exact ⟨chosen,injective,inside⟩

theorem select_joint {V : Type} (n : Nat) (large : 3≤n)
    (choices : Fin n → List V) (distinct : ∀ i,(choices i).Nodup)
    (size : ∀ i : Fin n,(if i.val=0 then 1 else if i.val=1 then n else n-1)≤
      (choices i).length) :
    ∃ chosen : Fin n → V,Function.Injective chosen ∧ ∀ i,chosen i∈choices i := by
  classical
  let f (i : Fin (n-1)) : Fin n := ⟨if i.val=0 then 0 else i.val+1,by split <;>omega⟩
  have first : 0<(choices (f ⟨0,by omega⟩)).length := size ⟨0,by omega⟩
  have later (i : Fin (n-1)) (nz : i.val≠0) : n-1≤(choices (f i)).length := by
    have a : (f i).val≠0 := by simp [f,nz]
    have b : (f i).val≠1 := by simp [f,nz]
    simpa only [a,b,ite_false] using size (f i)
  obtain ⟨a,once,ins⟩:=select_one_small (n-1) (by omega) (fun i=>choices (f i))
    (fun i=>distinct _) first later
  let back (i : Fin n) : Fin (n-1) := ⟨i.val-1,by omega⟩
  have backEq (i : Fin n) (ne : i.val≠1) : f (back i)=i := by
    apply Fin.ext
    simp only [f,back]
    split <;>omega
  let fixed (i : Fin n) := if i.val=1 then none else some (a (back i))
  have unique (i j) (x : V) (hx : fixed i=some x) (hy : fixed j=some x) : i=j := by
    by_cases first : i.val=1
    · simp [fixed,first] at hx
    by_cases last : j.val=1
    · simp [fixed,last] at hy
    simp only [fixed,first,last,ite_false,Option.some.injEq] at hx hy
    exact (backEq _ first).symm.trans ((congrArg f (once (hx.trans hy.symm))).trans (backEq _ last))
  have member (i) (x : V) (hx : fixed i=some x) : x∈choices i := by
    by_cases one : i.val=1
    · simp [fixed,one] at hx
    simp only [fixed,one,ite_false,Option.some.injEq] at hx
    simpa only [backEq i one,hx] using ins (back i)
  have enough (i) (no : fixed i=none) : n≤(choices i).length := by
    by_cases one : i.val=1
    · simpa [one] using size i
    simp [fixed,one] at no
  obtain ⟨g,inj,inG,_⟩:=selectWithFixed n choices fixed distinct unique member enough
  exact ⟨g,inj,inG⟩

#print axioms joint
#print axioms select_joint
end Erdos556External.SmallStablePools
