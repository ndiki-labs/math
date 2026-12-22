module
import all C13F0Transport
import all C13ContractionCycle

/-! Christian Hissibini, private. Lift a six-by-seven kernel through
one contraction under the actual circumference bound k=13. -/
namespace Erdos556External.C13F0Lift

open SimpleGraph
open C13F0Transport (Kernel)
open C13ContractibleEdge (contracted)
set_option autoImplicit false

private theorem split_neighbours {V : Type*} {G : SimpleGraph V} {x : V}
    {y v : ↥({x}ᶜ : Set V)} (adj : (contracted G x y).Adj y v) :
    G.Adj y.val v.val ∨ G.Adj x v.val := by
  rcases adj with ⟨ne,old|⟨_,fromX⟩|⟨same,_⟩⟩
  · exact Or.inl old
  · exact Or.inr fromX
  exact (ne same.symm).elim

private theorem old_edge {V : Type*} {G : SimpleGraph V} {x : V}
    {y u v : ↥({x}ᶜ : Set V)} (uFree : u≠y) (vFree : v≠y)
    (adj : (contracted G x y).Adj u v) : G.Adj u.val v.val := by
  rcases adj with ⟨_,old|⟨same,_⟩|⟨same,_⟩⟩
  · exact old
  · exact (uFree same).elim
  exact (vFree same).elim

private def intact {V : Type*} (G : SimpleGraph V) (x : V) (y : ↥({x}ᶜ : Set V)) :
    (contracted G x y).induce ({y}ᶜ : Set ↥({x}ᶜ : Set V)) →g G where
  toFun v := v.val.val
  map_rel' := by
    intro a b adj
    exact old_edge a.property b.property adj

private theorem close_split {V : Type*} {G : SimpleGraph V} {x : V} {y a b : ↥({x}ᶜ : Set V)}
    (join : G.Adj x y.val) (xTo : G.Adj x a.val) (yTo : G.Adj y.val b.val)
    (P : (contracted G x y).Walk a b) (path : P.IsPath) (length : P.length=10) (free : y∉P.support) :
    ∃ C : G.Walk x x,C.IsCycle ∧ C.length=13 := by
  let avoid (v : ↥({x}ᶜ : Set V)) (mem : v∈P.support) :
      v∈({y}ᶜ : Set ↥({x}ᶜ : Set V)) := fun eq=>free (eq ▸ mem)
  let sub := P.induce _ avoid
  have subPath : sub.IsPath := by
    apply Walk.IsPath.of_map (f:=(Embedding.induce _).toHom)
    simpa [sub] using path
  let Q : G.Walk a.val b.val := sub.map (intact G x y)
  have simple : Q.IsPath := subPath.map (fun _ _ eq=>Subtype.ext (Subtype.ext eq))
  have fresh (v : V) (mem : v∈Q.support) : v≠x ∧ v≠y.val := by
    change v∈(sub.map (intact G x y)).support at mem
    rw [Walk.support_map] at mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨i.val.property,fun eq=>i.property (Subtype.ext eq)⟩
  have subLen : sub.length=10 := by
    have l := Walk.length_map (f:=(Embedding.induce _).toHom) (p:=sub)
    have preserved : P.length=sub.length := by simpa [sub] using l
    exact preserved.symm.trans length
  have qLen : Q.length=10 := (Walk.length_map (intact G x y) sub).trans subLen
  let R := (Q.concat yTo.symm).concat join.symm
  let C := R.cons xTo
  have freeY : y.val∉Q.support := fun h=>(fresh _ h).2 rfl
  have freeX : x∉(Q.concat yTo.symm).support := by
    rw [Walk.support_concat,List.mem_append,List.mem_singleton]
    exact fun h=>h.elim (fun h=>(fresh _ h).1 rfl) join.ne
  have rPath : R.IsPath := (simple.concat freeY yTo.symm).concat freeX join.symm
  have len : C.length=13 := by
    change ((Q.concat yTo.symm).concat join.symm).length+1=13
    simp [Walk.length_concat,qLen]
  exact ⟨C,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [C] using rPath,by omega⟩,len⟩

private theorem one_origin {V : Type*} {G : SimpleGraph V} {x : V} {y : ↥({x}ᶜ : Set V)}
    (join : G.Adj x y.val) (ceiling : ∀ {z : V} (C : G.Walk z z), C.IsCycle → C.length<13)
    {n : Nat} (B : Fin n ↪ ↥({x}ᶜ : Set V))
    (returnPath : ∀ i j,i≠j → ∃ P : (contracted G x y).Walk (B i) (B j),
      P.IsPath ∧ P.length=10 ∧ y∉P.support) :
    (∀ i,(contracted G x y).Adj y (B i) → G.Adj y.val (B i).val) ∨
    (∀ i,(contracted G x y).Adj y (B i) → G.Adj x (B i).val) := by
  classical
  by_contra neither
  push Not at neither
  obtain ⟨⟨i,edgeI,notY⟩,⟨j,edgeJ,notX⟩⟩ := neither
  have xTo := (split_neighbours edgeI).resolve_left notY
  have yTo := (split_neighbours edgeJ).resolve_right notX
  have ne : i≠j := fun eq=>notY (eq.symm ▸ yTo)
  obtain ⟨P,path,len,free⟩ := returnPath i j ne
  obtain ⟨C,cycle,size⟩ := close_split join xTo yTo P path len free
  have upper := ceiling C cycle
  omega

private noncomputable def choose_origin {V : Type*} (x : V) (y : ↥({x}ᶜ : Set V)) (useX : Bool) :
    ↥({x}ᶜ : Set V) ↪ V := by
  classical
  let f (v : ↥({x}ᶜ : Set V)) : V := if useX && decide (v=y) then x else v.val
  refine ⟨f,?_⟩
  intro u v same
  by_cases hx : useX=true
  · by_cases hu : u=y <;> by_cases hv : v=y
    · exact hu.trans hv.symm
    · exact (v.property (by simpa [f,hx,hu,hv] using same.symm)).elim
    · exact (u.property (by simpa [f,hx,hu,hv] using same)).elim
    exact Subtype.ext (by simpa [f,hx,hu,hv] using same)
  have no : useX=false := Bool.eq_false_of_not_eq_true hx
  exact Subtype.ext (by simpa [f,no] using same)

private theorem choose_away {V : Type*} {x : V} {y v : ↥({x}ᶜ : Set V)}
    (useX : Bool) (h : v≠y) : choose_origin x y useX v=v.val := by
  classical
  simp [choose_origin,h]

private theorem choose_on_join {V : Type*} {x : V} (y : ↥({x}ᶜ : Set V)) :
    choose_origin x y true y=x ∧ choose_origin x y false y=y.val := by
  classical
  simp [choose_origin]

theorem lift_kernel {V : Type*} (G : SimpleGraph V) (x : V) (y : ↥({x}ᶜ : Set V))
    (join : G.Adj x y.val) (ceiling : ∀ {z : V} (C : G.Walk z z),C.IsCycle → C.length<13)
    (K : Kernel (contracted G x y)) : Nonempty (Kernel G) := by
  classical
  have carry (useX : Bool)
      (fromB : y∈Set.range K.A →
        ∀ j,(contracted G x y).Adj y (K.B j) → G.Adj (choose_origin x y useX y) (K.B j).val)
      (fromA : y∈Set.range K.B →
        ∀ i,(contracted G x y).Adj y (K.A i) → G.Adj (choose_origin x y useX y) (K.A i).val) :
      Nonempty (Kernel G) := by
    apply Kernel.transport K G (choose_origin x y useX)
    intro i j cross
    by_cases ai : K.A i=y
    · have bj : K.B j≠y := fun eq=>K.separate i j (ai.trans eq.symm)
      rw [ai,choose_away _ bj]
      exact fromB ⟨i,ai⟩ j (Eq.mp (congrArg (fun z=>(contracted G x y).Adj z (K.B j)) ai) cross)
    by_cases bj : K.B j=y
    · rw [bj,choose_away _ ai]
      exact (fromA ⟨j,bj⟩ i (Eq.mp (congrArg (fun z=>(contracted G x y).Adj z (K.A i)) bj) cross.symm)).symm
    rw [choose_away _ ai,choose_away _ bj]
    exact old_edge ai bj cross
  by_cases onA : y∈Set.range K.A
  · obtain ⟨i,hi⟩ := onA
    have notB : y∉Set.range K.B := fun ⟨j,hj⟩=>K.separate i j (hi.trans hj.symm)
    have alt := one_origin join ceiling K.B (fun k l ne=>by
      obtain ⟨P,p,n,free⟩ := C13F0Transport.on_large_avoiding K ne i
      exact ⟨P,p,n,fun mem=>free (Eq.mpr (congrArg (fun z=>z∈P.support) hi) mem)⟩)
    rcases alt with old|fromX
    · exact carry false (fun _=>by simpa only [(choose_on_join y).2] using old)
        (fun h=>(notB h).elim)
    exact carry true (fun _=>by simpa only [(choose_on_join y).1] using fromX)
      (fun h=>(notB h).elim)
  by_cases onB : y∈Set.range K.B
  · obtain ⟨j,hj⟩ := onB
    have alt := one_origin join ceiling K.A (fun k l ne=>by
      obtain ⟨P,p,n,free⟩ := C13F0Transport.on_small_avoiding K ne j
      exact ⟨P,p,n,fun mem=>free (Eq.mpr (congrArg (fun z=>z∈P.support) hj) mem)⟩)
    rcases alt with old|fromX
    · exact carry false (fun h=>(onA h).elim)
        (fun _=>by simpa only [(choose_on_join y).2] using old)
    exact carry true (fun h=>(onA h).elim)
      (fun _=>by simpa only [(choose_on_join y).1] using fromX)
  exact carry false (fun h=>(onA h).elim) (fun h=>(onB h).elim)

#check lift_kernel
#print axioms lift_kernel
end Erdos556External.C13F0Lift
