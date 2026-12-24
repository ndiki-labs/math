module
import all C13F0Paths
import Mathlib.Logic.Equiv.Fin.Basic

/-! Christian Hissibini, private. Give the reflected six-by-seven
paths arbitrary prescribed endpoints in a real graph. -/
namespace Erdos556External.C13F0Transport

open SimpleGraph
open C13F0Paths (cut code cross prescribed)
set_option autoImplicit false

private noncomputable def holes {V : Type*} (G : SimpleGraph V)
    (A : Fin 6 ↪ V) (B : Fin 7 ↪ V) : Finset (Fin 6 × Fin 7) := by
  classical
  exact Finset.univ.filter (fun ij=>¬G.Adj (A ij.1) (B ij.2))

structure Kernel {V : Type*} (G : SimpleGraph V) where
  A : Fin 6 ↪ V
  B : Fin 7 ↪ V
  separate : ∀ i j,A i≠B j
  budget : (holes G A B).card≤3

def Kernel.vertices {V : Type*} {G : SimpleGraph V} (K : Kernel G) : Set V :=
  Set.range K.A ∪ Set.range K.B

private def label {V : Type*} (A : Fin 6 ↪ V) (B : Fin 7 ↪ V) (i : Fin 13) : V :=
  Fin.addCases A B i

private def position (p : Fin 6 × Fin 7) : Fin 42 := finProdFinEquiv p

private theorem code_cross (i : Fin 6) (j : Fin 7) :
    code (i.castAdd 7) (j.natAdd 6)=(position (i,j)).val := by
  have order : i.val≤6+j.val := by omega
  change 7*min i.val (6+j.val)+(max i.val (6+j.val)-6)=j.val+7*i.val
  rw [min_eq_left order,max_eq_right order]
  omega

private noncomputable def missing {V : Type*} {G : SimpleGraph V} (K : Kernel G) : Finset (Fin 42) :=
  (holes G K.A K.B).map finProdFinEquiv.toEmbedding

private theorem direction {V : Type*} {G : SimpleGraph V} (K : Kernel G) {u v : Fin 13}
    (lo : u.val<6) (hi : 6≤v.val) (clean : ∀ e∈missing K,code u v≠e.val) :
    G.Adj (label K.A K.B u) (label K.A K.B v) := by
  classical
  let i : Fin 6 := ⟨u.val,lo⟩
  let j : Fin 7 := ⟨v.val-6,by omega⟩
  have inA : i.castAdd 7=u := Fin.ext rfl
  have inB : j.natAdd 6=v := Fin.ext (by change 6+(v.val-6)=v.val;omega)
  rw [←inA,←inB]
  change G.Adj (Fin.addCases K.A K.B (i.castAdd 7)) (Fin.addCases K.A K.B (j.natAdd 6))
  simp only [Fin.addCases_left,Fin.addCases_right]
  by_contra absent
  have mem : (i,j)∈holes G K.A K.B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩
  apply clean (position (i,j)) (Finset.mem_map.mpr ⟨(i,j),mem,rfl⟩)
  rw [←inA,←inB,code_cross]

private noncomputable def toGraph {V : Type*} {G : SimpleGraph V} (K : Kernel G) :
    cut (missing K) →g G where
  toFun := label K.A K.B
  map_rel' := by
    intro u v edge
    rcases edge with ⟨⟨low,high⟩|⟨low,high⟩,known⟩
    · exact direction K low high known
    exact (direction K low high (by simpa [C13F0Paths.code,min_comm,max_comm] using known)).symm

private theorem labels_injective {V : Type*} {G : SimpleGraph V} (K : Kernel G) :
    Function.Injective (toGraph K) := by
  intro u v same
  induction u using (@Fin.addCases 6 7) with
  | left i =>
    induction v using (@Fin.addCases 6 7) with
    | left j => exact congrArg (Fin.castAdd 7) (K.A.injective (by
        simpa [toGraph,label] using same))
    | right j => exact (K.separate i j (by simpa [toGraph,label] using same)).elim
  | right i =>
    induction v using (@Fin.addCases 6 7) with
    | left j => exact (K.separate j i (by simpa [toGraph,label] using same.symm)).elim
    | right j => exact congrArg (Fin.natAdd 6) (K.B.injective (by
        simpa [toGraph,label] using same))

private theorem support_in_kernel {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    {x y : Fin 13} (P : (cut (missing K)).Walk x y) :
    ∀ v∈(P.map (toGraph K)).support,v∈K.vertices := by
  intro v hv
  rw [Walk.support_map] at hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  induction i using (@Fin.addCases 6 7) with
  | left j => exact Or.inl ⟨j,by simp [toGraph,label]⟩
  | right j => exact Or.inr ⟨j,by simp [toGraph,label]⟩

private noncomputable def reindex {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    (a : Equiv.Perm (Fin 6)) (b : Equiv.Perm (Fin 7)) : Kernel G := by
  classical
  let A := a.toEmbedding.trans K.A
  let B := b.toEmbedding.trans K.B
  refine ⟨A,B,fun i j=>K.separate (a i) (b j),?_⟩
  have eq : (holes G A B).map (Equiv.prodCongr a b).toEmbedding=holes G K.A K.B := by
    ext p
    rw [Finset.mem_map]
    constructor
    · rintro ⟨ij,im,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp im).2⟩
    intro mem
    let ij := (Equiv.prodCongr a b).symm p
    refine ⟨ij,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      (Equiv.prodCongr a b).apply_symm_apply p⟩
    simpa [A,B,ij] using (Finset.mem_filter.mp mem).2
  have same := congrArg Finset.card eq
  rw [Finset.card_map] at same
  rw [same]
  exact K.budget

private theorem range_reindex {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    (a : Equiv.Perm (Fin 6)) (b : Equiv.Perm (Fin 7)) : (reindex K a b).vertices⊆K.vertices := by
  rintro v (⟨i,h⟩|⟨j,h⟩)
  · exact Or.inl ⟨a i,h⟩
  exact Or.inr ⟨b j,h⟩

private theorem endpoints {m : Nat} (room : 2≤m) (x y : Fin m) (different : x≠y) :
    ∃ f : Equiv.Perm (Fin m),f ⟨0,by omega⟩=x ∧ f ⟨1,by omega⟩=y := by
  classical
  let zero : Fin m := ⟨0,by omega⟩
  let one : Fin m := ⟨1,by omega⟩
  let f := Equiv.swap zero x
  have h0 : f zero=x := Equiv.swap_apply_left _ _
  have h1 : f one≠x := by
    intro equal
    have neq : one≠zero := fun e=>by have h := congrArg Fin.val e; simp [one,zero] at h
    exact neq (f.injective (equal.trans h0.symm))
  refine ⟨f.trans (Equiv.swap (f one) y),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (f one) y (f zero)=x
  rw [h0,Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) different]

private theorem carry {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    (a : Equiv.Perm (Fin 6)) (b : Equiv.Perm (Fin 7)) {s t : Fin 13} {d : Nat}
    (result : ∃ P : (cut (missing (reindex K a b))).Walk s t,P.IsPath ∧ P.length=d) :
    ∃ P : G.Walk (label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) s)
        (label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) t),
      P.IsPath ∧ P.length=d ∧ ∀ v∈P.support,v∈K.vertices := by
  let L := reindex K a b
  obtain ⟨P,path,length⟩ := result
  let Q := P.map (toGraph L)
  exact ⟨Q,path.map (labels_injective L),(Walk.length_map (toGraph L) P).trans length,fun v mem=>
    range_reindex K a b (support_in_kernel L P v mem)⟩

theorem on_small {V : Type*} {G : SimpleGraph V} (K : Kernel G) {i j : Fin 6} (ne : i≠j) :
    ∃ P : G.Walk (K.A i) (K.A j),P.IsPath ∧ P.length=10 ∧ ∀ v∈P.support,v∈K.vertices := by
  obtain ⟨a,h0,h1⟩ := endpoints (by decide : 2≤6) i j ne
  let b : Equiv.Perm (Fin 7) := Equiv.refl _
  let L := reindex K a b
  have few : (missing L).card≤3 := by simpa [missing] using L.budget
  obtain ⟨P,p,len,on⟩ := carry K a b (prescribed (missing L) few).1
  have first : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 0=K.A i := by
    change K.A (a 0)=K.A i
    exact congrArg K.A h0
  have last : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 1=K.A j := by
    change K.A (a 1)=K.A j
    exact congrArg K.A h1
  exact ⟨P.copy first last,by simpa using p,by simpa using len,by simpa using on⟩

theorem across {V : Type*} {G : SimpleGraph V} (K : Kernel G) (i : Fin 6) (j : Fin 7) :
    ∃ P : G.Walk (K.A i) (K.B j),P.IsPath ∧ P.length=11 ∧ ∀ v∈P.support,v∈K.vertices := by
  classical
  let a := Equiv.swap 0 i
  let b := Equiv.swap 0 j
  let L := reindex K a b
  have few : (missing L).card≤3 := by simpa [missing] using L.budget
  obtain ⟨P,p,len,on⟩ := carry K a b (prescribed (missing L) few).2.1
  have first : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 0=K.A i :=
    congrArg K.A (Equiv.swap_apply_left 0 i)
  have last : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 6=K.B j :=
    congrArg K.B (Equiv.swap_apply_left 0 j)
  exact ⟨P.copy first last,by simpa using p,by simpa using len,by simpa using on⟩

theorem on_large {V : Type*} {G : SimpleGraph V} (K : Kernel G) {i j : Fin 7} (ne : i≠j) :
    ∃ P : G.Walk (K.B i) (K.B j),P.IsPath ∧ P.length=12 ∧ ∀ v∈P.support,v∈K.vertices := by
  obtain ⟨b,h0,h1⟩ := endpoints (by decide : 2≤7) i j ne
  let a : Equiv.Perm (Fin 6) := Equiv.refl _
  let L := reindex K a b
  have few : (missing L).card≤3 := by simpa [missing] using L.budget
  obtain ⟨P,p,len,on⟩ := carry K a b (prescribed (missing L) few).2.2
  have first : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 6=K.B i :=
    congrArg K.B h0
  have last : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 7=K.B j :=
    congrArg K.B h1
  exact ⟨P.copy first last,by simpa using p,by simpa using len,by simpa using on⟩

private theorem carry_avoiding {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    (a : Equiv.Perm (Fin 6)) (b : Equiv.Perm (Fin 7)) {s t forbidden : Fin 13}
    (result : ∃ P : (cut (missing (reindex K a b))).Walk s t,
      P.IsPath ∧ P.length=10 ∧ forbidden∉P.support) :
    ∃ P : G.Walk (label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) s)
        (label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) t),
      P.IsPath ∧ P.length=10 ∧ label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) forbidden∉P.support := by
  let L := reindex K a b
  obtain ⟨P,path,length,free⟩ := result
  let Q := P.map (toGraph L)
  refine ⟨Q,path.map (labels_injective L),(Walk.length_map (toGraph L) P).trans length,?_⟩
  intro mem
  change toGraph L forbidden∈Q.support at mem
  rw [Walk.support_map] at mem
  obtain ⟨v,member,h⟩ := List.mem_map.mp mem
  exact free (labels_injective L h ▸ member)

theorem on_small_avoiding {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    {i j : Fin 6} (ne : i≠j) (unused : Fin 7) :
    ∃ P : G.Walk (K.A i) (K.A j),P.IsPath ∧ P.length=10 ∧ K.B unused∉P.support := by
  classical
  obtain ⟨a,h0,h1⟩ := endpoints (by decide : 2≤6) i j ne
  let b := Equiv.swap 0 unused
  let L := reindex K a b
  have few : (missing L).card≤3 := by simpa [missing] using L.budget
  obtain ⟨P,p,len,free⟩ := carry_avoiding K a b (C13F0Paths.prescribed_avoiding (missing L) few).1
  have first : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 0=K.A i :=
    congrArg K.A h0
  have last : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 1=K.A j :=
    congrArg K.A h1
  have avoid : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 6=K.B unused :=
    congrArg K.B (Equiv.swap_apply_left 0 unused)
  rw [avoid] at free
  exact ⟨P.copy first last,by simpa using p,by simpa using len,by simpa using free⟩

theorem on_large_avoiding {V : Type*} {G : SimpleGraph V} (K : Kernel G)
    {i j : Fin 7} (ne : i≠j) (unused : Fin 6) :
    ∃ P : G.Walk (K.B i) (K.B j),P.IsPath ∧ P.length=10 ∧ K.A unused∉P.support := by
  classical
  obtain ⟨b,h0,h1⟩ := endpoints (by decide : 2≤7) i j ne
  let a := Equiv.swap 0 unused
  let L := reindex K a b
  have few : (missing L).card≤3 := by simpa [missing] using L.budget
  obtain ⟨P,p,len,free⟩ := carry_avoiding K a b (C13F0Paths.prescribed_avoiding (missing L) few).2
  have first : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 6=K.B i :=
    congrArg K.B h0
  have last : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 7=K.B j :=
    congrArg K.B h1
  have avoid : label (a.toEmbedding.trans K.A) (b.toEmbedding.trans K.B) 0=K.A unused :=
    congrArg K.A (Equiv.swap_apply_left 0 unused)
  rw [avoid] at free
  exact ⟨P.copy first last,by simpa using p,by simpa using len,by simpa using free⟩

/-- A single injective map preserves a kernel once it preserves all its present cross-edges. -/
theorem Kernel.transport {V W : Type*} {G : SimpleGraph V} (K : Kernel G)
    (H : SimpleGraph W) (f : V ↪ W)
    (adj : ∀ i j,G.Adj (K.A i) (K.B j) → H.Adj (f (K.A i)) (f (K.B j))) :
    Nonempty (Kernel H) := by
  classical
  let A := K.A.trans f
  let B := K.B.trans f
  have sub : holes H A B ⊆ holes G K.A K.B := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun edge=>
      (Finset.mem_filter.mp hp).2 (adj p.1 p.2 edge)⟩
  exact ⟨⟨A,B,fun i j eq=>K.separate i j (f.injective eq),le_trans (Finset.card_le_card sub) K.budget⟩⟩

#print axioms on_small_avoiding
#print axioms on_large_avoiding

#print axioms on_small
#print axioms across
#print axioms on_large
end Erdos556External.C13F0Transport
