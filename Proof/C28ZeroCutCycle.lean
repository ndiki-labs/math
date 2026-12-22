module
import all C28CutTripleJoin

namespace Erdos556External.C28ZeroCutCycle
open SimpleGraph
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
universe u

private abbrev Slot := Fin 12 ⊕ (Fin 13 ⊕ Fin 3)

private def sequence : List Slot :=
  [Sum.inr (Sum.inl 0),Sum.inr (Sum.inr 0),Sum.inr (Sum.inr 1),Sum.inr (Sum.inr 2),
    Sum.inr (Sum.inl 1),Sum.inl 0] ++
  (List.finRange 11).flatMap fun j=>
    [Sum.inr (Sum.inl ⟨j.val+2,by have h:=j.isLt;omega⟩),
     Sum.inl ⟨j.val+1,by have h:=j.isLt;omega⟩]

private def rim (i : Fin 28) : Slot := (sequence[i.val]?).getD (Sum.inl 0)

private def Allowed : Slot → Slot → Prop
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl i), .inr (.inr j) => i=0 ∧ j=0
  | .inr (.inr i), .inr (.inl j) => i=2 ∧ j=1
  | .inr (.inr i), .inr (.inr j) => (i=0 ∧ j=1) ∨ (i=1 ∧ j=2)
  | _,_ => False

private instance (i j : Slot) : Decidable (Allowed i j) := by
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> unfold Allowed <;> infer_instance

private theorem rules :
    (∀ i j : Fin 28,rim i=rim j → i=j) ∧ (∀ i : Fin 28,Allowed (rim i) (rim (i+1))) := by
  decide +kernel

theorem cycle_of_join {V : Type u} [Fintype V] (G : SimpleGraph V) (A S B : Finset V)
    (aSize : A.card=12) (sSize : S.card=16)
    (disjointAS : Disjoint A S) (disjointAB : Disjoint A B) (disjointSB : Disjoint S B)
    (cross : ∀ a∈A,∀ s∈S,G.Adj a s)
    {s₀ s₁ x z y : V} (firstS : s₀∈S) (lastS : s₁∈S) (different : s₀≠s₁)
    (firstB : x∈B) (midB : z∈B) (lastB : y∈B) (xz : x≠z) (xy : x≠y) (zy : z≠y)
    (enter : G.Adj s₀ x) (first : G.Adj x z) (last : G.Adj z y) (exit : G.Adj y s₁) :
    ∃ f : Fin 28→V,Function.Injective f ∧ ∀ i,G.Adj (f i) (f (i+1)) := by
  classical
  let tail := (S.erase s₀).erase s₁
  have s₁In : s₁∈S.erase s₀ := Finset.mem_erase.mpr ⟨different.symm,lastS⟩
  have tailSize : tail.card=14 := by
    rw [Finset.card_erase_of_mem s₁In,Finset.card_erase_of_mem firstS,sSize]
  let ls := s₀::s₁::tail.toList.take 11
  have lsSize : ls.length=13 := by
    simp [ls,Finset.length_toList,tailSize]
  have lsOnce : ls.Nodup := by
    have h0 : s₀∉tail := by
      intro h
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have h1 : s₁∉tail := by
      intro h
      exact (Finset.mem_erase.mp h).1 rfl
    have take : List.Sublist (tail.toList.take 11) tail.toList := List.take_sublist _ _
    simp only [ls,List.nodup_cons]
    exact ⟨(fun member=>by
      rcases List.mem_cons.mp member with eq|ht
      · exact different eq
      exact h0 (Finset.mem_toList.mp (take.subset ht))),
      fun member=>h1 (Finset.mem_toList.mp (take.subset member)),tail.nodup_toList.sublist take⟩
  let la := A.toList
  have laSize : la.length=12 := by simp [la,aSize]
  let a (i : Fin 12) := la[i.val]'(by rw [laSize];exact i.isLt)
  let s (i : Fin 13) := ls[i.val]'(by rw [lsSize];exact i.isLt)
  let b (i : Fin 3) := ([x,z,y] : List V)[i.val]'(by have h:=i.isLt;exact h)
  have aMem (i : Fin 12) : a i∈A := Finset.mem_toList.mp (List.getElem_mem _)
  have sMem (i : Fin 13) : s i∈S := by
    have mem : s i∈ls := List.getElem_mem _
    simp only [ls,List.mem_cons] at mem
    rcases mem with h|h|h
    · rwa [h]
    · rwa [h]
    have tailMem := Finset.mem_toList.mp ((List.take_sublist 11 tail.toList).subset h)
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp tailMem).2).2
  have bMem (i : Fin 3) : b i∈B := by
    have mem : b i∈[x,z,y] := List.getElem_mem _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq
    · rwa [eq]
    · rwa [eq]
    rwa [eq]
  have aOnce : Function.Injective a := by
    intro i j eq
    exact Fin.ext (A.nodup_toList.eq_of_getElem_eq (by rw [laSize];exact i.isLt)
      (by rw [laSize];exact j.isLt) eq)
  have sOnce : Function.Injective s := by
    intro i j eq
    exact Fin.ext (lsOnce.eq_of_getElem_eq (by rw [lsSize];exact i.isLt)
      (by rw [lsSize];exact j.isLt) eq)
  have bOnce : Function.Injective b := by
    have once : ([x,z,y] : List V).Nodup := by simp [xz,xy,zy]
    intro i j eq
    exact Fin.ext (once.eq_of_getElem_eq i.isLt j.isLt eq)
  let project : Slot→V := Sum.elim a (Sum.elim s b)
  have aS (u : Fin 12) (v : Fin 13) : a u≠s v := by
    intro eq
    exact Finset.disjoint_left.mp disjointAS (aMem u) (eq.symm ▸ sMem v)
  have aB (u : Fin 12) (v : Fin 3) : a u≠b v := by
    intro eq
    exact Finset.disjoint_left.mp disjointAB (aMem u) (eq.symm ▸ bMem v)
  have sB (u : Fin 13) (v : Fin 3) : s u≠b v := by
    intro eq
    exact Finset.disjoint_left.mp disjointSB (sMem u) (eq.symm ▸ bMem v)
  have projectOnce : Function.Injective project := by
    rintro (u|(u|u)) (v|(v|v)) eq
    · exact congrArg Sum.inl (aOnce eq)
    · exact False.elim (aS u v eq)
    · exact False.elim (aB u v eq)
    · exact False.elim (aS v u eq.symm)
    · exact congrArg Sum.inr (congrArg Sum.inl (sOnce eq))
    · exact False.elim (sB u v eq)
    · exact False.elim (aB v u eq.symm)
    · exact False.elim (sB v u eq.symm)
    exact congrArg Sum.inr (congrArg Sum.inr (bOnce eq))
  have edges (u v : Slot) (allowed : Allowed u v) : G.Adj (project u) (project v) := by
    rcases u with u|(u|u) <;> rcases v with v|(v|v) <;> change Allowed _ _ at allowed <;>
      simp only [Allowed] at allowed
    · exact cross _ (aMem u) _ (sMem v)
    · exact (cross _ (aMem v) _ (sMem u)).symm
    · rcases allowed with ⟨rfl,rfl⟩
      exact enter
    · rcases allowed with ⟨rfl,rfl⟩
      exact exit
    rcases allowed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact first
    exact last
  exact ⟨project ∘ rim,projectOnce.comp rules.1,fun i=>edges _ _ (rules.2 i)⟩

theorem cycle {V : Type u} [Fintype V] (G : SimpleGraph V) (A S B : Finset V)
    (aSize : A.card=12) (sSize : S.card=16) (bLo : 16≤B.card) (bHi : B.card<96)
    (disjointAS : Disjoint A S) (disjointAB : Disjoint A B) (disjointSB : Disjoint S B)
    (cover : ∀ x : V,x∈A ∨ x∈S ∨ x∈B) (separate : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (cross : ∀ a∈A,∀ s∈S,G.Adj a s)
    (connected : ∀ D : Set V,D.ncard<16 → (G.induce Dᶜ).Connected)
    (minimum : ∀ b : ↥B,6≤TwoPathExtension.degree (G.induce (B : Set V)).Adj b) :
    ∃ f : Fin 28→V,Function.Injective f ∧ ∀ i,G.Adj (f i) (f (i+1)) := by
  obtain ⟨a,aS,b,bS,ab,x,xB,z,zB,y,yB,xz,xy,zy,enter,first,last,exit⟩ :=
    C28CutTripleJoin.joined G A S B sSize bLo bHi disjointSB cover separate connected minimum
  exact cycle_of_join G A S B aSize sSize disjointAS disjointAB disjointSB cross
    aS bS ab xB zB yB xz xy zy enter first last exit

#print axioms cycle
end Erdos556External.C28ZeroCutCycle
