module
import all C13ExteriorRimSplice

/-! Christian Hissibini, private. Replace two different edges of a heptagon by ears with disjoint
interiors. Four plus four, or three plus five, yields a simple 13-cycle. -/
namespace Erdos556External.C13HeptagonTwoEars

open RamseyC12 C12RostaFrame C12RimSplice
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Ear {n : Nat} {G : Graph n} (r : Rim G 7) (i : Fin 7) (w : Nat) where
  inside : Fin (w+1) ↪ Fin n
  starts : (relation G).Adj (r.vertices i) (inside 0)
  follows : ∀ k : Fin w,(relation G).Adj (inside k.castSucc) (inside k.succ)
  finishes : (relation G).Adj (inside (Fin.last w)) (r.vertices (cycleStep i 1))

private abbrev Point (a b : Nat) := Fin 7 ⊕ (Fin (a+1) ⊕ Fin (b+1))
private def left {a b : Nat} (i : Fin (a+1)) : Point a b := .inr (.inl i)
private def right {a b : Nat} (i : Fin (b+1)) : Point a b := .inr (.inr i)

private def layout (a b : Nat) (i j : Fin 7) : List (Point a b) :=
  (List.finRange 7).flatMap (fun r=>.inl r ::
    if r=i then (List.finRange (a+1)).map left else if r=j then (List.finRange (b+1)).map right else [])

private def labels {a b : Nat} (i j : Fin 7) (size : (layout a b i j).length=13) : Fin 13→Point a b :=
  fun k=>(layout a b i j).get (k.cast size.symm)

private def follows {a b : Nat} (i j : Fin 7) : Point a b→Point a b→Bool
  | .inl c,.inl d => decide (c≠i ∧ c≠j ∧ d=cycleStep c 1)
  | .inl c,.inr (.inl u) => decide (c=i ∧ u=0)
  | .inl c,.inr (.inr v) => decide (c=j ∧ v=0)
  | .inr (.inl u),.inl c => decide (u=Fin.last a ∧ c=cycleStep i 1)
  | .inr (.inr v),.inl c => decide (v=Fin.last b ∧ c=cycleStep j 1)
  | .inr (.inl u),.inr (.inl v) => decide (u.val+1=v.val)
  | .inr (.inr u),.inr (.inr v) => decide (u.val+1=v.val)
  | _,_ => false

private def LayoutOK (a b : Nat) (i j : Fin 7) : Prop :=
  ∃ size : (layout a b i j).length=13,Function.Injective (labels i j size) ∧
    ∀ k,follows i j (labels i j size k) (labels i j size (cycleStep k 1))=true

private instance (a b : Nat) (i j : Fin 7) : Decidable (LayoutOK a b i j) := by
  unfold LayoutOK
  infer_instance

private theorem both_four : ∀ i j : Fin 7,i≠j → LayoutOK 2 2 i j := by decide +kernel
private theorem three_five : ∀ i j : Fin 7,i≠j → LayoutOK 1 3 i j := by decide +kernel

private theorem step_cast {w : Nat} {u v : Fin (w+1)} (step : u.val+1=v.val) :
    ∃ k : Fin w,k.castSucc=u ∧ k.succ=v := by
  let k : Fin w := ⟨u.val,by have := v.isLt;omega⟩
  exact ⟨k,Fin.ext rfl,Fin.ext step⟩

private theorem realize {n aLength bLength : Nat} (G : Graph n) (r : Rim G 7) {i j : Fin 7}
    (A : Ear r i aLength) (B : Ear r j bLength) (layoutOK : LayoutOK aLength bLength i j)
    (apartA : Disjoint (Set.range r.vertices) (Set.range A.inside))
    (apartB : Disjoint (Set.range r.vertices) (Set.range B.inside))
    (apart : Disjoint (Set.range A.inside) (Set.range B.inside)) : G.ContainsCycle 13 := by
  obtain ⟨size,test,steps⟩ := layoutOK
  let place : Point aLength bLength→Fin n := Sum.elim r.vertices (Sum.elim A.inside B.inside)
  have distinct : Function.Injective place := by
    intro x y h
    cases x with
    | inl r₁ =>
      cases y with
      | inl r₂ => exact congrArg Sum.inl (r.vertices.injective h)
      | inr rest =>
        cases rest with
        | inl a => exact (Set.disjoint_left.mp apartA ⟨r₁,rfl⟩ ⟨a,h.symm⟩).elim
        | inr b => exact (Set.disjoint_left.mp apartB ⟨r₁,rfl⟩ ⟨b,h.symm⟩).elim
    | inr rest =>
      cases rest with
      | inl a =>
        cases y with
        | inl r₂ => exact (Set.disjoint_left.mp apartA ⟨r₂,rfl⟩ ⟨a,h⟩).elim
        | inr other =>
          cases other with
          | inl a' => exact congrArg (fun z=>Sum.inr (Sum.inl z)) (A.inside.injective h)
          | inr b => exact (Set.disjoint_left.mp apart ⟨a,rfl⟩ ⟨b,h.symm⟩).elim
      | inr b =>
        cases y with
        | inl r₂ => exact (Set.disjoint_left.mp apartB ⟨r₂,rfl⟩ ⟨b,h⟩).elim
        | inr other =>
          cases other with
          | inl a => exact (Set.disjoint_left.mp apart ⟨a,rfl⟩ ⟨b,h⟩).elim
          | inr b' => exact congrArg (fun z=>Sum.inr (Sum.inr z)) (B.inside.injective h)
  have physical (x y : Point aLength bLength) (ok : follows i j x y=true) : (relation G).Adj (place x) (place y) := by
    rcases x with x|x <;> rcases y with y|y
    · have eq : y=cycleStep x 1 := (of_decide_eq_true ok : x≠i ∧ x≠j ∧ y=cycleStep x 1).2.2
      exact r.follows x y (congrArg Fin.val eq)
    · rcases y with y|y
      · obtain ⟨rfl,rfl⟩ : x=i ∧ y=0 := of_decide_eq_true ok
        exact A.starts
      obtain ⟨rfl,rfl⟩ : x=j ∧ y=0 := of_decide_eq_true ok
      exact B.starts
    · rcases x with x|x
      · obtain ⟨rfl,rfl⟩ : x=Fin.last aLength ∧ y=cycleStep i 1 := of_decide_eq_true ok
        exact A.finishes
      obtain ⟨rfl,rfl⟩ : x=Fin.last bLength ∧ y=cycleStep j 1 := of_decide_eq_true ok
      exact B.finishes
    rcases x with x|x <;> rcases y with y|y
    · obtain ⟨k,rfl,rfl⟩ := step_cast (of_decide_eq_true ok : x.val+1=y.val)
      exact A.follows k
    · cases ok
    · cases ok
    obtain ⟨k,rfl,rfl⟩ := step_cast (of_decide_eq_true ok : x.val+1=y.val)
    exact B.follows k
  exact (exact_iff G).mp ⟨place ∘ labels i j size,distinct.comp test,
    fun k=>physical _ _ (steps k)⟩

theorem closes_four_four {n : Nat} (G : Graph n) (r : Rim G 7) {i j : Fin 7}
    (different : i≠j) (A : Ear r i 2) (B : Ear r j 2)
    (apartA : Disjoint (Set.range r.vertices) (Set.range A.inside))
    (apartB : Disjoint (Set.range r.vertices) (Set.range B.inside))
    (apart : Disjoint (Set.range A.inside) (Set.range B.inside)) : G.ContainsCycle 13 :=
  realize G r A B (both_four i j different) apartA apartB apart

theorem closes_three_five {n : Nat} (G : Graph n) (r : Rim G 7) {i j : Fin 7}
    (different : i≠j) (A : Ear r i 1) (B : Ear r j 3)
    (apartA : Disjoint (Set.range r.vertices) (Set.range A.inside))
    (apartB : Disjoint (Set.range r.vertices) (Set.range B.inside))
    (apart : Disjoint (Set.range A.inside) (Set.range B.inside)) : G.ContainsCycle 13 :=
  realize G r A B (three_five i j different) apartA apartB apart

#print axioms closes_four_four
#print axioms closes_three_five
end Erdos556External.C13HeptagonTwoEars
