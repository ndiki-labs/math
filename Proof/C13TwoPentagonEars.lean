module
import all C13DenseRimFrom45

/-! Christian Hissibini, private. Replacing two distinct edges of a
pentagon by disjoint five-edge ears gives an actual simple 13-cycle. -/
namespace Erdos556External.C13TwoPentagonEars

open RamseyC12 C12RostaFrame C12RimSplice
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Ear {n : Nat} {G : Graph n} (r : Rim G 5) (i : Fin 5) where
  inside : Fin 4 ↪ Fin n
  starts : (relation G).Adj (r.vertices i) (inside 0)
  follows : ∀ k : Fin 3,(relation G).Adj (inside k.castSucc) (inside k.succ)
  finishes : (relation G).Adj (inside 3) (r.vertices (cycleStep i 1))

private abbrev Point := Fin 5 ⊕ (Fin 4 ⊕ Fin 4)
private def left (i : Fin 4) : Point := .inr (.inl i)
private def right (i : Fin 4) : Point := .inr (.inr i)

private def layout (i j : Fin 5) : List Point :=
  (List.finRange 5).flatMap (fun a=>.inl a ::
    if a=i then (List.finRange 4).map left else if a=j then (List.finRange 4).map right else [])

private theorem correctSize : ∀ i j : Fin 5,i≠j → (layout i j).length=13 := by decide +kernel

private def labels (i j : Fin 5) (different : i≠j) : Fin 13→Point :=
  fun k=>(layout i j).get (k.cast (correctSize i j different).symm)

private def follows (i j : Fin 5) : Point→Point→Bool
  | .inl a,.inl b => decide (a≠i ∧ a≠j ∧ b=cycleStep a 1)
  | .inl a,.inr (.inl u) => decide (a=i ∧ u=0)
  | .inl a,.inr (.inr v) => decide (a=j ∧ v=0)
  | .inr (.inl u),.inl a => decide (u=3 ∧ a=cycleStep i 1)
  | .inr (.inr v),.inl a => decide (v=3 ∧ a=cycleStep j 1)
  | .inr (.inl u),.inr (.inl v) => decide (u.val+1=v.val)
  | .inr (.inr u),.inr (.inr v) => decide (u.val+1=v.val)
  | _,_ => false

private theorem checked : ∀ (i j : Fin 5) (different : i≠j),
    Function.Injective (labels i j different) ∧
    ∀ k,follows i j (labels i j different k) (labels i j different (cycleStep k 1))=true := by
  decide +kernel

private theorem step_cast {u v : Fin 4} (step : u.val+1=v.val) :
    ∃ k : Fin 3,k.castSucc=u ∧ k.succ=v := by
  let k : Fin 3 := ⟨u.val,by have := v.isLt;omega⟩
  exact ⟨k,Fin.ext rfl,Fin.ext step⟩

theorem closes {n : Nat} (G : Graph n) (r : Rim G 5) {i j : Fin 5}
    (different : i≠j) (A : Ear r i) (B : Ear r j)
    (apartA : Disjoint (Set.range r.vertices) (Set.range A.inside))
    (apartB : Disjoint (Set.range r.vertices) (Set.range B.inside))
    (apart : Disjoint (Set.range A.inside) (Set.range B.inside)) : G.ContainsCycle 13 := by
  let place : Point→Fin n := Sum.elim r.vertices (Sum.elim A.inside B.inside)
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
  have physical (x y : Point) (ok : follows i j x y=true) : (relation G).Adj (place x) (place y) := by
    rcases x with x|x <;> rcases y with y|y
    · have eq : y=cycleStep x 1 := (of_decide_eq_true ok : x≠i ∧ x≠j ∧ y=cycleStep x 1).2.2
      exact r.follows x y (congrArg Fin.val eq)
    · rcases y with y|y
      · obtain ⟨rfl,rfl⟩ : x=i ∧ y=0 := of_decide_eq_true ok
        exact A.starts
      obtain ⟨rfl,rfl⟩ : x=j ∧ y=0 := of_decide_eq_true ok
      exact B.starts
    · rcases x with x|x
      · obtain ⟨rfl,rfl⟩ : x=3 ∧ y=cycleStep i 1 := of_decide_eq_true ok
        exact A.finishes
      obtain ⟨rfl,rfl⟩ : x=3 ∧ y=cycleStep j 1 := of_decide_eq_true ok
      exact B.finishes
    rcases x with x|x <;> rcases y with y|y
    · obtain ⟨k,rfl,rfl⟩ := step_cast (of_decide_eq_true ok : x.val+1=y.val)
      exact A.follows k
    · cases ok
    · cases ok
    obtain ⟨k,rfl,rfl⟩ := step_cast (of_decide_eq_true ok : x.val+1=y.val)
    exact B.follows k
  have test := checked i j different
  exact (exact_iff G).mp ⟨place ∘ labels i j different,distinct.comp test.1,
    fun k=>physical _ _ (test.2 k)⟩

#print axioms closes
end Erdos556External.C13TwoPentagonEars
