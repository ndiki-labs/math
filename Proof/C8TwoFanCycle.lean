module
import all C8AnchorCells

/-! Christian Hissibini, private. Transport a closed word on the rim and
two distinct exterior vertices to the actual graph. -/
namespace Erdos556External.C8TwoFanCycle
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

abbrev Vertex (m : Nat) := Fin 2 ⊕ Fin m

def compatible {m : Nat} (A B : List (Fin m)) (x y : Vertex m) : Prop :=
  match x,y with
  | .inr i,.inr j => cycleStep i 1=j ∨ cycleStep j 1=i
  | .inl side,.inr j | .inr j,.inl side => j∈(if side=0 then A else B)
  | .inl _,.inl _ => False

instance {m : Nat} (A B : List (Fin m)) (x y : Vertex m) : Decidable (compatible A B x y) := by
  cases x <;> cases y <;> unfold compatible <;> infer_instance

def Valid {m q : Nat} (A B : List (Fin m)) (word : Fin q → Vertex m) : Prop :=
  Function.Injective word ∧ ∀ i,compatible A B (word i) (word (cycleStep i 1))

instance {m q : Nat} (A B : List (Fin m)) (word : Fin q → Vertex m) : Decidable (Valid A B word) := by
  unfold Valid Function.Injective
  infer_instance

theorem excludes {n m q : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (u v : Fin n) (different : u≠v) (uOff : ∀ i,u≠f i) (vOff : ∀ i,v≠f i)
    (A B : List (Fin m)) (aHit : ∀ i∈A,G.Adj u (f i)) (bHit : ∀ i∈B,G.Adj v (f i))
    {word : Fin q → Vertex m} (check : Valid A B word)
    (badLength : q=8 ∨ m+1≤q) (avoid : ¬ContainsExact G 8)
    (longest : ¬G.HasCycleAtLeast (m+1)) : False := by
  let label (w : Vertex m) : Fin n :=
    match w with
    | .inl side => if side=0 then u else v
    | .inr i => f i
  have inj : Function.Injective label := by
    intro x y eq
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        fin_cases i <;> fin_cases j <;> simp [label,different,different.symm] at eq ⊢
      | inr j =>
        by_cases h : i=0
        · exact (uOff j (by simpa [label,h] using eq)).elim
        exact (vOff j (by simpa [label,h] using eq)).elim
    | inr i =>
      cases y with
      | inl j =>
        by_cases h : j=0
        · exact (uOff i (by simpa [label,h] using eq.symm)).elim
        exact (vOff i (by simpa [label,h] using eq.symm)).elim
      | inr j =>
        exact congrArg Sum.inr (once eq)
  have along (x y : Vertex m) (valid : compatible A B x y) : G.Adj (label x) (label y) := by
    cases x with
    | inl side =>
      cases y with
      | inl _ => exact valid.elim
      | inr j =>
        by_cases h : side=0
        · simpa [label,h] using aHit j (by simpa [compatible,h] using valid)
        simpa [label,h] using bHit j (by simpa [compatible,h] using valid)
    | inr i =>
      cases y with
      | inl side =>
        by_cases h : side=0
        · simpa [label,h] using G.symmetric (aHit i (by simpa [compatible,h] using valid))
        simpa [label,h] using G.symmetric (bHit i (by simpa [compatible,h] using valid))
      | inr j =>
        rcases valid with forward|back
        · exact forward ▸ rim i
        exact G.symmetric (back ▸ rim j)
  have edges (i : Fin q) : G.Adj ((label ∘ word) i) ((label ∘ word) (cycleStep i 1)) :=
    along _ _ (check.2 i)
  rcases badLength with rfl|tooLong
  · exact avoid ⟨label ∘ word,inj.comp check.1,edges⟩
  exact longest ⟨q,tooLong,label ∘ word,inj.comp check.1,edges⟩

#print axioms excludes
end Erdos556External.C8TwoFanCycle
