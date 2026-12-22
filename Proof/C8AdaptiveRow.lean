module
public meta import Lean.PrivateName
import all C8AnchorCells

/-! Christian Hissibini, private. A finite witness can exclude the
simultaneous presence of two rim chords by using one exterior vertex. -/
namespace Erdos556External.C8AdaptiveRow
open RamseyC9 ExteriorBlockReduction C8AnchorChord
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "adaptiveRowFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCover h.getId))

def allowed {m : Nat} (A : List (Fin m)) (e h : Edge m) (a b : Vertex m) : Prop :=
  match a,b with
  | some i,some j => C8RimCover.rim (C8RimCover.ordered i j)=true ∨ C8RimCover.ordered i j=e ∨ C8RimCover.ordered i j=h
  | some i,none | none,some i => i∈A
  | none,none => False

instance {m : Nat} (A : List (Fin m)) (e h : Edge m) (a b : Vertex m) : Decidable (allowed A e h a b) := by
  cases a <;> cases b <;> unfold allowed <;> infer_instance

def valid {m : Nat} (A : List (Fin m)) (e h : Edge m) (vis : Fin 8 → Vertex m) : Prop :=
  Function.Injective vis ∧ ∀ i,allowed A e h (vis i) (vis (Erdos556.next i))

instance {m : Nat} (A : List (Fin m)) (e h : Edge m) (vis : Fin 8 → Vertex m) :
    Decidable (valid A e h vis) := by
  unfold valid Function.Injective
  infer_instance

theorem pair_forbidden {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (A : List (Fin m))
    (attached : ∀ i∈A,G.Adj x (f i)) {e h : Edge m}
    {vis : Fin 8 → Vertex m} (witness : valid A e h vis)
    (chord : G.Adj (f e.1) (f e.2)) : ¬G.Adj (f h.1) (f h.2) := by
  intro second
  let label (a : Vertex m) : Fin n :=
    match a with
    | none => x
    | some i => f i
  have injective : Function.Injective label := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact False.elim (away _ eq)
    · exact False.elim (away _ eq.symm)
    exact congrArg some (once eq)
  have follows (a b : Vertex m) (permit : allowed A e h a b) : G.Adj (label a) (label b) := by
    cases a with
    | none =>
      cases b with
      | none => exact permit.elim
      | some j =>
        exact attached j permit
    | some i =>
      cases b with
      | none =>
        exact G.symmetric (attached i permit)
      | some j =>
        change G.Adj (f i) (f j)
        have sorted : G.Adj (f (C8RimCover.ordered i j).1) (f (C8RimCover.ordered i j).2) := by
          rcases permit with along|matching|matching
          · rcases of_decide_eq_true along with forwards|backwards
            · exact forwards ▸ rim _
            exact G.symmetric (backwards ▸ rim _)
          · rwa [matching]
          rwa [matching]
        by_cases order : i<j
        · simpa [C8RimCover.ordered,order] using sorted
        exact G.symmetric (by simpa [C8RimCover.ordered,order] using sorted)
  exact avoid ⟨label ∘ vis,injective.comp witness.1,fun i=>follows _ _ (witness.2 i)⟩

abbrev Cert (m : Nat) := C8RimCover.Witness m ⊕ (Edge m × Edge m × (Fin 8 → Vertex m))
abbrev Row (m : Nat) := List (Edge m) × List (Cert m)

def without {m : Nat} (A : List (Fin m)) (certs : List (Cert m)) (e h : Edge m) : Bool :=
  certs.any fun c=>
    match c with
    | .inl (a,b,w) => if a==e && b==h then decide (C8RimCover.valid a b w) else false
    | .inr (a,b,w) => if a==e && b==h then decide (valid A a b w) else false

theorem excludes_pair {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (avoid : ¬ContainsExact G 8) (x : Fin n) (away : ∀ i,x≠f i) (A : List (Fin m))
    (attached : ∀ i∈A,G.Adj x (f i)) {e h : Edge m} {certs : List (Cert m)}
    (check : without A certs e h=true) (hit : G.Adj (f e.1) (f e.2)) :
    ¬G.Adj (f h.1) (f h.2) := by
  obtain ⟨w,_,passed⟩ := List.any_eq_true.mp check
  cases w with
  | inl cert =>
    obtain ⟨a,b,q⟩ := cert
    change (if a==e && b==h then decide (C8RimCover.valid a b q) else false)=true at passed
    split at passed
    · rename_i verifiedPair
      simp only [Bool.and_eq_true,beq_iff_eq] at verifiedPair
      obtain ⟨rfl,rfl⟩ := verifiedPair
      let H := G.induced f
      have no : ¬ContainsExact H 8 := fun yes=>avoid (exact_cycle_of_induced G f once yes)
      exact (adaptiveRowFact% Erdos556External.C8RimCover.valid_forbids) H rim no
        (of_decide_eq_true passed) hit
    contradiction
  | inr cert =>
    obtain ⟨a,b,q⟩ := cert
    change (if a==e && b==h then decide (valid A a b q) else false)=true at passed
    split at passed
    · rename_i verifiedPair
      simp only [Bool.and_eq_true,beq_iff_eq] at verifiedPair
      obtain ⟨rfl,rfl⟩ := verifiedPair
      exact pair_forbidden G f once rim avoid x away A attached (of_decide_eq_true passed) hit
    contradiction

theorem count {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (avoid : ¬ContainsExact G 8) (x : Fin n) (away : ∀ i,x≠f i) (A : List (Fin m))
    (attached : ∀ i∈A,G.Adj x (f i)) (es : List (Edge m)) (certs : List (Cert m))
    (sep : es.Pairwise (fun e h=>without A certs e h=true)) :
    es.countP (fun e=>by classical exact decide (G.Adj (f e.1) (f e.2)))≤1 := by
  classical
  induction es with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    by_cases hit : G.Adj (f a.1) (f a.2)
    · have zero : rest.countP (fun e=>decide (G.Adj (f e.1) (f e.2)))=0 := by
        apply List.countP_eq_zero.mpr
        intro h mem
        simp [excludes_pair G f once rim avoid x away A attached (head h mem) hit]
      simp [hit,zero]
    simpa [hit] using ih tail

def word {m : Nat} (a b c d e f g : Fin m) (i : Fin 8) : Vertex m :=
  match i.val with
  | 0=>none
  | 1=>some a
  | 2=>some b
  | 3=>some c
  | 4=>some d
  | 5=>some e
  | 6=>some f
  | _=>some g

#print axioms count
end Erdos556External.C8AdaptiveRow
