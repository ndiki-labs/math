module
public meta import Lean.PrivateName
import all C8OrderTwentyThree

/-! Christian Hissibini, private. Certify a C8 that uses one exterior vertex,
two of its attachments, and at most one chord of the rim. -/
namespace Erdos556External.C8AnchorChord
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

abbrev Edge := C8RimCover.Edge
abbrev Row := C8RimCover.Row
abbrev Vertex (m : Nat) := Option (Fin m)

def allowed {m : Nat} (u v : Fin m) (e : Edge m) (a b : Vertex m) : Prop :=
  match a,b with
  | some i,some j => C8RimCover.rim (C8RimCover.ordered i j)=true ∨ C8RimCover.ordered i j=e
  | some i,none | none,some i => i=u ∨ i=v
  | none,none => False

instance {m : Nat} (u v : Fin m) (e : Edge m) (a b : Vertex m) : Decidable (allowed u v e a b) := by
  cases a <;> cases b <;> unfold allowed <;> infer_instance

def valid {m : Nat} (u v : Fin m) (e : Edge m) (vis : Fin 8 → Vertex m) : Prop :=
  Function.Injective vis ∧ ∀ i,allowed u v e (vis i) (vis (Erdos556.next i))

instance {m : Nat} (u v : Fin m) (e : Edge m) (vis : Fin 8 → Vertex m) :
    Decidable (valid u v e vis) := by
  unfold valid Function.Injective
  infer_instance

private def arc {m : Nat} (first : Fin m) (length : Nat) (reversed : Bool) : List (Fin m) :=
  (List.range (length+1)).map fun delta=>cycleStep first (if reversed then m-delta else delta)

def word {m : Nat} (u v : Fin m) (part : Nat) (left right : Bool) (i : Fin 8) : Vertex m :=
  (none :: (((arc u part left)++(arc v (5-part) right).reverse).map some))[i.val]?.getD none

def test {m : Nat} (u v : Fin m) (e : Edge m) (part : Nat) (left right : Bool) : Bool :=
  decide (valid u v e (word u v part left right))

theorem forbidden {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) {u v : Fin m} {e : Edge m}
    (xu : G.Adj x (f u)) (xv : G.Adj x (f v))
    {vis : Fin 8 → Vertex m} (witness : valid u v e vis) :
    ¬G.Adj (f e.1) (f e.2) := by
  intro chord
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
  have follows (a b : Vertex m) (permit : allowed u v e a b) : G.Adj (label a) (label b) := by
    cases a with
    | none =>
      cases b with
      | none => exact permit.elim
      | some j =>
        rcases permit with rfl|rfl
        · exact xu
        exact xv
    | some i =>
      cases b with
      | none =>
        rcases permit with rfl|rfl
        · exact G.symmetric xu
        exact G.symmetric xv
      | some j =>
        change G.Adj (f i) (f j)
        have sorted : G.Adj (f (C8RimCover.ordered i j).1) (f (C8RimCover.ordered i j).2) := by
          rcases permit with along|matching
          · rcases of_decide_eq_true along with forwards|backwards
            · exact forwards ▸ rim _
            exact G.symmetric (backwards ▸ rim _)
          rw [matching]
          exact chord
        by_cases order : i<j
        · simpa [C8RimCover.ordered,order] using sorted
        exact G.symmetric (by simpa [C8RimCover.ordered,order] using sorted)
  exact avoid ⟨label ∘ vis,injective.comp witness.1,fun i=>follows _ _ (witness.2 i)⟩

structure Record (m : Nat) where
  a : Fin m
  b : Fin m
  chord : Edge m
  split : Nat
  left : Bool
  right : Bool

def absentChord {m : Nat} (profile : List (Fin m)) (records : List (Record m)) (e : Edge m) : Bool :=
  records.any (fun row=>if row.chord==e && profile.contains row.a && profile.contains row.b then
    test row.a row.b e row.split row.left row.right else false)

theorem absent_sound {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1))) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i)
    (profile : List (Fin m)) (required : ∀ i∈profile,G.Adj x (f i))
    (records : List (Record m)) {e : Edge m} (checked : absentChord profile records e=true) :
    ¬G.Adj (f e.1) (f e.2) := by
  obtain ⟨row,_,verified⟩ := List.any_eq_true.mp checked
  split at verified
  · rename_i near
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at near
    exact forbidden G f once rim avoid x away (required _ near.1.2)
      (required _ near.2) (of_decide_eq_true verified)
  contradiction

macro "anchorCover%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCover h.getId))

theorem edge_cap {n m original limit : Nat} (G : Graph n) (f : Fin m → Fin n)
    (long : 8≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (avoid : ¬ContainsExact G 8) (x : Fin n) (away : ∀ i,x≠f i)
    (profile : List (Fin m)) (required : ∀ i∈profile,G.Adj x (f i))
    (records : List (Record m)) (rows : List (Row m)) (certified : C8RimCover.check rows original)
    (savings : (edgePairs m).countP C8RimCover.rim+
      (rows.countP (fun row=>!(row.1.all (absentChord profile records))))≤limit) :
    (G.induced f).edgeCount≤limit := by
  classical
  let H := G.induced f
  have hAvoid : ¬ContainsExact H 8 := fun h=>avoid (exact_cycle_of_induced G f once h)
  obtain ⟨covers,validRows,_⟩ := certified
  let present (e : Edge m) : Bool := decide (H.Adj e.1 e.2)
  let live (row : Row m) : Bool := !(row.1.all (absentChord profile records))
  have count (classes : List (Row m))
      (valid : ∀ row∈classes,row.1.Pairwise (fun a b=>C8RimCover.excludes row.2 a b=true)) :
      (classes.flatMap Prod.fst).countP present≤classes.countP live := by
    induction classes with
    | nil => simp
    | cons row rest ih =>
      have first : row.1.countP present≤(if live row then 1 else 0) := by
        by_cases yes : live row=true
        · simpa [yes,present] using (anchorCover% Erdos556External.C8RimCover.rowCount)
            H rim hAvoid row.2 row.1 (valid row (by simp))
        have all : row.1.all (absentChord profile records)=true := by
          simpa [live] using yes
        have zero : row.1.countP present=0 := by
          apply List.countP_eq_zero.mpr
          intro e mem
          have forbidden := absent_sound G f once rim avoid x away profile required records
            (List.all_eq_true.mp all e mem)
          simp [present,H,Graph.induced,forbidden]
        simp [zero]
      have tail := ih (fun r mem=>valid r (List.mem_cons_of_mem _ mem))
      simp only [List.flatMap_cons,List.countP_append,List.countP_cons]
      omega
  have paid := count rows validRows
  have transfer := ((anchorCover% Erdos556External.C8RimCover.sort_perm)
    (rows.flatMap Prod.fst)).countP_eq present
  rw [covers] at transfer
  have eq := (anchorCover% Erdos556External.C8RimCover.countPartition) H long rim hAvoid
  change H.edgeCount=(edgePairs m).countP C8RimCover.rim+(C8RimCover.chords m).countP present at eq
  change (edgePairs m).countP C8RimCover.rim+rows.countP live≤limit at savings
  change H.edgeCount≤limit
  omega

#print axioms forbidden
#print axioms edge_cap
end Erdos556External.C8AnchorChord
