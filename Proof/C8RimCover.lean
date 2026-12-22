module
import all C8OddGirthBudget
import all RamseyC9.BrandtNine

/-! Christian Hissibini, private. Transport verified covers of the allowed
chords of a cycle to an edge cap in the actual graph. -/
namespace Erdos556External.C8RimCover
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0

abbrev Edge (m : Nat) := Fin m × Fin m

def ordered {m : Nat} (a b : Fin m) : Edge m :=
  if a < b then (a,b) else (b,a)

def rim {m : Nat} (e : Edge m) : Bool :=
  decide (cycleStep e.1 1=e.2 ∨ cycleStep e.2 1=e.1)

def jump {m : Nat} (e : Edge m) : Bool :=
  decide (cycleStep e.1 7=e.2 ∨ cycleStep e.2 7=e.1)

def chords (m : Nat) : List (Edge m) :=
  (edgePairs m).filter (fun e=>!rim e && !jump e)

def sortedBefore {m : Nat} (a b : Edge m) : Bool :=
  decide (a.1<b.1 ∨ a.1=b.1 ∧ a.2≤b.2)

private def insertEdge {m : Nat} (x : Edge m) : List (Edge m) → List (Edge m)
  | [] => [x]
  | a::rest => if sortedBefore x a then x::a::rest else a::insertEdge x rest

def sortEdges {m : Nat} (xs : List (Edge m)) : List (Edge m) :=
  xs.foldr insertEdge []

private theorem insert_perm {m : Nat} (x : Edge m) (xs : List (Edge m)) :
    (insertEdge x xs).Perm (x::xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [insertEdge]
    split
    · rfl
    exact (ih.cons a).trans (List.Perm.swap x a rest)

private theorem sort_perm {m : Nat} (xs : List (Edge m)) : (sortEdges xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (insertEdge a (sortEdges rest)).Perm (a::rest)
    exact (insert_perm a _).trans (ih.cons _)

def word {m : Nat} (a b c d e f g h : Fin m) (i : Fin 8) : Fin m :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

def valid {m : Nat} (e f : Edge m) (vertices : Fin 8 → Fin m) : Prop :=
  Function.Injective vertices ∧ ∀ i, let a := ordered (vertices i) (vertices (Erdos556.next i))
    rim a=true ∨ a=e ∨ a=f

instance {m : Nat} (e f : Edge m) (vertices : Fin 8 → Fin m) : Decidable (valid e f vertices) := by
  unfold valid Function.Injective
  infer_instance

abbrev Witness (m : Nat) := Edge m × Edge m × (Fin 8 → Fin m)
abbrev Row (m : Nat) := List (Edge m) × List (Witness m)

def excludes {m : Nat} (certs : List (Witness m)) (a b : Edge m) : Bool :=
  certs.any (fun (x,y,w)=> x==a && y==b && decide (valid x y w))

def check {m : Nat} (rows : List (Row m)) (bound : Nat) : Prop :=
  sortEdges (rows.flatMap Prod.fst)=chords m ∧
  (∀ row ∈ rows,row.1.Pairwise (fun a b=>excludes row.2 a b=true)) ∧
  (edgePairs m).countP rim+rows.length≤bound

instance {m : Nat} (rows : List (Row m)) (bound : Nat) : Decidable (check rows bound) := by
  unfold check
  infer_instance

private theorem stepsDistinct {m : Nat} (i : Fin m) {d : Nat} (pos : 0<d) (hi : d<m) :
    i≠cycleStep i d := by
  intro eq
  have rot : cycleStep i (⟨0,by omega⟩ : Fin m).val=cycleStep i (⟨d,hi⟩ : Fin m).val := by
    change cycleStep i 0=cycleStep i d
    have zero : cycleStep i 0=i := Fin.ext (by simp [cycleStep,Nat.mod_eq_of_lt i.isLt])
    exact zero.trans eq
  have bad := congrArg Fin.val (cycleRotation_injective i rot)
  change 0=d at bad
  omega

theorem noSevenJump {m : Nat} (G : Graph m) (long : 8≤m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8) (i : Fin m) :
    ¬G.Adj i (cycleStep i 7) := by
  intro close
  let P := G.path_along_cycle id (fun _ _ e=>e) cycle i (l:=7) (by omega)
  let Q := (Graph.SimplePath.single G (cycleStep i 7)).snoc i
    (fun _=>(stepsDistinct i (d:=7) (by decide) (by omega)).symm) (G.symmetric close)
  apply absent
  apply (Graph.cycle_of_two_paths P Q (by decide) (by decide))
  intro a b aEarly bEarly hit
  have bz : b=0 := Fin.ext (by simpa using bEarly)
  rw [bz] at hit
  have last : Q.vertex 0=cycleStep i 7 := Q.first
  have meet := hit.trans (last.trans P.last.symm)
  have only := congrArg Fin.val (P.injective meet)
  change a.val=7 at only
  omega

private theorem rimEdge {m : Nat} (G : Graph m) (cycle : ∀ i,G.Adj i (cycleStep i 1))
    {e : Edge m} (h : rim e=true) : G.Adj e.1 e.2 := by
  rcases of_decide_eq_true h with direct|reverse
  · exact direct ▸ cycle e.1
  exact G.symmetric (reverse ▸ cycle e.2)

private theorem jumpAbsent {m : Nat} (G : Graph m) (long : 8≤m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8)
    {e : Edge m} (h : jump e=true) : ¬G.Adj e.1 e.2 := by
  intro hit
  rcases of_decide_eq_true h with direct|reverse
  · exact noSevenJump G long cycle absent e.1 (direct.symm ▸ hit)
  exact noSevenJump G long cycle absent e.2 (reverse.symm ▸ G.symmetric hit)

private theorem countPartition {m : Nat} (G : Graph m) (long : 8≤m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8) :
    G.edgeCount=(edgePairs m).countP rim+
      (chords m).countP (fun e=>by classical exact decide (G.Adj e.1 e.2)) := by
  classical
  unfold Graph.edgeCount chords
  rw [List.countP_filter]
  have partition (edges : List (Edge m)) :
      edges.countP (fun e=>decide (G.Adj e.1 e.2)) = edges.countP rim +
      edges.countP (fun e=>decide (G.Adj e.1 e.2) && (!rim e && !jump e)) := by
    induction edges with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.countP_cons,ih]
      cases hr : rim e
      · cases hj : jump e
        · simp [Nat.add_assoc]
        · simp [jumpAbsent G long cycle absent hj]
      · simp [rimEdge G cycle hr]
        omega
  exact partition _

private theorem valid_forbids {m : Nat} (G : Graph m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8)
    {a b : Edge m} {w : Fin 8 → Fin m} (witness : valid a b w)
    (aa : G.Adj a.1 a.2) (bb : G.Adj b.1 b.2) : False := by
  apply absent
  refine ⟨w,witness.1,?_⟩
  intro i
  let x := w i
  let y := w (Erdos556.next i)
  have sorted : G.Adj (ordered x y).1 (ordered x y).2 := by
    rcases witness.2 i with r|e|f
    · exact rimEdge G cycle r
    · rw [e]
      exact aa
    rw [f]
    exact bb
  by_cases h : x<y
  · simpa [ordered,h] using sorted
  exact G.symmetric (by simpa [ordered,h] using sorted)

private theorem clash {m : Nat} (G : Graph m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8)
    {cert : List (Witness m)} {a b : Edge m} (test : excludes cert a b=true)
    (aa : G.Adj a.1 a.2) : ¬G.Adj b.1 b.2 := by
  obtain ⟨z,_,good⟩ := List.any_eq_true.mp test
  obtain ⟨x,y,w⟩ := z
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨⟨rfl,rfl⟩,support⟩ := good
  exact valid_forbids G cycle absent support aa

private theorem rowCount {m : Nat} (G : Graph m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8)
    (cert : List (Witness m)) (xs : List (Edge m))
    (good : xs.Pairwise (fun a b=>excludes cert a b=true)) :
    xs.countP (fun e=>by classical exact decide (G.Adj e.1 e.2))≤1 := by
  classical
  induction xs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨row,tail⟩ := List.pairwise_cons.mp good
    by_cases aa : G.Adj a.1 a.2
    · have zero : rest.countP (fun e=>decide (G.Adj e.1 e.2))=0 := by
        apply List.countP_eq_zero.mpr
        intro b mem
        simp [clash G cycle absent (row b mem) aa]
      simp [aa,zero]
    simpa [aa] using ih tail

theorem edge_cap {m bound : Nat} (G : Graph m) (long : 8≤m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (absent : ¬ContainsExact G 8)
    (rows : List (Row m)) (certified : check rows bound) : G.edgeCount≤bound := by
  classical
  obtain ⟨cover,validRows,limit⟩ := certified
  let present (e : Edge m) : Bool := decide (G.Adj e.1 e.2)
  have count (classes : List (Row m))
      (support : ∀ row ∈ classes,row.1.Pairwise (fun a b=>excludes row.2 a b=true)) :
      (classes.flatMap Prod.fst).countP present≤classes.length := by
    induction classes with
    | nil => simp
    | cons row rest ih =>
      have first := rowCount G cycle absent row.2 row.1 (support row (by simp))
      have tail := ih (fun r mem=>support r (List.mem_cons_of_mem _ mem))
      simp only [List.flatMap_cons,List.countP_append,List.length_cons]
      change row.1.countP present≤1 at first
      omega
  have same := (sort_perm (rows.flatMap Prod.fst)).countP_eq present
  rw [cover] at same
  have cap := count rows validRows
  have partition := countPartition G long cycle absent
  change G.edgeCount=(edgePairs m).countP rim+(chords m).countP present at partition
  omega

#print axioms edge_cap
end Erdos556External.C8RimCover
