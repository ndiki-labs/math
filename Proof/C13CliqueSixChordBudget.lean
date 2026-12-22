module
import all C13CliqueSixLongGeometry

/-! Christian Hissibini, private. Partition the fifteen possible chords of the shortest return at a six-clique into seven groups of incompatible pairs. -/
namespace Erdos556External.C13CliqueSixChordBudget

open RamseyC12 C13CliqueRestrictedEar C13PathsOnDisjointSets
open scoped BigOperators
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def left (M : Shortest G f 6) (long : 11≤M.length) (i : Fin 5) : Fin (M.length+1) :=
  ⟨i.val,by have := i.isLt;omega⟩

def right (M : Shortest G f 6) (i : Fin 5) : Fin (M.length+1) :=
  ⟨M.length-i.val,by omega⟩

def touch (M : Shortest G f 6) (long : 11≤M.length) (i j : Fin 5) : Prop :=
  G.adj (M.route.path.vertex (left M long i)) (M.route.path.vertex (right M j))=true

private instance (M : Shortest G f 6) (long : 11≤M.length) (i j : Fin 5) :
    Decidable (touch M long i j) := by unfold touch;infer_instance

def possible : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun z=>z.1.val+z.2.val≤4)

def present (M : Shortest G f 6) (long : 11≤M.length) : Finset (Fin 5 × Fin 5) :=
  possible.filter (fun z=>touch M long z.1 z.2)

private def crossing (x y : Fin 5 × Fin 5) : Prop :=
  x.1.val<y.1.val ∧ y.2.val<x.2.val ∧
    3≤y.1.val-x.1.val+(x.2.val-y.2.val) ∧ y.1.val-x.1.val+(x.2.val-y.2.val)≤7

private instance (x y : Fin 5 × Fin 5) : Decidable (crossing x y) := by
  unfold crossing
  infer_instance

private theorem incompatible (M : Shortest G f 6) (long : 11≤M.length) {x y : Fin 5 × Fin 5}
    (cross : crossing x y) (one : touch M long x.1 x.2) (two : touch M long y.1 y.2) : False := by
  obtain ⟨ab,dc,down,up⟩ := cross
  let P := M.route.path
  let a := left M long x.1
  let b := left M long y.1
  let c := right M x.2
  let d := right M y.2
  have ha : a.val=x.1.val := rfl
  have hb : b.val=y.1.val := rfl
  have hc : c.val=M.length-x.2.val := rfl
  have hd : d.val=M.length-y.2.val := rfl
  have lt₁ : a.val < b.val := ab
  have lt₂ : b.val < c.val := by have := y.1.isLt;have := x.2.isLt;omega
  have lt₃ : c.val < d.val := by have := x.2.isLt;have := y.2.isLt;omega
  let A := segment P 0 a (Nat.zero_le _)
  let B := segment P b c (by omega)
  let C := segment P d (Fin.last M.length) (Nat.le_of_lt_succ d.isLt)
  let B' : On (relation G) (c.val-b.val) (P.vertex c) (P.vertex b) (Interval P b c) :=
    ⟨B.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using B.contained i.rev⟩
  have dis₁ : Disjoint (Interval P 0 a) (Interval P b c) := disjoint P 0 a b c lt₁
  have dis₂ : Disjoint (Interval P 0 a∪Interval P b c) (Interval P d (Fin.last M.length)) :=
    Set.disjoint_union_left.mpr ⟨disjoint P 0 a d (Fin.last M.length) (by omega),
      disjoint P b c d (Fin.last M.length) lt₃⟩
  let Q := connect (connect A B' dis₁ one) C dis₂ two
  let k := a.val-0+1+(c.val-b.val)+1+(M.length-d.val)
  let path : (relation G).SimplePath k M.route.x M.route.y := Q.path.reframe P.first P.last
  have clean (i : Fin (k+1)) : path.vertex i∉Set.range f := by
    rcases Q.contained i with (⟨j,_,_,eq⟩|⟨j,_,_,eq⟩)|⟨j,_,_,eq⟩ <;> exact eq ▸ M.route.exterior j
  have large : 6≤k := by dsimp [k];omega
  have brief : k < M.length := by dsimp [k];omega
  have impossible := M.minimal k large ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,
    M.route.first,M.route.last,path,clean⟩
  omega

private def groups : Fin 7→Finset (Fin 5 × Fin 5) :=
  ![{(0,0)},{(0,1),(2,0)},{(1,0),(0,2)},{(1,1),(0,3)},
    {(3,1),(1,2),(0,4)},{(4,0),(1,3),(2,1)},{(3,0),(2,2)}]

private theorem partition : ∀ x∈possible,∃ i : Fin 7,x∈groups i := by decide +kernel

private theorem group_check : ∀ i : Fin 7,∀ x∈groups i,∀ y∈groups i,x≠y →
    crossing x y ∨ crossing y x := by decide +kernel

theorem paid (M : Shortest G f 6) (long : 11≤M.length) : (present M long).card≤7 := by
  classical
  let S (i : Fin 7) := (groups i).filter (fun x=>touch M long x.1 x.2)
  have split : present M long⊆Finset.univ.biUnion S := by
    intro x hx
    obtain ⟨inPossible,atX⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi⟩ := partition x inPossible
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,atX⟩⟩
  have budget (i : Fin 7) : (S i).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨gx,ax⟩ := Finset.mem_filter.mp hx
    obtain ⟨gy,ay⟩ := Finset.mem_filter.mp hy
    by_contra ne
    rcases group_check i x gx y gy ne with h|h
    · exact incompatible M long h ax ay
    exact incompatible M long h ay ax
  have count := (Finset.card_le_card split).trans Finset.card_biUnion_le
  have numeric := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 7))) (fun i _=>budget i)
  exact count.trans (numeric.trans_eq (by simp))

#print axioms paid
end Erdos556External.C13CliqueSixChordBudget
