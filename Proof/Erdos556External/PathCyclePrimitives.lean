module
import all Erdos556External.PathCycleWindowGeneral
import all Erdos556External.CompleteCutPaths
import all Erdos556External.SplitCliquePath

/-! Private #556, Christian Hissibini. Necessary path/cycle primitives.
The wanted path counts VERTICES. Existing generic complete-cut path
proofs are reused in this private namespace, with actual supports retained.
New used-domain upper bound and all master claims remain OPEN until their
full consumers, independent kernel replay and admission are complete.
-/
namespace Erdos556External.PathCyclePrimitives
open RamseyC9 ExteriorBlockReduction Erdos556 CompleteCutPaths
set_option autoImplicit false

def HasPath {N : Nat} (G : Graph N) (u : Nat) : Prop := Nonempty (OddWindows.Path G.Adj u)

def indexedPath {N d : Nat} {G : Graph N} {a b : Fin N} (p : G.SimplePath d a b) :
    OddWindows.Path G.Adj (d+1) where
  vertex := p.vertex
  injective := p.injective
  step := by
    intro i
    exact p.consecutive ⟨i.val,by have := i.isLt;omega⟩

theorem path_from_cycle {N k u : Nat} (two : 2≤u) (short : u≤k) (G : Graph N)
    (actual : ContainsExact G k) : HasPath G u := by
  obtain ⟨cycle,injective,rim⟩ := actual
  let p := G.path_along_cycle cycle injective rim (⟨0,by omega⟩ : Fin k) (l:=u-1) (by omega)
  have length : u-1+1=u := by omega
  simpa only [HasPath,length] using Nonempty.intro (indexedPath p)

theorem path_from_clique {N a u : Nat} (two : 2≤u) (room : u≤a) (G : Graph N)
    (labels : Fin a → Fin N) (injective : Function.Injective labels)
    (clique : ∀ i j,i≠j → G.Adj (labels i) (labels j)) : HasPath G u := by
  obtain ⟨p,_⟩ := G.clique_paths (length:=u-1) labels injective clique
    (⟨0,by omega⟩ : Fin a) (⟨1,by omega⟩ : Fin a) (by
      intro eq
      have value := congrArg (fun j : Fin a => j.val) eq
      change (0 : Nat)=1 at value
      omega)
      (by omega) (by omega)
  have length : u-1+1=u := by omega
  simpa only [HasPath,length] using Nonempty.intro (indexedPath p)

private theorem same_side {N a b d : Nat} (G : Graph N)
    (positive : 1≤d) (roomP : d+1≤a) (roomQ : d≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u v : Fin a) (different : u≠v) :
    ∃ path : G.SimplePath (2*d) (P u) (P v),∀ i,InCut P Q (path.vertex i) := by
  let complete : Graph a := ⟨(· ≠ ·),Ne.symm,fun _ h => h rfl⟩
  obtain ⟨order,_⟩ := complete.clique_paths (length:=d) id (fun _ _ equal => equal)
    (fun _ _ different => different) u v different (by omega) (by omega)
  let outer := P ∘ order.vertex
  let inner := fun i : Fin d => Q ⟨i.val,by have := i.isLt;omega⟩
  have outerDistinct : Function.Injective outer := pDistinct.comp order.injective
  have innerDistinct : Function.Injective inner := by
    intro i j equal
    have values := congrArg (fun k : Fin b => k.val) (qDistinct equal)
    exact Fin.ext values
  let path := G.alternatingPath outer inner outerDistinct innerDistinct
    (fun i j => apart (order.vertex i) _)
    (fun i => cut (order.vertex i.castSucc) _)
    (fun i => G.symmetric (cut (order.vertex i.succ) _))
  have first : outer 0=P u := congrArg P order.first
  have last : outer (Fin.last d)=P v := congrArg P order.last
  refine ⟨⟨path.vertex,path.injective,path.first.trans first,path.last.trans last,path.consecutive⟩,?_⟩
  intro i
  change InCut P Q (if hi : i.val%2=0 then
    outer ⟨i.val/2,by omega⟩ else inner ⟨i.val/2,by omega⟩)
  split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

private theorem opposite_sides {N a b d : Nat} (G : Graph N)
    (positive : 1≤d) (roomP : d+1≤a) (roomQ : d+1≤b)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (u : Fin a) (v : Fin b) :
    ∃ path : G.SimplePath (2*d+1) (P u) (Q v),∀ i,InCut P Q (path.vertex i) := by
  obtain ⟨extra,_,extraFresh⟩ := choose_indices (s:=1) [u] (by simp;omega)
  let finish := extra 0
  have different : u≠finish := by
    have fresh : extra 0≠u := by simpa using extraFresh 0
    exact Ne.symm fresh
  obtain ⟨chosen,chosenDistinct,chosenFresh⟩ := choose_indices (s:=d) [v] (by simpa using roomQ)
  let inner := Q ∘ chosen
  obtain ⟨path,inside⟩ := same_side G positive roomP (show d≤d by omega)
    P inner pDistinct (qDistinct.comp chosenDistinct)
    (fun i j => apart i (chosen j)) (fun i j => cut i (chosen j)) u finish different
  have newEnd : ∀ i,path.vertex i≠Q v := by
    intro i equal
    rcases inside i with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact apart j v (atP.symm.trans equal)
    · exact chosenFresh j (by
        have indices := qDistinct (atQ.symm.trans equal)
        simpa only [List.mem_singleton] using indices)
  let full := path.snoc (Q v) newEnd (cut finish v)
  refine ⟨full,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact Or.inr ⟨v,full.last⟩
  | cast i =>
    have same : full.vertex i.castSucc=path.vertex i := by
      change Fin.lastCases (Q v) path.vertex i.castSucc=path.vertex i
      exact Fin.lastCases_castSucc i
    rcases inside i with ⟨j,atP⟩ | ⟨j,atQ⟩
    · exact Or.inl ⟨j,same.trans atP⟩
    · exact Or.inr ⟨chosen j,same.trans atQ⟩


theorem cut_internal_edge_cycle {N a b m : Nat} (two : 2≤m) (G : Graph N)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (roomP : m+1≤a) (roomQ : m≤b) (u v : Fin a) (different : u≠v)
    (edge : G.Adj (P u) (P v)) : ContainsExact G (2*m+1) := by
  obtain ⟨p,_⟩ := same_side G (by omega) roomP roomQ P Q pDistinct qDistinct apart cut u v different
  exact ⟨p.vertex,p.injective,G.cycle_embedding_of_closed_path p (G.symmetric edge)⟩

theorem complement_clique_of_cut {N a b m : Nat} (two : 2≤m) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (roomP : m+1≤a) (roomQ : m≤b) (noOdd : ¬ContainsExact G (2*m+1)) :
    ∀ i j,i≠j → H.Adj (P i) (P j) := by
  intro i j different
  rcases covers _ _ (fun equal => different (pDistinct equal)) with first | second
  · exact False.elim (noOdd (cut_internal_edge_cycle two G P Q pDistinct qDistinct apart cut roomP roomQ i j different first))
  · exact second

theorem no_outside_contact {N u : Nat} (three : 3≤u) (G : Graph N)
    (cycle : Fin (u-1) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))) (absent : ¬HasPath G u)
    (x : Fin N) (outside : ∀ i,cycle i≠x) (i : Fin (u-1)) : ¬G.Adj (cycle i) x := by
  intro edge
  let start := cycleStep i 1
  have turn : cycleStep start (u-2)=i := by
    dsimp only [start]
    rw [cycleStep_add,show 1+(u-2)=u-1 by omega,cycleStep_period]
  let arc := (G.path_along_cycle cycle injective rim start (l:=u-2) (by omega)).reframe rfl (congrArg cycle turn)
  have fresh : ∀ j,arc.vertex j≠x := by intro j;exact outside _
  let full := arc.snoc x fresh edge
  have length : (u-2)+1+1=u := by omega
  apply absent
  simpa only [HasPath,length] using Nonempty.intro (indexedPath full)

/-- Odd wanted path length: its preceding cycle cannot be an unhandled
exception when u>=m+2. All outside vertices are real canonical labels. -/
theorem predecessor_cycle_forces_path {N m u : Nat} (two : 2≤m) (lower : m+2≤u)
    (many : 2*u-1≤N) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1)) (actual : ContainsExact G (u-1)) : HasPath G u := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨cycle,injective,rim⟩ := actual
  let E := MaximalCycleRecruitment.exterior cycle
  obtain ⟨distinct,total,outside⟩ := PathCycleWindow.canonical_exterior_data cycle injective
  change E.Nodup at distinct
  change u-1+E.length=N at total
  let A := BoolDomainTransport.label E
  have aDistinct : Function.Injective A := BoolDomainTransport.label_injective E distinct
  have aIn : ∀ i,A i∈E := fun _ => List.getElem_mem _
  have apart : ∀ i j,A i≠cycle j := fun i j => outside _ (aIn i) j
  have cut : ∀ i j,H.Adj (A i) (cycle j) := by
    intro i j
    rcases covers _ _ (apart i j) with first | second
    · exact False.elim ((no_outside_contact (by omega) G cycle injective rim absent (A i)
        (fun a => (apart i a).symm) j) (G.symmetric first))
    · exact second
  have clique := complement_clique_of_cut two H G (fun x y different => (covers x y different).symm)
    A cycle aDistinct injective apart cut (by omega) (by omega) noOdd
  exact absent (path_from_clique (by omega) (by omega) G A aDistinct clique)

#print axioms Erdos556External.PathCyclePrimitives.predecessor_cycle_forces_path

/-- A clique supplies a path with any prescribed first vertex and
retains its actual support, including the one-vertex case. -/
theorem clique_path_start {N a s : Nat} (positive : 1≤s) (room : s≤a)
    (G : Graph N) (A : Fin a → Fin N) (injective : Function.Injective A)
    (clique : ∀ i j,i≠j → G.Adj (A i) (A j)) (start : Fin a) :
    ∃ finish,∃ p : G.SimplePath (s-1) (A start) finish,
      ∀ i,∃ j,p.vertex i=A j := by
  by_cases one : s=1
  · subst s
    refine ⟨A start,Graph.SimplePath.single G (A start),?_⟩
    intro i
    exact ⟨start,rfl⟩
  · obtain ⟨other,_,fresh⟩ := choose_indices (s:=1) [start] (by simp;omega)
    obtain ⟨p,inside⟩ := G.clique_paths (length:=s-1) A injective clique start (other 0)
      (by intro eq;have h := fresh 0;exact h (by simpa using eq.symm))
      (by omega) (by omega)
    exact ⟨A (other 0),p,inside⟩

/-- A real edge joining disjoint cliques supplies paths up to their
combined order. This is a graph statement with actual path witnesses. -/
theorem two_cliques_join_path {N a b u : Nat} (two : 2≤u) (room : u≤a+b)
    (G : Graph N) (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pi : Function.Injective P) (qi : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pc : ∀ i j,i≠j → G.Adj (P i) (P j))
    (qc : ∀ i j,i≠j → G.Adj (Q i) (Q j))
    (x : Fin a) (y : Fin b) (bridge : G.Adj (P x) (Q y)) : HasPath G u := by
  by_cases short : u≤a
  · exact path_from_clique two short G P pi pc
  obtain ⟨first,A,inA⟩ := clique_path_start (s:=a) (by have := x.isLt;omega) (by omega) G P pi pc x
  obtain ⟨last,B,inB⟩ := clique_path_start (s:=u-a) (by omega) (by omega) G Q qi qc y
  let left := A.reverse
  have leftIn : ∀ i,∃ j,left.vertex i=P j := fun i => inA i.rev
  have fresh : ∀ i,left.vertex i≠Q y := by
    intro i
    obtain ⟨j,eq⟩ := leftIn i
    rw [eq]
    exact apart j y
  let extended := left.snoc (Q y) fresh bridge
  have meeting : ∀ i j,extended.vertex i=B.vertex j → extended.vertex i=Q y := by
    intro i j same
    induction i using Fin.lastCases with
    | last => simp only [extended,Graph.SimplePath.snoc,Fin.lastCases_last]
    | cast i =>
      simp only [extended,Graph.SimplePath.snoc,Fin.lastCases_castSucc] at same ⊢
      obtain ⟨k,ek⟩ := leftIn i
      obtain ⟨l,el⟩ := inB j
      exact False.elim (apart k l (ek.symm.trans (same.trans el)))
  let full := extended.join B meeting
  have length : (a-1+1)+(u-a-1)+1=u := by have := x.isLt;omega
  simpa only [HasPath,length] using Nonempty.intro (indexedPath full)

/-- A clique and a complete cut to at most as many independent
outside labels produce a path through every supplied vertex. -/
theorem split_clique_has_path {N d w : Nat} (room : w≤d) (G : Graph N)
    (D : Fin d → Fin N) (W : Fin w → Fin N)
    (di : Function.Injective D) (wi : Function.Injective W) (apart : ∀ i j,D i≠W j)
    (clique : ∀ i j,i≠j → G.Adj (D i) (D j))
    (cut : ∀ i j,G.Adj (D i) (W j)) : HasPath G (d+w) := by
  refine ⟨⟨SplitCliquePath.vertex room D W,SplitCliquePath.injective room D W di wi apart,?_⟩⟩
  intro i
  change G.Adj (SplitCliquePath.vertex room D W ⟨i.val,by omega⟩)
    (SplitCliquePath.vertex room D W ⟨i.val+1,by omega⟩)
  by_cases early : i.val<2*w
  · by_cases even : i.val%2=0
    · have nextEarly : i.val+1<2*w := by omega
      have nextOdd : (i.val+1)%2≠0 := by omega
      simp only [SplitCliquePath.vertex,early,nextEarly,even,nextOdd,dite_eq_left,dite_eq_right]
      exact G.symmetric (cut _ _)
    · by_cases nextEarly : i.val+1<2*w
      · have nextEven : (i.val+1)%2=0 := by omega
        simp only [SplitCliquePath.vertex,early,nextEarly,even,nextEven,dite_eq_left,dite_eq_right]
        exact cut _ _
      · simp only [SplitCliquePath.vertex,early,nextEarly,even,dite_eq_left,dite_eq_right]
        apply clique
        intro same
        have equal : i.val/2=i.val+1-w := congrArg (fun k : Fin d => k.val) same
        omega
  · have nextEarly : ¬i.val+1<2*w := by omega
    simp only [SplitCliquePath.vertex,early,nextEarly,dite_eq_left,dite_eq_right]
    apply clique
    intro same
    have equal : i.val-w=i.val+1-w := congrArg (fun k : Fin d => k.val) same
    omega

/-- A fresh vertex touching both sides of a real complete cut closes
an odd cycle; all supports and the closing edge are explicit. -/
theorem opposite_attachment_cycle {N a b m : Nat} (two : 2≤m) (G : Graph N)
    (P : Fin a → Fin N) (Q : Fin b → Fin N)
    (pi : Function.Injective P) (qi : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j))
    (roomP : m≤a) (roomQ : m≤b) (x : Fin N)
    (awayP : ∀ i,P i≠x) (awayQ : ∀ i,Q i≠x)
    (p : Fin a) (q : Fin b) (first : G.Adj x (P p)) (last : G.Adj (Q q) x) :
    ContainsExact G (2*m+1) := by
  obtain ⟨path,inside⟩ := opposite_sides (d:=m-1) G (by omega) (by omega) (by omega)
    P Q pi qi apart cut p q
  have fresh : ∀ i,path.vertex i≠x := by
    intro i
    rcases inside i with ⟨j,same⟩ | ⟨j,same⟩
    · rw [same];exact awayP j
    · rw [same];exact awayQ j
  let full := path.snoc x fresh last
  have actual : ContainsExact G ((2*(m-1)+1)+1+1) :=
    ⟨full.vertex,full.injective,G.cycle_embedding_of_closed_path full first⟩
  have length : (2*(m-1)+1)+1+1=2*m+1 := by omega
  simpa only [length] using actual

#print axioms Erdos556External.PathCyclePrimitives.two_cliques_join_path
#print axioms Erdos556External.PathCyclePrimitives.opposite_attachment_cycle

end Erdos556External.PathCyclePrimitives
