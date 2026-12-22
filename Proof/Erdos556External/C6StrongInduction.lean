module
import all Erdos556External.C6MaximalBicliques
import all Erdos556External.PathRouting
import Mathlib.Data.Nat.Find

/-! Christian Hissibini. Strong induction of a block follows from
induction on its support and exclusion of short paths whose interiors
are entirely outside. The block-cut consumer uses only actual paths. -/
namespace Erdos556External.C6StrongInduction

open Erdos556.OddWindows Erdos556.IndexedPaths C6ShortCyclePaths C6MaximalBicliques SimpleGraph
set_option autoImplicit false
universe u

/-- Every ambient path of at most four edges with endpoints in the block stays in the block. -/
def StronglyInduced {V : Type u} (G B : SimpleGraph V) : Prop :=
  ∀ (n : Nat), n ≤ 4 → ∀ p : Path G.Adj (n+1),
    p.vertex ⟨0, by omega⟩ ∈ B.support → p.vertex ⟨n, by omega⟩ ∈ B.support →
    ∀ i : Fin n, B.Adj (p.vertex ⟨i.val, by omega⟩) (p.vertex ⟨i.val+1, by omega⟩)

/-- Reduction to an outside segment with no internal vertex in the block. -/
theorem of_no_outside_segment {V : Type u} {G B : SimpleGraph V}
    (induced : ∀ {v w : V}, v ∈ B.support → w ∈ B.support → G.Adj v w → B.Adj v w)
    (noSegment : ∀ (n : Nat), 2 ≤ n → n ≤ 4 → ∀ p : Path G.Adj (n+1),
      p.vertex ⟨0, by omega⟩ ∈ B.support → p.vertex ⟨n, by omega⟩ ∈ B.support →
      (∀ i : Fin (n+1), 0 < i.val → i.val < n → p.vertex i ∉ B.support) → False) :
    StronglyInduced G B := by
  classical
  intro n bound p first last
  have inside (j : Fin (n+1)) : p.vertex j ∈ B.support := by
    by_contra absent
    let r := j.val
    let inBlock (i : Nat) : Prop := ∃ valid : i < n+1, p.vertex ⟨i, valid⟩ ∈ B.support
    have leftExists : ∃ d : Nat, d ≤ r ∧ inBlock (r-d) := by
      refine ⟨r, le_rfl, ?_⟩
      simpa only [Nat.sub_self] using (show inBlock 0 from ⟨by omega, first⟩)
    have rightExists : ∃ d : Nat, inBlock (r+d) := by
      refine ⟨n-r, ?_⟩
      have sum : r+(n-r) = n := by dsimp only [r]; omega
      simpa only [sum] using (show inBlock n from ⟨by omega, last⟩)
    let dl := Nat.find leftExists
    let dr := Nat.find rightExists
    have leftSpec : dl ≤ r ∧ inBlock (r-dl) := Nat.find_spec leftExists
    have rightSpec : inBlock (r+dr) := Nat.find_spec rightExists
    have rl : 0 < dl := by
      by_contra notPositive
      have zero : dl = 0 := by omega
      obtain ⟨_, member⟩ : inBlock r := by simpa only [zero, Nat.sub_zero] using leftSpec.2
      exact absent member
    have rr : 0 < dr := by
      by_contra notPositive
      have zero : dr = 0 := by omega
      obtain ⟨_, member⟩ : inBlock r := by simpa only [zero, Nat.add_zero] using rightSpec
      exact absent member
    let start := r-dl
    let stop := r+dr
    let length := stop-start
    have boundedLeft : dl ≤ r := leftSpec.1
    have earlier : start < r := by dsimp only [start]; omega
    have later : r < stop := by dsimp only [stop]; omega
    obtain ⟨iStart, startIn⟩ : inBlock start := leftSpec.2
    obtain ⟨iStop, stopIn⟩ : inBlock stop := rightSpec
    have sum : start+length = stop := by dsimp only [length]; omega
    have width : 2 ≤ length ∧ length ≤ 4 := by omega
    let W := p.window (D := length) ⟨start, by omega⟩
    have Wfirst : W.vertex ⟨0, by omega⟩ ∈ B.support := startIn
    have Wlast : W.vertex ⟨length, by omega⟩ ∈ B.support := by
      have index : (⟨start+length, by omega⟩ : Fin (n+1)) = ⟨stop, iStop⟩ := Fin.ext sum
      change p.vertex ⟨start+length, by omega⟩ ∈ B.support
      rwa [index]
    apply noSegment length width.1 width.2 W Wfirst Wlast
    intro i positive internal member
    let t := start+i.val
    have point : inBlock t := ⟨by dsimp only [t]; omega, member⟩
    have afterStart : start < t := by dsimp only [t]; omega
    have beforeStop : t < stop := by dsimp only [t]; omega
    by_cases before : t < r
    · have near : r-t ≤ r ∧ inBlock (r-(r-t)) := by
        refine ⟨by omega, ?_⟩
        simpa only [show r-(r-t) = t by omega] using point
      have minimal : dl ≤ r-t := Nat.find_min' leftExists near
      dsimp only [start] at afterStart
      omega
    by_cases after : r < t
    · have near : inBlock (r+(t-r)) := by
        simpa only [show r+(t-r) = t by omega] using point
      have minimal : dr ≤ t-r := Nat.find_min' rightExists near
      dsimp only [stop] at beforeStop
      omega
    have same : t = r := by omega
    have pointAtR : inBlock r := same ▸ point
    obtain ⟨_, atR⟩ := pointAtR
    exact absent atR
  intro i
  exact induced (inside ⟨i.val, by omega⟩) (inside ⟨i.val+1, by omega⟩) (p.step ⟨i.val, by omega⟩)

/-- An internal path of complementary length for each possible outside-segment length. -/
def ComplementaryPaths {V : Type u} (B : SimpleGraph V) : Prop :=
  ∀ n : Nat, 2 ≤ n → n ≤ 4 → ∀ {x y : V}, x ∈ B.support → y ∈ B.support → x ≠ y →
    ∃ q : Path B.Adj ((6-n)+1), q.vertex ⟨0, by omega⟩ = x ∧ q.vertex ⟨6-n, by omega⟩ = y

/-- Close an actual hexagon from an external segment and a
complementary path in the block on the same endpoints. -/
theorem close_outside_segment {V : Type u} {G B : SimpleGraph V} (sub : B ≤ G)
    {n : Nat} (lower : 2 ≤ n) (upper : n ≤ 4) (P : Path G.Adj (n+1))
    (outside : ∀ i : Fin (n+1), 0 < i.val → i.val < n → P.vertex i ∉ B.support)
    (Q : Path B.Adj ((6-n)+1))
    (sharedStart : Q.vertex ⟨0, by omega⟩ = P.vertex ⟨n, by omega⟩)
    (closingEnd : Q.vertex ⟨6-n, by omega⟩ = P.vertex ⟨0, by omega⟩) : HasCycle G 6 := by
  let h := 6-n
  have long : 2 ≤ h := by dsimp only [h]; omega
  let Qambient : Path G.Adj (h+1) :=
    { vertex := Q.vertex
      injective := Q.injective
      step := fun i => sub (Q.step i) }
  let R := Qambient.window (D := h-1) ⟨0, by omega⟩
  have trimmed (j : Fin ((h-1)+1)) : R.vertex j = Q.vertex ⟨j.val, by omega⟩ := by
    simp [R, Path.window, Qambient]
  have shared : P.vertex ⟨n, by omega⟩ = R.vertex ⟨0, by omega⟩ := by
    rw [trimmed]
    exact sharedStart.symm
  have meet (i : Fin (n+1)) (j : Fin ((h-1)+1)) (same : P.vertex i = R.vertex j) :
      i.val = n ∧ j.val = 0 := by
    by_cases firstIndex : i.val = 0
    · have pIndex : i = ⟨0, by omega⟩ := Fin.ext firstIndex
      have repeated : Q.vertex ⟨j.val, by omega⟩ = Q.vertex ⟨h, by omega⟩ :=
        (trimmed j).symm.trans (same.symm.trans ((congrArg P.vertex pIndex).trans closingEnd.symm))
      have impossible := congrArg Fin.val (Q.injective repeated)
      change j.val=h at impossible
      have size := j.isLt
      change j.val<(h-1)+1 at size
      omega
    by_cases lastIndex : i.val = n
    · have pIndex : i = ⟨n, by omega⟩ := Fin.ext lastIndex
      have repeated : Q.vertex ⟨j.val, by omega⟩ = Q.vertex ⟨0, by omega⟩ :=
        (trimmed j).symm.trans (same.symm.trans ((congrArg P.vertex pIndex).trans sharedStart.symm))
      exact ⟨lastIndex, congrArg Fin.val (Q.injective repeated)⟩
    have inBlock : R.vertex j ∈ B.support := by
      have edge := Q.step ⟨j.val, by omega⟩
      rw [trimmed]
      exact edge.mem_support_left
    exact False.elim (outside i (by omega) (by omega) (same.symm ▸ inBlock))
  let combined := Erdos556External.PathRouting.join P R shared meet
  have firstCombined := Erdos556External.PathRouting.join_first P R shared meet
  have lastCombined := Erdos556External.PathRouting.join_last P R shared meet
  have lastIndex : (⟨(h-1)+1, by omega⟩ : Fin (h+1)) = ⟨h, by omega⟩ := Fin.ext (by change h-1+1=h;omega)
  have finalEdge : G.Adj (Q.vertex ⟨h-1, by omega⟩) (Q.vertex ⟨h, by omega⟩) := by
    have step := sub (Q.step ⟨h-1, by omega⟩)
    rwa [lastIndex] at step
  have endEdge : G.Adj (Q.vertex ⟨h-1, by omega⟩) (P.vertex ⟨0, by omega⟩) :=
    closingEnd ▸ finalEdge
  have ends : G.Adj (combined.vertex ⟨n+(h-1), by omega⟩) (combined.vertex ⟨0, by omega⟩) := by
    simpa only [combined, lastCombined, firstCombined, trimmed] using endEdge
  have formed : HasCycle G (n+(h-1)+1) :=
    (c6PathFact% Erdos556External.C6ShortCyclePaths.close) combined (by omega)
      (by simpa only [Nat.add_sub_cancel] using ends)
  have length : n+(h-1)+1 = 6 := by dsimp only [h]; omega
  exact length ▸ formed

/-- A complementary internal path for each endpoint pair gives strong
induction once the block is induced on its support. -/
theorem of_complementary_paths {V : Type u} {G B : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (sub : B ≤ G)
    (induced : ∀ {v w : V}, v ∈ B.support → w ∈ B.support → G.Adj v w → B.Adj v w)
    (paths : ComplementaryPaths B) : StronglyInduced G B := by
  refine of_no_outside_segment induced ?_
  intro n lower upper P first last outside
  have different : P.vertex ⟨n, by omega⟩ ≠ P.vertex ⟨0, by omega⟩ := by
    intro same
    have indices := congrArg Fin.val (P.injective same)
    change n=0 at indices
    omega
  obtain ⟨Q, shared, closes⟩ := paths n lower upper last first different
  exact no6 (close_outside_segment sub lower upper P outside Q shared closes)

/-- A short-cycle-free local subgraph of a strongly induced block
remains safe when inserted into any admissible ambient union. -/
theorem safe_choice {V : Type u} {G B J : SimpleGraph V} (closed : StronglyInduced G B)
    (no3 : ¬ HasCycle J 3) (no4 : ¬ HasCycle J 4) :
    ∀ X : SimpleGraph V, X ≤ G → X ⊓ B ≤ J → AvoidsShortCyclesOn X B := by
  intro X sub respect
  constructor
  · intro x y z block xy yz zx
    let P : Path G.Adj 3 := ofList [x,z,y]
      ⟨by simp [List.nodup_cons, zx.ne', xy.ne, yz.ne'],
        .cons (sub zx.symm) (.cons (sub yz.symm) (.single _))⟩ rfl
    have whole := closed 2 (by decide) P block.mem_support_left block.symm.mem_support_left
    exact no3 ((c6PathFact% Erdos556External.C6ShortCyclePaths.triangle)
      (respect ⟨zx.symm, whole 0⟩) (respect ⟨yz.symm, whole 1⟩) (respect ⟨xy.symm, block.symm⟩))
  · intro x y z w block xy yz zw wx xz yw
    let P : Path G.Adj 4 := ofList [x,w,z,y]
      ⟨by simp [List.nodup_cons, wx.ne', xz, xy.ne, zw.ne', yw.symm, yz.ne'],
        .cons (sub wx.symm) (.cons (sub zw.symm) (.cons (sub yz.symm) (.single _)))⟩ rfl
    have whole := closed 3 (by decide) P block.mem_support_left block.symm.mem_support_left
    exact no4 ((c6PathFact% Erdos556External.C6ShortCyclePaths.quad)
      (respect ⟨wx.symm, whole 0⟩) (respect ⟨zw.symm, whole 1⟩)
      (respect ⟨yz.symm, whole 2⟩) (respect ⟨xy.symm, block.symm⟩) xz yw.symm)

/-- Between any two supported vertices, a short path can be chosen
through any specified third supported vertex. -/
def ShortPathsThroughThird {V : Type u} (C : SimpleGraph V) : Prop :=
  ∀ {x y z : V}, x ∈ C.support → y ∈ C.support → z ∈ C.support → x ≠ y → z ≠ x → z ≠ y →
    ∃ (n : Nat) (p : Path C.Adj (n+1)), n ≤ 4 ∧
      p.vertex ⟨0, by omega⟩ = x ∧ p.vertex ⟨n, by omega⟩ = y ∧ ∃ i, p.vertex i = z

/-- A block containing a shared edge absorbs the other block whenever
the first is strongly induced and the second has the short path property. -/
theorem le_of_shared_edge {V : Type u} {G B C : SimpleGraph V} {x y : V}
    (closed : StronglyInduced G B) (sub : C ≤ G) (through : ShortPathsThroughThird C)
    (xyB : B.Adj x y) (xyC : C.Adj x y) : C ≤ B := by
  classical
  have all {z : V} (hz : z ∈ C.support) : z ∈ B.support := by
    by_cases zx : z = x
    · exact zx.symm ▸ xyB.mem_support_left
    by_cases zy : z = y
    · exact zy.symm ▸ xyB.symm.mem_support_left
    obtain ⟨n, p, bound, first, last, i, loc⟩ :=
      through xyC.mem_support_left xyC.symm.mem_support_left hz xyC.ne zx zy
    let ambient : Path G.Adj (n+1) :=
      { vertex := p.vertex
        injective := p.injective
        step := fun j => sub (p.step j) }
    have firstIn : ambient.vertex ⟨0, by omega⟩ ∈ B.support := first.symm ▸ xyB.mem_support_left
    have lastIn : ambient.vertex ⟨n, by omega⟩ ∈ B.support := last.symm ▸ xyB.symm.mem_support_left
    have inner : i.val < n := by
      by_contra notInner
      have endIndex : i = ⟨n, by omega⟩ := Fin.ext (by change i.val=n;have h:=i.isLt;omega)
      exact zy (loc.symm.trans (endIndex.symm ▸ last))
    have edge := closed n bound ambient firstIn lastIn ⟨i.val, inner⟩
    exact loc ▸ edge.mem_support_left
  intro a b adjacent
  let P : Path G.Adj 2 := ofList [a,b]
    ⟨by simp [List.nodup_cons, adjacent.ne], .cons (sub adjacent) (.single _)⟩ rfl
  exact closed 1 (by decide) P (all adjacent.mem_support_left) (all adjacent.symm.mem_support_left) 0

#check of_no_outside_segment
#check of_complementary_paths
#check safe_choice
#check le_of_shared_edge
#print axioms of_no_outside_segment
#print axioms of_complementary_paths
#print axioms safe_choice
#print axioms le_of_shared_edge

end Erdos556External.C6StrongInduction
