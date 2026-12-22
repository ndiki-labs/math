module
import all Erdos556External.C6FanSampling
import all Erdos556External.C6BlockMaximality

/-! Christian Hissibini. An actual short exterior segment either closes
with a sampled complementary path or falls in one of the common-neighbour
exceptions. The four-vertex clique without leaves uses square absorption. -/
namespace Erdos556External.C6FanStrongInduction

open C6FanEdgePaths C6FanSampling C6FanTemplates C6StrongInduction
open C6SquareBlocks C6ShortCyclePaths SimpleGraph Erdos556.OddWindows
set_option autoImplicit false
universe u

/-- Exclude an ambient path of two to four edges whose endpoints are
supported and whose internal vertices are all outside the support. -/
def NoExternalSegment {V : Type u} (G B : SimpleGraph V) : Prop :=
  ∀ (n : Nat), 2 ≤ n → n ≤ 4 → ∀ p : Path G.Adj (n+1),
    p.vertex ⟨0, by omega⟩ ∈ B.support → p.vertex ⟨n, by omega⟩ ∈ B.support →
    (∀ i : Fin (n+1), 0 < i.val → i.val < n → p.vertex i ∉ B.support) → False

theorem same_support {V : Type u} {G A B : SimpleGraph V}
    (same : A.support = B.support) (outside : NoExternalSegment G A) : NoExternalSegment G B := by
  simpa only [NoExternalSegment,same] using outside

private theorem end_ne {V : Type u} {G : SimpleGraph V} {n : Nat} (lower : 2 ≤ n)
    (P : Path G.Adj (n+1)) : P.vertex ⟨n, by omega⟩ ≠ P.vertex ⟨0, by omega⟩ := by
  intro same
  have equal := congrArg Fin.val (P.injective same)
  change n=0 at equal
  omega

private theorem sampled_cycle {V : Type u} {G B : SimpleGraph V} {H : Fans B}
    (sub : B ≤ G) {n : Nat} (lower : 2 ≤ n) (upper : n ≤ 4) (P : Path G.Adj (n+1))
    (outside : ∀ t : Fin (n+1), 0 < t.val → t.val < n → P.vertex t ∉ B.support)
    (s : Sample H) {k : Fin 3} (size : k.val+3 = (6-n)+1) {i j : Fin 6}
    (hi : active s.shape i) (hj : active s.shape j)
    (atFirst : s.vertex i = P.vertex ⟨n, by omega⟩)
    (atLast : s.vertex j = P.vertex ⟨0, by omega⟩) (normal : ¬ exceptional s.shape k i j) :
    HasCycle G 6 := by
  have different : i ≠ j := fun h => end_ne lower P (atFirst.symm.trans ((congrArg s.vertex h).trans atLast))
  obtain ⟨p, starts, ends⟩ := C6FanSampling.paths s k i j hi hj different normal
  let Q : Path B.Adj ((6-n)+1) :=
    { vertex := fun t => p.vertex ⟨t.val, by omega⟩
      injective := by
        intro x y equal
        have he := p.injective equal
        exact Fin.ext (congrArg (fun i : Fin (k.val+3)=>i.val) he)
      step := fun t => p.step ⟨t.val, by omega⟩ }
  have finish : Q.vertex ⟨6-n, by omega⟩ = P.vertex ⟨0, by omega⟩ := by
    have index : (⟨6-n, by omega⟩ : Fin (k.val+3)) = ⟨k.val+3-1, by omega⟩ :=
      Fin.ext (by change 6-n=k.val+3-1;omega)
    change p.vertex ⟨6-n, by omega⟩ = P.vertex ⟨0, by omega⟩
    rw [index]
    exact ends.trans atLast
  exact close_outside_segment sub lower upper P outside Q (starts.trans atFirst) finish

private theorem middle_of_pair {V : Type u} {G B : SimpleGraph V} {H : Fans B} (s : Sample H)
    (P : Path G.Adj 3) {i j a : Fin 6}
    (start : s.vertex j = P.vertex 0) (finish : s.vertex i = P.vertex 2)
    (pair : (i = 0 ∧ j = a) ∨ (i = a ∧ j = 0))
    (common : ∀ w, G.Adj H.hub w → G.Adj (s.vertex a) w → w ∈ B.support) :
    P.vertex 1 ∈ B.support := by
  have leftEdge : G.Adj (s.vertex j) (P.vertex 1) := by rw [start]; exact P.step 0
  have rightEdge : G.Adj (s.vertex i) (P.vertex 1) := by rw [finish]; exact (P.step 1).symm
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact common _ (s.hub ▸ rightEdge) leftEdge
  · exact common _ (s.hub ▸ leftEdge) rightEdge

/-- Exclusion of exterior segments from the actual triangle-fan shape. -/
theorem triangle_no_outside {V : Type u} {G B : SimpleGraph V} (H : Fans B)
    (no6 : ¬ HasCycle G 6) (sub : B ≤ G)
    {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (ab : a ≠ b)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b)
    (onlyAnchors : ∀ l, H.other l = a ∨ H.other l = b)
    (leftExists : ∃ l, H.other l = a) (rightExists : ∃ l, H.other l = b)
    (commonA : ∀ w, G.Adj H.hub w → G.Adj a w → w ∈ B.support)
    (commonB : ∀ w, G.Adj H.hub w → G.Adj b w → w ∈ B.support) : NoExternalSegment G B := by
  intro n lower upper P first last outside
  obtain ⟨s,shape,anchors,i,j,hi,hj,atI,atJ⟩ :=
    triangle_endpoints H ha hb ab onlyCore onlyAnchors leftExists rightExists last first (end_ne lower P)
  let k : Fin 3 := ⟨4-n, by omega⟩
  by_cases exceptionalPair : exceptional s.shape k i j
  · obtain ⟨four, exceptions⟩ := exceptionalPair
    have two : n = 2 := by dsimp only [k] at four; omega
    subst n
    have small : s.shape.val < 2 := by
      rcases shape with zero | one
      · rw [zero]
        decide
      · rw [one]
        decide
    have common1 : ∀ w, G.Adj H.hub w → G.Adj (s.vertex 1) w → w ∈ B.support := by
      rcases anchors with ⟨one,_⟩ | ⟨one,_⟩
      · simpa only [one] using commonA
      · simpa only [one] using commonB
    have common2 : ∀ w, G.Adj H.hub w → G.Adj (s.vertex 2) w → w ∈ B.support := by
      rcases anchors with ⟨_,two⟩ | ⟨_,two⟩
      · simpa only [two] using commonB
      · simpa only [two] using commonA
    rcases exceptions with bare | ⟨_, left | right⟩ | ⟨large,_⟩
    · omega
    · exact outside 1 (by decide) (by decide) (middle_of_pair s P atJ atI left common1)
    · exact outside 1 (by decide) (by decide) (middle_of_pair s P atJ atI right common2)
    · omega
  exact no6 (sampled_cycle sub lower upper P outside s (k := k) (by dsimp only [k]; omega)
    hi hj atI atJ exceptionalPair)

/-- Strong induction of the two fans of a triangle. -/
theorem triangle {V : Type u} {G B : SimpleGraph V} (H : Fans B)
    (no6 : ¬ HasCycle G 6) (sub : B ≤ G)
    (induced : ∀ {v w : V}, v ∈ B.support → w ∈ B.support → G.Adj v w → B.Adj v w)
    {a b : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (ab : a ≠ b)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b)
    (onlyAnchors : ∀ l, H.other l = a ∨ H.other l = b)
    (leftExists : ∃ l, H.other l = a) (rightExists : ∃ l, H.other l = b)
    (commonA : ∀ w, G.Adj H.hub w → G.Adj a w → w ∈ B.support)
    (commonB : ∀ w, G.Adj H.hub w → G.Adj b w → w ∈ B.support) : StronglyInduced G B :=
  of_no_outside_segment induced
    (triangle_no_outside H no6 sub ha hb ab onlyCore onlyAnchors leftExists rightExists commonA commonB)

private theorem bare_clique_middle {V : Type u} [Finite V] {G : SimpleGraph V}
    (family : Block G) (H : Fans (graph family)) (s : Sample H)
    (shape : s.shape.val = 2) (empty : H.leaves = ∅)
    {a b c : V} (one : s.vertex 1 = a) (two : s.vertex 2 = b) (three : s.vertex 3 = c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (P : Path G.Adj 3) (first : P.vertex 0 ∈ (graph family).support)
    (last : P.vertex 2 ∈ (graph family).support) (external : P.vertex 1 ∉ (graph family).support) : False := by
  have coreOfSupport {v : V} (hv : v ∈ (graph family).support) : v ∈ H.core := by
    obtain ⟨w,edge⟩ := (mem_support (graph family)).1 hv
    rcases H.cases_adj edge with ⟨left,_⟩ | ⟨l,_,_⟩ | ⟨l,_,_⟩
    · exact left
    · exact False.elim (by have h := l.property; simpa [empty] using h)
    · exact False.elim (by have h := l.property; simpa [empty] using h)
  have active4 (j : Fin 4) : active s.shape (j.castLE (by decide : 4 ≤ 6)) := by
    simpa [active,total,shape] using j.isLt
  let f : Fin 4 ↪ V :=
    { toFun := fun j => s.vertex (j.castLE (by decide : 4 ≤ 6))
      inj' := by
        intro i j same
        have he := s.distinct (active4 i) (active4 j) same
        exact Fin.ext (congrArg (fun k : Fin 6=>k.val) he) }
  have inCore (j : Fin 4) : f j ∈ H.core :=
    s.core _ (active4 j) (by simpa [coreSize,shape] using j.isLt)
  have cover : (graph family).support ⊆ Set.range f := by
    intro v supported
    rcases onlyCore v (coreOfSupport supported) with atHub | first | second | third
    · exact ⟨0,s.hub.trans atHub.symm⟩
    · exact ⟨1,one.trans first.symm⟩
    · exact ⟨2,two.trans second.symm⟩
    · exact ⟨3,three.trans third.symm⟩
  obtain ⟨x,hx⟩ := cover first
  obtain ⟨y,hy⟩ := cover last
  have distinguish : P.vertex 0 ≠ P.vertex 2 := (end_ne (by decide : 2 ≤ 2) P).symm
  have different : x ≠ y := fun h => distinguish (hx.symm.trans ((congrArg f h).trans hy))
  have thirdExists : ∀ x y : Fin 4, x ≠ y → ∃ z : Fin 4, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨z,zx,zy⟩ := thirdExists x y different
  have towards : (graph family).Adj (P.vertex 2) (f z) := by
    rw [← hy]
    exact H.central (inCore y) (inCore z) (f.injective.ne zy.symm)
  have reverse : (graph family).Adj (f z) (P.vertex 0) := by
    rw [← hx]
    exact H.central (inCore z) (inCore x) (f.injective.ne zx)
  have outside : P.vertex 1 ≠ f z := fun equal => external (equal.symm ▸ reverse.mem_support_left)
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  have absorbed := C6BlockMaximality.absorb_four_core_path family f cover
    ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,rfl⟩ (P.step 0) (P.step 1) (sub towards) (sub reverse) distinguish outside
  exact external absorbed.symm.mem_support_left

/-- Exclusion of exterior segments from a four-vertex clique and its fan.
The empty-fan case is supplied separately by maximality or common-neighbour closure. -/
theorem clique_no_outside {V : Type u} {G B : SimpleGraph V} (H : Fans B)
    (no6 : ¬ HasCycle G 6) (sub : B ≤ G)
    {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (attachment : ∀ l : H.leaves, H.other l = a)
    (common : ∀ w, G.Adj H.hub w → G.Adj a w → w ∈ B.support)
    (bare : ∀ s : Sample H, s.shape.val = 2 → H.leaves = ∅ →
      s.vertex 1 = a → s.vertex 2 = b → s.vertex 3 = c →
      ∀ P : Path G.Adj 3, P.vertex 0 ∈ B.support → P.vertex 2 ∈ B.support →
        P.vertex 1 ∉ B.support → False) : NoExternalSegment G B := by
  intro n lower upper P first last outside
  obtain ⟨s,shape,one,two,three,empty,i,j,hi,hj,atI,atJ⟩ :=
    clique_endpoints H ha hb hc hubA hubB hubC ab ac bc onlyCore attachment last first (end_ne lower P)
  let k : Fin 3 := ⟨4-n, by omega⟩
  by_cases exceptionalPair : exceptional s.shape k i j
  · obtain ⟨four, exceptions⟩ := exceptionalPair
    have twoEdges : n = 2 := by dsimp only [k] at four; omega
    subst n
    rcases exceptions with bareShape | ⟨impossible,_⟩ | ⟨_,pair⟩
    · exact bare s bareShape (empty bareShape) one two three P first last (outside 1 (by decide) (by decide))
    · omega
    · exact outside 1 (by decide) (by decide)
        (middle_of_pair s P atJ atI pair (by simpa only [one] using common))
  exact no6 (sampled_cycle sub lower upper P outside s (k := k) (by dsimp only [k]; omega)
    hi hj atI atJ exceptionalPair)

/-- Strong induction in the actual maximal family of a four-vertex clique and its fan. -/
theorem clique {V : Type u} [Finite V] {G : SimpleGraph V} (family : Block G) (H : Fans (graph family))
    (no6 : ¬ HasCycle G 6)
    (induced : ∀ {v w : V}, v ∈ (graph family).support → w ∈ (graph family).support →
      G.Adj v w → (graph family).Adj v w)
    {a b c : V} (ha : a ∈ H.core) (hb : b ∈ H.core) (hc : c ∈ H.core)
    (hubA : H.hub ≠ a) (hubB : H.hub ≠ b) (hubC : H.hub ≠ c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (onlyCore : ∀ v ∈ H.core, v = H.hub ∨ v = a ∨ v = b ∨ v = c)
    (attachment : ∀ l : H.leaves, H.other l = a)
    (common : ∀ w, G.Adj H.hub w → G.Adj a w → w ∈ (graph family).support) :
    StronglyInduced G (graph family) :=
  of_no_outside_segment induced
    (clique_no_outside H no6 ((graph_le_allSquares family).trans (allSquares_le G))
      ha hb hc hubA hubB hubC ab ac bc onlyCore attachment common
      (fun s shape empty one two three => bare_clique_middle family H s shape empty one two three onlyCore))

#check triangle
#check clique
#print axioms triangle_no_outside
#print axioms clique_no_outside
#print axioms triangle
#print axioms clique

end Erdos556External.C6FanStrongInduction
