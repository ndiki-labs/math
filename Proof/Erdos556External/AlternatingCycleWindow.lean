module
import all Erdos556External.MaximalCycleRecruitment

/-! Private #556, Christian Hissibini. Károlyi--Rosta2001 section4.2.
Necessary consumer: maximal alternating-path extension/closure. Offsets
are actual cyclic positions; no path or injectivity of its interior is
supplied. WIP outside the admitted inventory.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

structure Window {N L : Nat} (H : Graph N) (cycle : Fin L → Fin N) (E : List (Fin N)) (m : Nat) where
  anchors : Nat
  positive : 1≤anchors
  bounded : anchors+1≤m
  outer : Fin (anchors+1) → Fin N
  outer_injective : Function.Injective outer
  outer_mem : ∀ i,outer i∈E
  base : Fin L
  offset : Fin anchors → Nat
  first_zero : offset ⟨0,by omega⟩=0
  strict : ∀ i j,i.val<j.val → offset i<offset j
  step : ∀ i : Fin (anchors-1),
    offset ⟨i.val+1,by have := i.isLt;omega⟩=offset ⟨i.val,by have := i.isLt;omega⟩+1 ∨
    offset ⟨i.val+1,by have := i.isLt;omega⟩=offset ⟨i.val,by have := i.isLt;omega⟩+2
  span : ∀ i,offset i≤L-4
  left_edge : ∀ i,H.Adj (outer i.castSucc) (cycle (cycleStep base (offset i)))
  right_edge : ∀ i,H.Adj (cycle (cycleStep base (offset i))) (outer i.succ)

noncomputable def Window.path {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N} {E : List (Fin N)}
    (W : Window H cycle E m) (four : 4≤L) (cycleDistinct : Function.Injective cycle)
    (outside : ∀ x∈E,∀ i,x≠cycle i) :
    H.SimplePath (2*W.anchors) (W.outer 0) (W.outer (Fin.last W.anchors)) := by
  let inner := fun i => cycle (cycleStep W.base (W.offset i))
  have innerDistinct : Function.Injective inner := by
    intro i j equal
    let a : Fin L := ⟨W.offset i,by have := W.span i;omega⟩
    let b : Fin L := ⟨W.offset j,by have := W.span j;omega⟩
    have indices := cycleRotation_injective W.base
      (show cycleStep W.base a.val=cycleStep W.base b.val from cycleDistinct equal)
    have values := congrArg (fun q : Fin L => q.val) indices
    change W.offset i=W.offset j at values
    apply Fin.ext
    by_cases less : i.val<j.val
    · have increasing := W.strict i j less;omega
    by_cases greater : j.val<i.val
    · have increasing := W.strict j i greater;omega
    · omega
  exact H.alternatingPath W.outer inner W.outer_injective innerDistinct
    (fun i j => outside _ (W.outer_mem i) _) W.left_edge W.right_edge

private theorem pick_two {N : Nat} (E : List (Fin N)) (distinct : E.Nodup) (two : 2≤E.length) :
    ∃ vertices : Fin 2 → Fin N,Function.Injective vertices ∧ ∀ i,vertices i∈E := by
  obtain ⟨indices,indicesDistinct,_⟩ := choose_indices (n:=E.length) (s:=2) [] (by simpa using two)
  exact ⟨BoolDomainTransport.label E ∘ indices,
    (BoolDomainTransport.label_injective E distinct).comp indicesDistinct,fun i => List.getElem_mem _⟩

private theorem seed_window {N L m : Nat} (two : 2≤m) (four : 4≤L)
    (H : Graph N) (cycle : Fin L → Fin N) (E : List (Fin N)) (distinct : E.Nodup)
    (stock : m+1≤E.length)
    (common : ∀ u∈E,∀ v∈E,u≠v → ∀ base : Fin L,
      ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val))) :
    ∃ W : Window H cycle E m,W.anchors=1 := by
  obtain ⟨outer,outerDistinct,outerIn⟩ := pick_two E distinct (by omega)
  let base : Fin L := ⟨0,by omega⟩
  have different : outer 0≠outer 1 := fun equal => (by decide : (0 : Fin 2)≠1) (outerDistinct equal)
  obtain ⟨j,left,right⟩ := common _ (outerIn 0) _ (outerIn 1) different base
  let W : Window H cycle E m := {
    anchors := 1
    positive := by omega
    bounded := by omega
    outer := outer
    outer_injective := outerDistinct
    outer_mem := outerIn
    base := cycleStep base j.val
    offset := fun _ => 0
    first_zero := rfl
    strict := by intro i k less;have := i.isLt;have := k.isLt;omega
    step := Fin.elim0
    span := by intro i;omega
    left_edge := by
      intro i
      have index : i=0 := Fin.ext (by have := i.isLt;omega)
      subst i
      change H.Adj (outer 0) (cycle (cycleStep (cycleStep base j.val) 0))
      rw [cycleStep_add,Nat.add_zero]
      exact left
    right_edge := by
      intro i
      have index : i=0 := Fin.ext (by have := i.isLt;omega)
      subst i
      change H.Adj (cycle (cycleStep (cycleStep base j.val) 0)) (outer 1)
      rw [cycleStep_add,Nat.add_zero]
      exact H.symmetric right }
  exact ⟨W,rfl⟩

private theorem exists_maximal_window {N L m : Nat} (two : 2≤m) (four : 4≤L)
    (H : Graph N) (cycle : Fin L → Fin N) (E : List (Fin N)) (distinct : E.Nodup)
    (stock : m+1≤E.length)
    (common : ∀ u∈E,∀ v∈E,u≠v → ∀ base : Fin L,
      ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val))) :
    ∃ W : Window H cycle E m,∀ other : Window H cycle E m,other.anchors≤W.anchors := by
  let admissible := fun q => ∃ W : Window H cycle E m,W.anchors=q
  have nonempty : ∃ q,admissible q := ⟨1,seed_window two four H cycle E distinct stock common⟩
  have bound : ∀ q,admissible q → q≤m-1 := by
    intro q data
    obtain ⟨W,equal⟩ := data
    have cap := W.bounded
    omega
  obtain ⟨q,⟨W,equal⟩,largest⟩ := exists_maximal_nat_of_bound admissible (m-1) nonempty bound
  refine ⟨W,?_⟩
  intro other
  have cap := largest other.anchors (show admissible other.anchors from ⟨other,rfl⟩)
  omega

private theorem reserves_for_window {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (distinct : E.Nodup)
    (r : Nat) (room : r+W.anchors+1≤E.length) :
    ∃ fresh : Fin r → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈E) ∧
      ∀ i j,fresh i≠W.outer j := by
  classical
  let used := (List.finRange (W.anchors+1)).map W.outer
  let pool := Erdos556.DistinctRepresentatives.available E used
  have poolDistinct : pool.Nodup := distinct.filter _
  have budget := Erdos556.DistinctRepresentatives.available_budget E used distinct
  have usedLength : used.length=W.anchors+1 := by simp [used]
  change E.length≤pool.length+used.length at budget
  obtain ⟨indices,indicesDistinct,_⟩ := choose_indices (n:=pool.length) (s:=r) [] (by simp only [List.length_nil,Nat.add_zero];omega)
  let fresh := BoolDomainTransport.label pool ∘ indices
  have inPool : ∀ i,fresh i∈pool := fun i => List.getElem_mem _
  have facts : ∀ i,fresh i∈E ∧ fresh i∉used := by
    intro i
    exact (Erdos556.DistinctRepresentatives.mem_available (fresh i) E used).mp (inPool i)
  refine ⟨fresh,(BoolDomainTransport.label_injective pool poolDistinct).comp indicesDistinct,
    fun i => (facts i).1,?_⟩
  intro i j equal
  exact (facts i).2 (List.mem_map.mpr ⟨j,List.mem_finRange j,equal.symm⟩)

structure Prepared {N : Nat} (G H : Graph N) (m : Nat) where
  length : Nat
  four : 4≤length
  small : length≤2*m
  cycle : Fin length → Fin N
  cycle_injective : Function.Injective cycle
  max_first : ¬G.HasCycleAtLeast (length+1)
  max_second : ¬H.HasCycleAtLeast (length+1)
  E : List (Fin N)
  canonical : E=MaximalCycleRecruitment.exterior cycle
  exterior_nodup : E.Nodup
  partition : length+E.length=N
  stock : m+1≤E.length
  outside : ∀ x∈E,∀ i,x≠cycle i
  red_first : Bool
  red_rim : ∀ i,(if red_first then G else H).Adj (cycle i) (cycle (cycleStep i 1))
  window : Window (if red_first then H else G) cycle E m
  maximum : ∀ other : Window (if red_first then H else G) cycle E m,other.anchors≤window.anchors
  path : (if red_first then H else G).SimplePath (2*window.anchors)
    (window.outer 0) (window.outer (Fin.last window.anchors))
  path_order : ∀ i,path.vertex i=
    if even : i.val%2=0 then window.outer ⟨i.val/2,by have := i.isLt;omega⟩
    else cycle (cycleStep window.base (window.offset ⟨i.val/2,by have := i.isLt;omega⟩))
  path_support : ∀ i,path.vertex i∈E ∨ ∃ j,path.vertex i=cycle j
  reserves : ∀ r,r+window.anchors+1≤E.length →
    ∃ fresh : Fin r → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈E) ∧
      (∀ i j,fresh i≠window.outer j) ∧ ∀ i k,fresh i≠path.vertex k

private theorem pack {N L m : Nat} (two : 2≤m) (G H : Graph N)
    (four : 4≤L) (small : L≤2*m) (cycle : Fin L → Fin N) (cycleDistinct : Function.Injective cycle)
    (maxG : ¬G.HasCycleAtLeast (L+1)) (maxH : ¬H.HasCycleAtLeast (L+1))
    (E : List (Fin N)) (canonical : E=MaximalCycleRecruitment.exterior cycle)
    (exteriorDistinct : E.Nodup) (partition : L+E.length=N) (stock : m+1≤E.length)
    (outside : ∀ x∈E,∀ i,x≠cycle i) (redFirst : Bool)
    (rim : ∀ i,(if redFirst then G else H).Adj (cycle i) (cycle (cycleStep i 1)))
    (common : ∀ u∈E,∀ v∈E,u≠v → ∀ base : Fin L,
      ∃ j : Fin 4,(if redFirst then H else G).Adj u (cycle (cycleStep base j.val)) ∧
        (if redFirst then H else G).Adj v (cycle (cycleStep base j.val))) :
    Nonempty (Prepared G H m) := by
  let blue := if redFirst then H else G
  obtain ⟨W,maximum⟩ := exists_maximal_window two four blue cycle E exteriorDistinct stock common
  let path := W.path four cycleDistinct outside
  have order : ∀ i,path.vertex i=
      if even : i.val%2=0 then W.outer ⟨i.val/2,by have := i.isLt;omega⟩
      else cycle (cycleStep W.base (W.offset ⟨i.val/2,by have := i.isLt;omega⟩)) := by
    intro i
    rfl
  have support : ∀ i,path.vertex i∈E ∨ ∃ j,path.vertex i=cycle j := by
    intro i
    rw [order]
    split
    · exact Or.inl (W.outer_mem _)
    · exact Or.inr ⟨_,rfl⟩
  have reserves : ∀ r,r+W.anchors+1≤E.length →
      ∃ fresh : Fin r → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈E) ∧
        (∀ i j,fresh i≠W.outer j) ∧ ∀ i k,fresh i≠path.vertex k := by
    intro r room
    obtain ⟨fresh,freshDistinct,freshIn,avoidOuter⟩ := reserves_for_window W exteriorDistinct r room
    refine ⟨fresh,freshDistinct,freshIn,avoidOuter,?_⟩
    intro i k equal
    rw [order] at equal
    split at equal
    · exact avoidOuter i _ equal
    · exact outside _ (freshIn i) _ equal
  exact ⟨{
    length := L
    four := four
    small := small
    cycle := cycle
    cycle_injective := cycleDistinct
    max_first := maxG
    max_second := maxH
    E := E
    canonical := canonical
    exterior_nodup := exteriorDistinct
    partition := partition
    stock := stock
    outside := outside
    red_first := redFirst
    red_rim := rim
    window := W
    maximum := maximum
    path := path
    path_order := order
    path_support := support
    reserves := reserves }⟩

theorem prepare_from_no_consecutive_cycles {m : Nat} (six : 6≤m)
    (G H : Graph (3*m+1)) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    Nonempty (Prepared G H m) := by
  obtain ⟨L,cycle,four,small,cycleDistinct,maxG,maxH,exteriorDistinct,partition,stock,outside,windows⟩ :=
    MaximalCycleRecruitment.frame_from_no_consecutive_cycles six G H covers noGodd noHodd noGeven noHeven
  rcases windows with ⟨redRim,common⟩ | ⟨redRim,common⟩
  · exact pack (by omega) G H four small cycle cycleDistinct maxG maxH
      (MaximalCycleRecruitment.exterior cycle) rfl exteriorDistinct partition stock outside true redRim common
  · exact pack (by omega) G H four small cycle cycleDistinct maxG maxH
      (MaximalCycleRecruitment.exterior cycle) rfl exteriorDistinct partition stock outside false redRim common

#check prepare_from_no_consecutive_cycles
#print axioms prepare_from_no_consecutive_cycles
end Erdos556External.AlternatingCycleWindow
