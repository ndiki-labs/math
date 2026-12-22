module
import all Erdos556External.ConsecutiveCycleUpper

/-! Private #556, Christian Hissibini. Candidate used-domain path/cycle route.
Generalize only the consumed KR alternating-window proof cone: actual
maximal cycle, actual exterior stock and actual path. The unused bound
length<=2*m is omitted from the NEW Prepared structure. Originals remain
unchanged. Each source proof below must compile and receive independent
kernel replay before any admission. This is not yet FLPS or the master.
-/
namespace Erdos556External.PathCycleWindow
open RamseyC9 ExteriorBlockReduction
open AlternatingCycleWindow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


/- Source AlternatingCycleWindow.lean -/
open RamseyC9 ExteriorBlockReduction

private theorem part0_pick_two {N : Nat} (E : List (Fin N)) (distinct : E.Nodup) (two : 2≤E.length) :
    ∃ vertices : Fin 2 → Fin N,Function.Injective vertices ∧ ∀ i,vertices i∈E := by
  obtain ⟨indices,indicesDistinct,_⟩ := choose_indices (n:=E.length) (s:=2) [] (by simpa using two)
  exact ⟨BoolDomainTransport.label E ∘ indices,
    (BoolDomainTransport.label_injective E distinct).comp indicesDistinct,fun i => List.getElem_mem _⟩



private theorem part0_seed_window {N L m : Nat} (two : 2≤m) (four : 4≤L)
    (H : Graph N) (cycle : Fin L → Fin N) (E : List (Fin N)) (distinct : E.Nodup)
    (stock : m+1≤E.length)
    (common : ∀ u∈E,∀ v∈E,u≠v → ∀ base : Fin L,
      ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val))) :
    ∃ W : Window H cycle E m,W.anchors=1 := by
  obtain ⟨outer,outerDistinct,outerIn⟩ := part0_pick_two E distinct (by omega)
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



private theorem part0_exists_maximal_window {N L m : Nat} (two : 2≤m) (four : 4≤L)
    (H : Graph N) (cycle : Fin L → Fin N) (E : List (Fin N)) (distinct : E.Nodup)
    (stock : m+1≤E.length)
    (common : ∀ u∈E,∀ v∈E,u≠v → ∀ base : Fin L,
      ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val))) :
    ∃ W : Window H cycle E m,∀ other : Window H cycle E m,other.anchors≤W.anchors := by
  let admissible := fun q => ∃ W : Window H cycle E m,W.anchors=q
  have nonempty : ∃ q,admissible q := ⟨1,part0_seed_window two four H cycle E distinct stock common⟩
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



private theorem part0_reserves_for_window {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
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



private theorem part0_pack {N L m : Nat} (two : 2≤m) (G H : Graph N)
    (four : 4≤L) (cycle : Fin L → Fin N) (cycleDistinct : Function.Injective cycle)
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
  obtain ⟨W,maximum⟩ := part0_exists_maximal_window two four blue cycle E exteriorDistinct stock common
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
    obtain ⟨fresh,freshDistinct,freshIn,avoidOuter⟩ := part0_reserves_for_window W exteriorDistinct r room
    refine ⟨fresh,freshDistinct,freshIn,avoidOuter,?_⟩
    intro i k equal
    rw [order] at equal
    split at equal
    · exact avoidOuter i _ equal
    · exact outside _ (freshIn i) _ equal
  exact ⟨{
    length := L
    four := four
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




/- Source AlternatingWindowExtensions.lean -/
open RamseyC9 ExteriorBlockReduction

private theorem part1_replaceLast_avoid {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (edge : H.Adj (cycle (cycleStep W.base W.lastOffset)) fresh)
    (other : Fin N) (otherAvoid : ∀ i,other≠W.outer i) (different : other≠fresh) :
    ∀ i,other≠(W.replaceLast fresh freshIn freshAvoid edge).outer i := by
  change ∀ i : Fin (W.anchors+1),other≠Fin.lastCases fresh (fun k : Fin W.anchors => W.outer k.castSucc) i
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Window.replaceLast,Fin.lastCases_last] using different
  | cast i =>
    change other≠Fin.lastCases fresh (fun k : Fin W.anchors => W.outer k.castSucc) i.castSucc
    rw [Fin.lastCases_castSucc]
    exact otherAvoid i.castSucc



private theorem part1_no_consecutive_contacts {N L : Nat} (four : 4≤L) (G : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬G.HasCycleAtLeast (L+1)) (w : Fin N) (outside : ∀ i,cycle i≠w)
    (i : Fin L) (first : G.Adj w (cycle i)) : ¬G.Adj w (cycle (cycleStep i 1)) := by
  intro second
  let initial := Graph.SimplePath.one (G.symmetric first)
  have fresh : ∀ j,initial.vertex j≠cycle (cycleStep i 1) := by
    intro j equal
    change (if j.val=0 then cycle i else w)=cycle (cycleStep i 1) at equal
    split at equal
    · exact Erdos556.next_ne (by omega) i (distinct equal)
    · exact outside _ equal.symm
  let path := initial.snoc (cycle (cycleStep i 1)) fresh second
  have internal : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠cycle t := by
    intro j positive before t
    have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
    rw [location]
    simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,initial,Graph.SimplePath.one,
      ite_eq_right (show ¬(1 : Nat)=0 by decide)] using Ne.symm (outside t)
  have impossible := G.longestCycle_ear_bound cycle distinct rim maximal i 1 (by omega) (by omega)
    (by omega) path internal
  omega



private theorem Prepared.part1_no_blue_append {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (slack : P.window.anchors+1<m) (gap : Nat) (gapSize : gap=1 ∨ gap=2)
    (room : P.window.lastOffset+gap+4≤P.length)
    (fresh : Fin N) (freshIn : fresh∈P.E) (freshAvoid : ∀ i,fresh≠P.window.outer i) :
    ¬ ((if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+gap))) ∧
      (if P.red_first then H else G).Adj
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+gap))) fresh) := by
  rintro ⟨left,right⟩
  let extended := P.window.append slack gap gapSize room fresh freshIn freshAvoid left right
  have cap := P.maximum extended
  change P.window.anchors+1≤P.window.anchors at cap
  omega



private theorem part1_red_sides {N L : Nat} (four : 4≤L) (R B : Graph N)
    (covers : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (w : Fin N) (outside : ∀ i,w≠cycle i)
    (base : Fin L) (a : Nat) (contact : R.Adj w (cycle (cycleStep base (a+1)))) :
    B.Adj w (cycle (cycleStep base a)) ∧ B.Adj w (cycle (cycleStep base (a+2))) := by
  constructor
  · rcases covers w _ (outside _) with red | blue
    · have impossible := part1_no_consecutive_contacts four R cycle distinct rim maximal w
        (fun i => Ne.symm (outside i)) (cycleStep base a) red
      rw [cycleStep_add] at impossible
      exact False.elim (impossible contact)
    · exact blue
  · rcases covers w _ (outside _) with red | blue
    · have impossible := part1_no_consecutive_contacts four R cycle distinct rim maximal w
        (fun i => Ne.symm (outside i)) (cycleStep base (a+1)) contact
      rw [cycleStep_add,show a+1+1=a+2 by omega] at impossible
      exact False.elim (impossible red)
    · exact blue



private theorem part1_replace_append_impossible {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m)
    (largest : ∀ other : Window H cycle E m,other.anchors≤W.anchors)
    (slack : W.anchors+1<m) (gap : Nat) (gapSize : gap=1 ∨ gap=2)
    (room : W.lastOffset+gap+4≤L)
    (first second : Fin N) (firstIn : first∈E) (secondIn : second∈E)
    (firstAvoid : ∀ i,first≠W.outer i) (secondAvoid : ∀ i,second≠W.outer i)
    (different : second≠first)
    (lastEdge : H.Adj (cycle (cycleStep W.base W.lastOffset)) first)
    (nextLeft : H.Adj first (cycle (cycleStep W.base (W.lastOffset+gap))))
    (nextRight : H.Adj (cycle (cycleStep W.base (W.lastOffset+gap))) second) : False := by
  let changed := W.replaceLast first firstIn firstAvoid lastEdge
  have fresh := part1_replaceLast_avoid W first firstIn firstAvoid lastEdge second secondAvoid different
  have changedLeft : H.Adj (changed.outer (Fin.last changed.anchors))
      (cycle (cycleStep changed.base (changed.lastOffset+gap))) := by
    simpa only [changed,Window.replaceLast,Window.lastOffset,Window.lastIndex,Fin.lastCases_last] using nextLeft
  let grown := changed.append slack gap gapSize room second secondIn fresh changedLeft nextRight
  have impossible := largest grown
  change W.anchors+1≤W.anchors at impossible
  omega

/- KR2001 Lemma4.3, first forced-contact block, with actual recruited
reserves. a=offset(last), so the source guard t≤L−5 is a+6≤L.
No exclusivity of R/B is used: coverage and the real cycle maximum suffice.
-/


private theorem Prepared.part1_forced_endpoint_contacts {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (slack : P.window.anchors+1<m) (room : P.window.lastOffset+6≤P.length) :
    ∃ fresh : Fin 2 → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
      (∀ i k,fresh i≠P.path.vertex k) ∧
      (if P.red_first then G else H).Adj (P.window.outer (Fin.last P.window.anchors))
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
      (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) ∧
      ∀ i,(if P.red_first then G else H).Adj (fresh i)
          (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
        (if P.red_first then G else H).Adj (fresh i)
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let W := P.window
  have roomW : W.lastOffset+6≤P.length := room
  let x := fun j => P.cycle (cycleStep W.base (W.lastOffset+j))
  let finish := W.outer (Fin.last W.anchors)
  have coverRB : ∀ u v,u≠v → R.Adj u v ∨ B.Adj u v := by
    intro u v different
    rcases covers u v different with first | second
    · cases flag : P.red_first <;> simp [R,B,flag,first]
    · cases flag : P.red_first <;> simp [R,B,flag,second]
  have maxR : ¬R.HasCycleAtLeast (P.length+1) := by
    cases flag : P.red_first
    · simpa [R,flag] using P.max_second
    · simpa [R,flag] using P.max_first
  have sides (w : Fin N) (inside : w∈P.E) (j : Nat) (contact : R.Adj w (x (j+1))) :
      B.Adj w (x j) ∧ B.Adj w (x (j+2)) := by
    have actual := part1_red_sides P.four R B coverRB P.cycle P.cycle_injective P.red_rim maxR
      w (P.outside w inside) W.base (W.lastOffset+j)
    have red : R.Adj w (P.cycle (cycleStep W.base (W.lastOffset+j+1))) := by
      simpa only [x,Nat.add_assoc] using contact
    simpa only [x,Nat.add_assoc] using actual red
  obtain ⟨fresh,distinct,inE,avoidOuter,avoidPath⟩ := P.reserves 2 (by have := P.stock;omega)
  have noAppend (j : Nat) (gapSize : j=1 ∨ j=2) (i : Fin 2) :
      ¬(B.Adj finish (x j) ∧ B.Adj (x j) (fresh i)) :=
    P.part1_no_blue_append slack j gapSize (by rcases gapSize with first | second <;> omega)
      (fresh i) (inE i) (avoidOuter i)
  have endNotBlue : ¬B.Adj finish (x 1) := by
    intro endBlue
    have freshRed : ∀ i,R.Adj (fresh i) (x 1) := by
      intro i
      rcases coverRB (fresh i) (x 1) (P.outside _ (inE i) _) with red | blue
      · exact red
      · exact False.elim (noAppend 1 (Or.inl rfl) i ⟨endBlue,B.symmetric blue⟩)
    have firstSides := sides (fresh 0) (inE 0) 0 (freshRed 0)
    have secondSides := sides (fresh 1) (inE 1) 0 (freshRed 1)
    exact part1_replace_append_impossible W P.maximum slack 2 (Or.inr rfl) (by omega)
      (fresh 0) (fresh 1) (inE 0) (inE 1) (avoidOuter 0) (avoidOuter 1)
      (fun equal => (by decide : (1 : Fin 2)≠0) (distinct equal))
      (by simpa only [x,Nat.add_zero] using B.symmetric firstSides.1)
      firstSides.2 (B.symmetric secondSides.2)
  have endRed : R.Adj finish (x 1) := by
    rcases coverRB finish (x 1) (P.outside _ (W.outer_mem _) _) with red | blue
    · exact red
    · exact False.elim (endNotBlue blue)
  have endBlue2 : B.Adj finish (x 2) := (sides finish (W.outer_mem _) 0 endRed).2
  have freshRed2 : ∀ i,R.Adj (fresh i) (x 2) := by
    intro i
    rcases coverRB (fresh i) (x 2) (P.outside _ (inE i) _) with red | blue
    · exact red
    · exact False.elim (noAppend 2 (Or.inr rfl) i ⟨endBlue2,B.symmetric blue⟩)
  have freshRed0 : ∀ i,R.Adj (fresh i) (x 0) := by
    intro i
    rcases coverRB (fresh i) (x 0) (P.outside _ (inE i) _) with red | blue
    · exact red
    · let j : Fin 2 := if i=0 then 1 else 0
      have different : j≠i := by
        intro equal
        by_cases zero : i=0
        · simp only [j,zero] at equal
          exact (by decide : (1 : Fin 2)≠0) equal
        · have jZero : j=0 := by simp only [j,ite_eq_right zero]
          exact zero (equal.symm.trans jZero)
      have firstSides := sides (fresh i) (inE i) 1 (freshRed2 i)
      have secondSides := sides (fresh j) (inE j) 1 (freshRed2 j)
      exact False.elim (part1_replace_append_impossible W P.maximum slack 1 (Or.inl rfl) (by omega)
        (fresh i) (fresh j) (inE i) (inE j) (avoidOuter i) (avoidOuter j)
        (fun equal => different (distinct equal))
        (by simpa only [x,Nat.add_zero] using B.symmetric blue)
        firstSides.1 (B.symmetric secondSides.1))
  exact ⟨fresh,distinct,inE,avoidPath,endRed,endBlue2,fun i => ⟨by simpa only [x,Nat.add_zero] using freshRed0 i,freshRed2 i⟩⟩



theorem recruit_forced_contacts {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      P.window.anchors+1<m → P.window.lastOffset+6≤P.length →
      ∃ fresh : Fin 2 → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
        (∀ i k,fresh i≠P.path.vertex k) ∧
        (if P.red_first then G else H).Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
        (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) ∧
        ∀ i,(if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
          (if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) := by
  obtain ⟨P⟩ := (Nonempty.intro given)
  exact ⟨P,fun slack room => P.part1_forced_endpoint_contacts covers slack room⟩



/- Source AlternatingEndpointForcing.lean -/
open RamseyC9 ExteriorBlockReduction

private def part2_swapLastIndex (q : Nat) (positive : 1≤q) (i : Fin (q+1)) : Fin (q+1) :=
  if i=Fin.last q then ⟨q-1,by omega⟩
  else if i=⟨q-1,by omega⟩ then Fin.last q else i



private theorem part2_swapLast_last (q : Nat) (positive : 1≤q) :
    part2_swapLastIndex q positive (Fin.last q)=⟨q-1,by omega⟩ := by
  simp [part2_swapLastIndex]



private theorem Prepared.part2_avoids_outer {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (avoid : ∀ k,w≠P.path.vertex k) : ∀ i,w≠P.window.outer i := by
  intro i equal
  let k : Fin (2*P.window.anchors+1) := ⟨2*i.val,by have := i.isLt;omega⟩
  have atOuter : P.path.vertex k=P.window.outer i := by
    rw [P.path_order]
    split
    · apply congrArg P.window.outer
      apply Fin.ext
      change (2*i.val)/2=i.val
      omega
    · rename_i odd
      change ¬(2*i.val)%2=0 at odd
      omega
  exact avoid k (equal.trans atOuter.symm)



private theorem part2_complete_orientation {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]



private theorem part2_red_maximum {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first



theorem recruit_far_endpoint_contacts {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      P.window.anchors+1<m → P.window.lastOffset+6≤P.length →
      ∃ fresh : Fin 2 → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
        (∀ i k,fresh i≠P.path.vertex k) ∧
        (if P.red_first then G else H).Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
        (∀ i,(if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
          (if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base (P.window.lastOffset+2)))) ∧
        ∀ gap : Nat,gap=1 ∨ gap=2 →
          (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
            (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (2+gap))) ∧
          (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
            (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap))) := by
  obtain ⟨P,forced⟩ := recruit_forced_contacts six G H given covers
  refine ⟨P,?_⟩
  intro slack room
  obtain ⟨fresh,distinct,inE,avoid,endRed,_,contacts⟩ := forced slack room
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let base := cycleStep P.window.base P.window.lastOffset
  let finish := P.window.outer (Fin.last P.window.anchors)
  have freshOutside : ∀ i,fresh 0≠P.cycle i := P.outside _ (inE 0)
  have endOutside : ∀ i,finish≠P.cycle i := P.outside _ (P.window.outer_mem _)
  have different : finish≠fresh 0 := by
    apply Ne.symm
    simpa only [P.path.last] using avoid 0 (Fin.last (2*P.window.anchors))
  have first : R.Adj (fresh 0) (P.cycle (cycleStep base 0)) := by
    simpa only [base,cycleStep_add,Nat.add_zero] using (contacts 0).1
  have second : R.Adj (fresh 0) (P.cycle (cycleStep base 2)) := by
    simpa only [base,cycleStep_add] using (contacts 0).2
  have middle : R.Adj finish (P.cycle (cycleStep base 1)) := by
    simpa only [base,cycleStep_add] using endRed
  refine ⟨fresh,distinct,inE,avoid,endRed,contacts,?_⟩
  intro gap gapSize
  have noForward := MaximalCycleReplacement.two_contacts_forbid_forward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (part2_red_maximum P) base (fresh 0) finish freshOutside endOutside
    different first second middle gap gapSize
  have noBackward := MaximalCycleReplacement.two_contacts_forbid_backward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (part2_red_maximum P) base (fresh 0) finish freshOutside endOutside
    different first second middle gap gapSize
  constructor
  · rcases part2_complete_orientation P covers finish _ (endOutside _) with red | blue
    · exact False.elim (noForward red)
    · exact blue
  · rcases part2_complete_orientation P covers finish _ (endOutside _) with red | blue
    · exact False.elim (noBackward red)
    · exact blue



private theorem part2_blue_before_red {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin P.length)
    (contact : (if P.red_first then G else H).Adj w (P.cycle (cycleStep i 1))) :
    (if P.red_first then H else G).Adj w (P.cycle i) := by
  let R := if P.red_first then G else H
  rcases part2_complete_orientation P covers w (P.cycle i) (P.outside w inside i) with red | blue
  · let first := Graph.SimplePath.one (R.symmetric red)
    have fresh : ∀ j,first.vertex j≠P.cycle (cycleStep i 1) := by
      intro j equal
      change (if j.val=0 then P.cycle i else w)=P.cycle (cycleStep i 1) at equal
      split at equal
      · exact Erdos556.next_ne (by have := P.four;omega) i (P.cycle_injective equal)
      · exact P.outside w inside _ equal
    let path := first.snoc (P.cycle (cycleStep i 1)) fresh contact
    have interior : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠P.cycle t := by
      intro j positive before t
      have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
      rw [location]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,first,Graph.SimplePath.one,
        ite_eq_right (show ¬(1 : Nat)=0 by decide)] using P.outside w inside t
    have impossible := R.longestCycle_ear_bound P.cycle P.cycle_injective P.red_rim (part2_red_maximum P)
      i 1 (by omega) (by have := P.four;omega) (by omega) path interior
    omega
  · exact blue



private theorem part2_previous_contact {N L m : Nat} {B : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window B cycle E m) (four : 4≤L)
    (far : ∀ gap : Nat,gap=1 ∨ gap=2 → B.Adj (W.outer (Fin.last W.anchors))
      (cycle (cycleStep (cycleStep W.base W.lastOffset) (L-gap)))) :
    ∀ i : Fin W.anchors,i.val+2=W.anchors →
      B.Adj (W.outer (Fin.last W.anchors)) (cycle (cycleStep W.base (W.offset i))) := by
  intro i before
  have position : (⟨i.val+1,by omega⟩ : Fin W.anchors)=W.lastIndex := Fin.ext (show i.val+1=W.anchors-1 by omega)
  have step := W.step ⟨i.val,by omega⟩
  rw [position] at step
  change W.lastOffset=W.offset i+1 ∨ W.lastOffset=W.offset i+2 at step
  have turn (gap : Nat) (small : gap≤2) (last : W.lastOffset=W.offset i+gap) :
      cycleStep (cycleStep W.base W.lastOffset) (L-gap)=cycleStep W.base (W.offset i) := by
    rw [cycleStep_add,show W.lastOffset+(L-gap)=W.offset i+L by omega,
      ←cycleStep_add,cycleStep_period]
  rcases step with one | two
  · simpa only [turn 1 (by omega) one] using far 1 (Or.inl rfl)
  · simpa only [turn 2 (by omega) two] using far 2 (Or.inr rfl)



private theorem part2_force_previous_endpoint {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (slack : P.window.anchors+1<m) (room : P.window.lastOffset+6≤P.length)
    (fresh : Fin N) (freshIn : fresh∈P.E) (avoid : ∀ k,fresh≠P.path.vertex k)
    (fresh0 : (if P.red_first then G else H).Adj fresh (P.cycle (cycleStep P.window.base P.window.lastOffset)))
    (fresh2 : (if P.red_first then G else H).Adj fresh (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (far : ∀ gap : Nat,gap=1 ∨ gap=2 → (if P.red_first then H else G).Adj
      (P.window.outer (Fin.last P.window.anchors))
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap)))) :
    (if P.red_first then G else H).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
    ∀ gap : Nat,gap=1 ∨ gap=2 →
      (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
        (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (2+gap))) ∧
      (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
        (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap))) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let W := P.window
  have roomW : W.lastOffset+6≤P.length := room
  let base := cycleStep W.base W.lastOffset
  let finish := W.outer W.lastIndex.castSucc
  have freshAvoid := P.part2_avoids_outer fresh avoid
  let swapped := W.swapLastOuter (part2_previous_contact W P.four far)
  have swappedFresh : ∀ i,fresh≠swapped.outer i := by
    intro i
    exact freshAvoid (part2_swapLastIndex W.anchors W.positive i)
  have blue1 : B.Adj fresh (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    have red : R.Adj fresh (P.cycle (cycleStep (cycleStep W.base (W.lastOffset+1)) 1)) := by
      simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using fresh2
    exact part2_blue_before_red P covers fresh freshIn _ red
  have notBlue : ¬B.Adj finish (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro blue
    have endSwap : swapped.outer (Fin.last swapped.anchors)=finish := by
      change W.outer (part2_swapLastIndex W.anchors W.positive (Fin.last W.anchors))=finish
      rw [part2_swapLast_last]
      apply congrArg W.outer
      exact Fin.ext rfl
    have edge : B.Adj (swapped.outer (Fin.last swapped.anchors))
        (P.cycle (cycleStep swapped.base (swapped.lastOffset+1))) := by
      rw [endSwap]
      exact blue
    let extended := swapped.append slack 1 (Or.inl rfl) (by change W.lastOffset+1+4≤P.length;omega)
      fresh freshIn swappedFresh edge (B.symmetric blue1)
    have impossible := P.maximum extended
    change W.anchors+1≤W.anchors at impossible
    omega
  have endOutside : ∀ i,finish≠P.cycle i := P.outside _ (W.outer_mem _)
  have red : R.Adj finish (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    rcases part2_complete_orientation P covers finish _ (endOutside _) with yes | no
    · exact yes
    · exact False.elim (notBlue no)
  refine ⟨red,?_⟩
  intro gap gapSize
  have different : finish≠fresh := Ne.symm (freshAvoid W.lastIndex.castSucc)
  have first : R.Adj fresh (P.cycle (cycleStep base 0)) := by
    simpa only [base,cycleStep_add,Nat.add_zero] using fresh0
  have second : R.Adj fresh (P.cycle (cycleStep base 2)) := by
    simpa only [base,cycleStep_add] using fresh2
  have middle : R.Adj finish (P.cycle (cycleStep base 1)) := by
    simpa only [base,cycleStep_add] using red
  have noForward := MaximalCycleReplacement.two_contacts_forbid_forward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (part2_red_maximum P) base fresh finish (P.outside _ freshIn) endOutside
    different first second middle gap gapSize
  have noBackward := MaximalCycleReplacement.two_contacts_forbid_backward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (part2_red_maximum P) base fresh finish (P.outside _ freshIn) endOutside
    different first second middle gap gapSize
  constructor
  · rcases part2_complete_orientation P covers finish _ (endOutside _) with yes | no
    · exact False.elim (noForward yes)
    · exact no
  · rcases part2_complete_orientation P covers finish _ (endOutside _) with yes | no
    · exact False.elim (noBackward yes)
    · exact no



theorem recruit_two_endpoint_contacts {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      P.window.anchors+1<m → P.window.lastOffset+6≤P.length →
      ∃ fresh : Fin 2 → Fin N,Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
        (∀ i k,fresh i≠P.path.vertex k) ∧
        (∀ i,(if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
          (if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base (P.window.lastOffset+2)))) ∧
        ∀ u,u=P.window.outer P.window.lastIndex.castSucc ∨ u=P.window.outer (Fin.last P.window.anchors) →
          (if P.red_first then G else H).Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
          ∀ gap : Nat,gap=1 ∨ gap=2 →
            (if P.red_first then H else G).Adj u
              (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (2+gap))) ∧
            (if P.red_first then H else G).Adj u
              (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap))) := by
  obtain ⟨P,forced⟩ := recruit_far_endpoint_contacts six G H given covers
  refine ⟨P,?_⟩
  intro slack room
  obtain ⟨fresh,distinct,inE,avoid,endRed,contacts,far⟩ := forced slack room
  have previous := part2_force_previous_endpoint P covers slack room (fresh 0) (inE 0) (avoid 0)
    (contacts 0).1 (contacts 0).2 (fun gap size => (far gap size).2)
  refine ⟨fresh,distinct,inE,avoid,contacts,?_⟩
  intro u either
  rcases either with first | second
  · subst u;exact previous
  · subst u;exact ⟨endRed,far⟩



/- Source AlternatingWindowPrefix.lean -/
open RamseyC9 ExteriorBlockReduction


/- Source AlternatingWindowSpan.lean -/
open RamseyC9 ExteriorBlockReduction

private theorem part4_orient_cover {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]



private theorem part4_red_max {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first



private theorem part4_blue_before {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin P.length)
    (contact : (if P.red_first then G else H).Adj w (P.cycle (cycleStep i 1))) :
    (if P.red_first then H else G).Adj w (P.cycle i) := by
  let R := if P.red_first then G else H
  rcases part4_orient_cover P covers w (P.cycle i) (P.outside w inside i) with red | blue
  · let first := Graph.SimplePath.one (R.symmetric red)
    have fresh : ∀ j,first.vertex j≠P.cycle (cycleStep i 1) := by
      intro j equal
      change (if j.val=0 then P.cycle i else w)=P.cycle (cycleStep i 1) at equal
      split at equal
      · exact Erdos556.next_ne (by have := P.four;omega) i (P.cycle_injective equal)
      · exact P.outside w inside _ equal
    let path := first.snoc (P.cycle (cycleStep i 1)) fresh contact
    have interior : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠P.cycle t := by
      intro j positive before t
      have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
      rw [location]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,first,Graph.SimplePath.one,
        ite_eq_right (show ¬(1 : Nat)=0 by decide)] using P.outside w inside t
    have impossible := R.longestCycle_ear_bound P.cycle P.cycle_injective P.red_rim (part4_red_max P)
      i 1 (by omega) (by have := P.four;omega) (by omega) path interior
    omega
  · exact blue



private theorem part4_avoids_outer {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (avoid : ∀ k,w≠P.path.vertex k) : ∀ i,w≠P.window.outer i := by
  intro i equal
  let k : Fin (2*P.window.anchors+1) := ⟨2*i.val,by have := i.isLt;omega⟩
  have atOuter : P.path.vertex k=P.window.outer i := by
    rw [P.path_order]
    split
    · apply congrArg P.window.outer
      apply Fin.ext
      change (2*i.val)/2=i.val
      omega
    · rename_i odd
      change ¬(2*i.val)%2=0 at odd
      omega
  exact avoid k (equal.trans atOuter.symm)



private theorem part4_single_anchor_impossible {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (one : P.window.anchors=1) (slack : P.window.anchors+1<m)
    (room : P.window.lastOffset+6≤P.length)
    (fresh : Fin 2 → Fin N) (distinct : Function.Injective fresh) (inE : ∀ i,fresh i∈P.E)
    (avoid : ∀ i k,fresh i≠P.path.vertex k)
    (contacts : ∀ i,(if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
      (if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (back : (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) : False := by
  let B := if P.red_first then H else G
  let W := P.window
  have oneW : W.anchors=1 := one
  let base := cycleStep W.base W.lastOffset
  let pred := cycleStep base (P.length-1)
  have six : 6≤P.length := by omega
  have turn : cycleStep pred 1=base := by
    rw [cycleStep_add,show P.length-1+1=P.length by omega,cycleStep_period]
  have turnTwo : cycleStep pred 2=cycleStep W.base (W.lastOffset+1) := by
    calc
      cycleStep pred 2=cycleStep (cycleStep pred 1) 1 := (cycleStep_add pred 1 1).symm
      _=cycleStep base 1 := by rw [turn]
      _=cycleStep W.base (W.lastOffset+1) := cycleStep_add _ _ _
  have firstBlue : ∀ i,B.Adj (fresh i) (P.cycle pred) := by
    intro i
    apply part4_blue_before P covers (fresh i) (inE i) pred
    rw [turn]
    exact (contacts i).1
  have secondBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro i
    apply part4_blue_before P covers (fresh i) (inE i) _
    simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using (contacts i).2
  have oldIndex : W.lastIndex.castSucc=(0 : Fin (W.anchors+1)) := Fin.ext (show W.anchors-1=0 by omega)
  have oldBlue : B.Adj (W.outer 0) (P.cycle pred) := by
    change B.Adj (W.outer W.lastIndex.castSucc) (P.cycle pred) at back
    rw [oldIndex] at back
    exact back
  let pair : Fin 2 → Fin N := Fin.lastCases (fresh 0) (fun _ : Fin 1 => W.outer 0)
  have singleDistinct : Function.Injective (fun _ : Fin 1 => W.outer 0) := by
    intro i j _
    exact Fin.ext (by have := i.isLt;have := j.isLt;omega)
  have freshAvoid : ∀ i j,fresh i≠W.outer j := fun i => part4_avoids_outer P (fresh i) (avoid i)
  have pairDistinct : Function.Injective pair := injective_lastCases _ singleDistinct
    (fun _ => Ne.symm (freshAvoid 0 0))
  let outer : Fin 3 → Fin N := Fin.lastCases (fresh 1) pair
  have otherAvoid : ∀ i,pair i≠fresh 1 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simpa only [pair,Fin.lastCases_last] using
        (show fresh 0≠fresh 1 from fun equal => (by decide : (0 : Fin 2)≠1) (distinct equal))
    | cast i => simpa only [pair,Fin.lastCases_castSucc] using Ne.symm (freshAvoid 1 0)
  have outerDistinct : Function.Injective outer := injective_lastCases _ pairDistinct otherAvoid
  have outerIn : ∀ i,outer i∈P.E := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [outer,Fin.lastCases_last] using inE 1
    | cast i =>
      induction i using Fin.lastCases with
      | last => simpa only [outer,pair,Fin.lastCases_castSucc,Fin.lastCases_last] using inE 0
      | cast i => simpa only [outer,pair,Fin.lastCases_castSucc] using W.outer_mem 0
  have zero : cycleStep pred 0=pred := by
    apply Fin.ext
    change (pred.val+0)%P.length=pred.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt pred.isLt]
  have outer0 : outer 0=W.outer 0 := rfl
  have outer1 : outer 1=fresh 0 := rfl
  have outer2 : outer 2=fresh 1 := rfl
  let extended := two_anchor_window (m:=m) (by omega) B P.cycle P.E outer outerDistinct outerIn pred 2
    (Or.inr rfl) (by omega)
    (by simpa only [zero,outer0] using oldBlue)
    (by simpa only [zero,outer1] using B.symmetric (firstBlue 0))
    (by simpa only [turnTwo,outer1] using secondBlue 0)
    (by simpa only [turnTwo,outer2] using B.symmetric (secondBlue 1))
  have impossible := P.maximum extended
  change 2≤W.anchors at impossible
  omega



private theorem part4_predecessor_used {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (slack : P.window.anchors+1<m) (room : P.window.lastOffset+6≤P.length)
    (fresh : Fin 2 → Fin N) (distinct : Function.Injective fresh) (inE : ∀ i,fresh i∈P.E)
    (avoid : ∀ i k,fresh i≠P.path.vertex k)
    (contacts : ∀ i,(if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
      (if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (back : (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) :
    ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)) := by
  by_cases one : P.window.anchors=1
  · exact False.elim (part4_single_anchor_impossible P covers one slack room fresh distinct inE avoid contacts back)
  apply Classical.byContradiction
  intro unused
  let B := if P.red_first then H else G
  let W := P.window
  have two : 2≤W.anchors := by have := W.positive;have oneW : ¬W.anchors=1 := one;omega
  have slackW : W.anchors+1<m := slack
  have roomW : W.lastOffset+6≤P.length := room
  let S := W.takePrefix (W.anchors-1) (by omega) (by omega)
  have sizeS : S.anchors=W.anchors-1 := rfl
  let pred := cycleStep (cycleStep W.base W.lastOffset) (P.length-1)
  have offsetEq : S.lastOffset=W.offset ⟨W.anchors-2,by omega⟩ := by
    apply congrArg W.offset
    apply Fin.ext
    change (W.anchors-1)-1=W.anchors-2
    omega
  have lastIndex : (⟨W.anchors-2+1,by omega⟩ : Fin W.anchors)=W.lastIndex :=
    Fin.ext (show W.anchors-2+1=W.anchors-1 by omega)
  have steps := W.step ⟨W.anchors-2,by omega⟩
  rw [lastIndex] at steps
  change W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+1 ∨
    W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+2 at steps
  rw [←offsetEq] at steps
  have previousOnPath : ∃ k,P.path.vertex k=P.cycle (cycleStep W.base S.lastOffset) := by
    let k : Fin (2*W.anchors+1) := ⟨2*(W.anchors-2)+1,by omega⟩
    refine ⟨k,?_⟩
    rw [P.path_order]
    split
    · rename_i even
      change (2*(W.anchors-2)+1)%2=0 at even
      omega
    · rw [offsetEq]
      apply congrArg P.cycle
      apply congrArg (cycleStep W.base)
      apply congrArg W.offset
      apply Fin.ext
      change (2*(W.anchors-2)+1)/2=W.anchors-2
      omega
  have finalTwo : W.lastOffset=S.lastOffset+2 := by
    rcases steps with oneStep | twoStep
    · have atPrevious : pred=cycleStep W.base S.lastOffset := by
        change cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base S.lastOffset
        rw [cycleStep_add,show W.lastOffset+(P.length-1)=S.lastOffset+P.length by omega,
          ←cycleStep_add,cycleStep_period]
      obtain ⟨k,equal⟩ := previousOnPath
      exact False.elim (unused ⟨k,equal.trans (congrArg P.cycle atPrevious.symm)⟩)
    · exact twoStep
  have endEq : S.outer (Fin.last S.anchors)=W.outer W.lastIndex.castSucc := by
    apply congrArg W.outer
    apply Fin.ext
    change W.anchors-1=W.anchors-1
    rfl
  have predEq : cycleStep S.base (S.lastOffset+1)=pred := by
    change cycleStep W.base (S.lastOffset+1)=cycleStep (cycleStep W.base W.lastOffset) (P.length-1)
    symm
    calc
      cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base (W.lastOffset+(P.length-1)) := cycleStep_add _ _ _
      _=cycleStep W.base ((S.lastOffset+1)+P.length) := congrArg (cycleStep W.base) (by omega)
      _=cycleStep (cycleStep W.base (S.lastOffset+1)) P.length := (cycleStep_add _ _ _).symm
      _=cycleStep W.base (S.lastOffset+1) := cycleStep_period _
  have predNext : cycleStep pred 1=cycleStep W.base W.lastOffset := by
    rw [cycleStep_add,show P.length-1+1=P.length by omega,cycleStep_period]
  have predBlue : ∀ i,B.Adj (fresh i) (P.cycle pred) := by
    intro i
    apply part4_blue_before P covers (fresh i) (inE i) pred
    rw [predNext]
    exact (contacts i).1
  have afterBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro i
    apply part4_blue_before P covers (fresh i) (inE i) _
    simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using (contacts i).2
  have oldAvoid : ∀ i j,fresh i≠S.outer j := by
    intro i j
    have bound : j.val<S.anchors+1 := j.isLt
    change j.val<W.anchors-1+1 at bound
    have targetBound : j.val<W.anchors+1 := by omega
    exact part4_avoids_outer P (fresh i) (avoid i) ⟨j.val,targetBound⟩
  have slackS : S.anchors+1<m := by change W.anchors-1+1<m;omega
  have roomS : S.lastOffset+1+4≤P.length := by omega
  have leftS : B.Adj (S.outer (Fin.last S.anchors)) (P.cycle (cycleStep S.base (S.lastOffset+1))) := by
    rw [endEq,predEq]
    exact back
  have rightS : B.Adj (P.cycle (cycleStep S.base (S.lastOffset+1))) (fresh 0) := by
    rw [predEq]
    exact B.symmetric (predBlue 0)
  let F := S.append slackS 1 (Or.inl rfl) roomS (fresh 0) (inE 0) (oldAvoid 0) leftS rightS
  have lastF : F.lastOffset=S.lastOffset+1 := S.append_last_offset slackS 1 (Or.inl rfl) roomS
    (fresh 0) (inE 0) (oldAvoid 0) leftS rightS
  have fresh1 : ∀ i,fresh 1≠F.outer i := S.append_avoids slackS 1 (Or.inl rfl) roomS
    (fresh 0) (inE 0) (oldAvoid 0) leftS rightS (fresh 1) (oldAvoid 1)
    (fun equal => (by decide : (1 : Fin 2)≠0) (distinct equal))
  have indexF : cycleStep F.base (F.lastOffset+2)=cycleStep W.base (W.lastOffset+1) := by
    apply congrArg (cycleStep W.base)
    rw [lastF]
    omega
  have endF : F.outer (Fin.last F.anchors)=fresh 0 := by
    change Fin.lastCases (fresh 0) S.outer (Fin.last (S.anchors+1))=fresh 0
    rw [Fin.lastCases_last]
  have slackF : F.anchors+1<m := by change W.anchors-1+1+1<m;omega
  have roomF : F.lastOffset+2+4≤P.length := by rw [lastF];omega
  have leftF : B.Adj (F.outer (Fin.last F.anchors)) (P.cycle (cycleStep F.base (F.lastOffset+2))) := by
    rw [endF,indexF]
    exact afterBlue 0
  have rightF : B.Adj (P.cycle (cycleStep F.base (F.lastOffset+2))) (fresh 1) := by
    rw [indexF]
    exact B.symmetric (afterBlue 1)
  let grown := F.append slackF 2 (Or.inr rfl) roomF (fresh 1) (inE 1) fresh1 leftF rightF
  have impossible := P.maximum grown
  change W.anchors-1+1+1≤W.anchors at impossible
  omega



private theorem part4_last_step_one_of_predecessor {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (two : 2≤P.window.anchors) (room : P.window.lastOffset+6≤P.length)
    (used : ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1))) :
    P.window.offset ⟨P.window.anchors-2,by omega⟩+1=P.window.lastOffset := by
  let W := P.window
  have twoW : 2≤W.anchors := two
  change W.offset ⟨W.anchors-2,by omega⟩+1=W.lastOffset
  have roomW : W.lastOffset+6≤P.length := room
  have lastIndex : (⟨W.anchors-2+1,by omega⟩ : Fin W.anchors)=W.lastIndex :=
    Fin.ext (show W.anchors-2+1=W.anchors-1 by omega)
  have steps := W.step ⟨W.anchors-2,by omega⟩
  rw [lastIndex] at steps
  change W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+1 ∨
    W.lastOffset=W.offset ⟨W.anchors-2,by omega⟩+2 at steps
  have positive : 1≤W.lastOffset := by rcases steps with first | second <;> omega
  have predEq : cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base (W.lastOffset-1) := by
    calc
      cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base (W.lastOffset+(P.length-1)) := cycleStep_add _ _ _
      _=cycleStep W.base ((W.lastOffset-1)+P.length) := congrArg (cycleStep W.base) (by omega)
      _=cycleStep (cycleStep W.base (W.lastOffset-1)) P.length := (cycleStep_add _ _ _).symm
      _=cycleStep W.base (W.lastOffset-1) := cycleStep_period _
  obtain ⟨k,onPath⟩ := used
  rw [P.path_order] at onPath
  split at onPath
  · exact False.elim (P.outside _ (W.outer_mem _) _ onPath)
  · have kBound : k.val<2*W.anchors+1 := k.isLt
    let i : Fin W.anchors := ⟨k.val/2,by omega⟩
    have same : P.cycle (cycleStep W.base (W.offset i))=P.cycle (cycleStep W.base (W.lastOffset-1)) := by
      exact onPath.trans (congrArg P.cycle predEq)
    have span := W.span i
    have rotations := cycleRotation_injective W.base
      (show cycleStep W.base (⟨W.offset i,by omega⟩ : Fin P.length).val=
        cycleStep W.base (⟨W.lastOffset-1,by omega⟩ : Fin P.length).val from P.cycle_injective same)
    have coordinates := congrArg (fun j : Fin P.length => j.val) rotations
    change W.offset i=W.lastOffset-1 at coordinates
    have notLast : i.val≠W.anchors-1 := by
      intro equal
      have index : i=W.lastIndex := Fin.ext equal
      have value : W.offset i=W.lastOffset := congrArg W.offset index
      omega
    have before : i.val≤W.anchors-2 := by have := i.isLt;omega
    have previous : i.val=W.anchors-2 := by
      by_cases less : i.val<W.anchors-2
      · have strict := W.strict i ⟨W.anchors-2,by omega⟩ less
        rcases steps with first | second <;> omega
      · omega
    have index : i=(⟨W.anchors-2,by omega⟩ : Fin W.anchors) := Fin.ext previous
    rw [index] at coordinates
    omega



private theorem part4_blue_after {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin P.length)
    (contact : (if P.red_first then G else H).Adj w (P.cycle i)) :
    (if P.red_first then H else G).Adj w (P.cycle (cycleStep i 1)) := by
  let R := if P.red_first then G else H
  rcases part4_orient_cover P covers w (P.cycle (cycleStep i 1)) (P.outside w inside _) with red | blue
  · let first := Graph.SimplePath.one (R.symmetric contact)
    have fresh : ∀ j,first.vertex j≠P.cycle (cycleStep i 1) := by
      intro j equal
      change (if j.val=0 then P.cycle i else w)=P.cycle (cycleStep i 1) at equal
      split at equal
      · exact Erdos556.next_ne (by have := P.four;omega) i (P.cycle_injective equal)
      · exact P.outside w inside _ equal
    let path := first.snoc (P.cycle (cycleStep i 1)) fresh red
    have interior : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠P.cycle t := by
      intro j positive before t
      have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
      rw [location]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,first,Graph.SimplePath.one,
        ite_eq_right (show ¬(1 : Nat)=0 by decide)] using P.outside w inside t
    have impossible := R.longestCycle_ear_bound P.cycle P.cycle_injective P.red_rim (part4_red_max P)
      i 1 (by omega) (by have := P.four;omega) (by omega) path interior
    omega
  · exact blue



private theorem part4_span_extension_impossible {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (two : 2≤P.window.anchors) (slack : P.window.anchors+1<m)
    (room : P.window.lastOffset+7≤P.length)
    (lastStep : P.window.offset ⟨P.window.anchors-2,by omega⟩+1=P.window.lastOffset)
    (fresh : Fin 2 → Fin N) (distinct : Function.Injective fresh) (inE : ∀ i,fresh i∈P.E)
    (avoid : ∀ i k,fresh i≠P.path.vertex k)
    (contacts : ∀ i,(if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
      (if P.red_first then G else H).Adj (fresh i)
        (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (forward : (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) 3))) : False := by
  let B := if P.red_first then H else G
  let W := P.window
  have twoW : 2≤W.anchors := two
  have slackW : W.anchors+1<m := slack
  have roomW : W.lastOffset+7≤P.length := room
  let S := W.takePrefix (W.anchors-1) (by omega) (by omega)
  have sizeS : S.anchors=W.anchors-1 := rfl
  have offsetEq : S.lastOffset=W.offset ⟨W.anchors-2,by omega⟩ := by
    apply congrArg W.offset
    apply Fin.ext
    change (W.anchors-1)-1=W.anchors-2
    omega
  have stepS : S.lastOffset+1=W.lastOffset := by rw [offsetEq];exact lastStep
  have endEq : S.outer (Fin.last S.anchors)=W.outer W.lastIndex.castSucc := by
    apply congrArg W.outer
    apply Fin.ext
    rfl
  have oldAvoid : ∀ i j,fresh i≠S.outer j := by
    intro i j
    have bound : j.val<W.anchors-1+1 := j.isLt
    have targetBound : j.val<W.anchors+1 := by omega
    exact part4_avoids_outer P (fresh i) (avoid i) ⟨j.val,targetBound⟩
  have beforeBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep S.base S.lastOffset)) := by
    intro i
    apply part4_blue_before P covers (fresh i) (inE i) _
    rw [cycleStep_add,stepS]
    exact (contacts i).1
  have middleBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro i
    apply part4_blue_before P covers (fresh i) (inE i) _
    simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using (contacts i).2
  have afterBlue : ∀ i,B.Adj (fresh i) (P.cycle (cycleStep W.base (W.lastOffset+3))) := by
    intro i
    have edge := part4_blue_after P covers (fresh i) (inE i) _ (contacts i).2
    simpa only [cycleStep_add,show W.lastOffset+2+1=W.lastOffset+3 by omega] using edge
  have replaceEdge : B.Adj (P.cycle (cycleStep S.base S.lastOffset)) (fresh 0) := B.symmetric (beforeBlue 0)
  let T := S.replaceLast (fresh 0) (inE 0) (oldAvoid 0) replaceEdge
  have lastT : T.lastOffset=S.lastOffset := rfl
  have endT : T.outer (Fin.last T.anchors)=fresh 0 := by
    change Fin.lastCases (fresh 0) (fun k : Fin S.anchors => S.outer k.castSucc) (Fin.last S.anchors)=fresh 0
    rw [Fin.lastCases_last]
  have nextFresh : ∀ i,fresh 1≠T.outer i := S.replaceLast_avoids (fresh 0) (inE 0) (oldAvoid 0)
    replaceEdge (fresh 1) (oldAvoid 1)
    (fun equal => (by decide : (1 : Fin 2)≠0) (distinct equal))
  have slackT : T.anchors+1<m := by change W.anchors-1+1<m;omega
  have roomT : T.lastOffset+2+4≤P.length := by rw [lastT];omega
  have indexT : cycleStep T.base (T.lastOffset+2)=cycleStep W.base (W.lastOffset+1) := by
    apply congrArg (cycleStep W.base)
    rw [lastT]
    omega
  have leftT : B.Adj (T.outer (Fin.last T.anchors)) (P.cycle (cycleStep T.base (T.lastOffset+2))) := by
    rw [endT,indexT]
    exact middleBlue 0
  have rightT : B.Adj (P.cycle (cycleStep T.base (T.lastOffset+2))) (fresh 1) := by
    rw [indexT]
    exact B.symmetric (middleBlue 1)
  let F := T.append slackT 2 (Or.inr rfl) roomT (fresh 1) (inE 1) nextFresh leftT rightT
  have lastF : F.lastOffset=T.lastOffset+2 := T.append_last_offset slackT 2 (Or.inr rfl) roomT
    (fresh 1) (inE 1) nextFresh leftT rightT
  have oldEndFree : ∀ i,S.outer (Fin.last S.anchors)≠T.outer i :=
    S.replaceLast_frees_old_end (fresh 0) (inE 0) (oldAvoid 0) replaceEdge
  have oldEndFresh : ∀ i,S.outer (Fin.last S.anchors)≠F.outer i :=
    T.append_avoids slackT 2 (Or.inr rfl) roomT (fresh 1) (inE 1) nextFresh leftT rightT
      (S.outer (Fin.last S.anchors)) oldEndFree (Ne.symm (oldAvoid 1 _))
  have endF : F.outer (Fin.last F.anchors)=fresh 1 := by
    change Fin.lastCases (fresh 1) T.outer (Fin.last (T.anchors+1))=fresh 1
    rw [Fin.lastCases_last]
  have indexF : cycleStep F.base (F.lastOffset+2)=cycleStep W.base (W.lastOffset+3) := by
    apply congrArg (cycleStep W.base)
    rw [lastF,lastT]
    omega
  have slackF : F.anchors+1<m := by change W.anchors-1+1+1<m;omega
  have roomF : F.lastOffset+2+4≤P.length := by rw [lastF,lastT];omega
  have leftF : B.Adj (F.outer (Fin.last F.anchors)) (P.cycle (cycleStep F.base (F.lastOffset+2))) := by
    rw [endF,indexF]
    exact afterBlue 1
  have rightF : B.Adj (P.cycle (cycleStep F.base (F.lastOffset+2))) (S.outer (Fin.last S.anchors)) := by
    rw [indexF,endEq]
    simpa only [cycleStep_add] using B.symmetric forward
  let grown := F.append slackF 2 (Or.inr rfl) roomF (S.outer (Fin.last S.anchors)) (S.outer_mem _)
    oldEndFresh leftF rightF
  have impossible := P.maximum grown
  change W.anchors-1+1+1≤W.anchors at impossible
  omega



theorem recruit_window_span {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      P.window.lastOffset+4≤P.length ∧ P.window.lastOffset+2≤2*P.window.anchors ∧
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
      (P.length=P.window.lastOffset+6 →
        ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) := by
  obtain ⟨P,forced⟩ := recruit_two_endpoint_contacts six G H given covers
  have bounds := P.window.last_offset_bounds P.four
  refine ⟨P,bounds.1,bounds.2,?_⟩
  intro slack
  by_cases room : P.window.lastOffset+6≤P.length
  · obtain ⟨fresh,distinct,inE,avoid,contacts,ends⟩ := forced slack room
    have back := (ends _ (Or.inl rfl)).2 1 (Or.inl rfl)
    have used := part4_predecessor_used P covers slack room fresh distinct inE avoid contacts back.2
    have two : 2≤P.window.anchors := by
      have positive := P.window.positive
      by_cases one : P.window.anchors=1
      · exact False.elim (part4_single_anchor_impossible P covers one slack room fresh distinct inE avoid contacts back.2)
      · omega
    have lastStep := part4_last_step_one_of_predecessor P two room used
    have bound : P.length≤P.window.lastOffset+6 := by
      apply Classical.byContradiction
      intro longer
      exact part4_span_extension_impossible P covers two slack (by omega) lastStep fresh distinct inE avoid contacts back.1
    exact ⟨bound,fun _ => used⟩
  · refine ⟨by omega,?_⟩
    intro equal
    exact False.elim (room (by omega))



/- Source AlternatingWindowClosure.lean -/
open RamseyC9 ExteriorBlockReduction

def Prepared.tailPosition {N m : Nat} {G H : Graph N} (P : Prepared G H m) (j : Fin 4) : Fin P.length :=
  cycleStep P.window.base (P.window.lastOffset+1+j.val)



def Prepared.commonTail {N m : Nat} {G H : Graph N} (P : Prepared G H m) (u v : Fin N) (j : Fin 4) : Prop :=
  (if P.red_first then H else G).Adj u (P.cycle (P.tailPosition j)) ∧
    (if P.red_first then H else G).Adj v (P.cycle (P.tailPosition j))



private theorem part5_offset_le_last {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (i : Fin W.anchors) : W.offset i≤W.lastOffset := by
  by_cases before : i.val<W.anchors-1
  · exact Nat.le_of_lt (W.strict i W.lastIndex before)
  · have index : i=W.lastIndex := Fin.ext (show i.val=W.anchors-1 by have := i.isLt;omega)
    rw [index]
    exact Nat.le_refl _



private theorem part5_tail_position_injective {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (room : P.window.lastOffset+5≤P.length) : Function.Injective P.tailPosition := by
  intro i j equal
  have iSmall : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  have jSmall : P.window.lastOffset+1+j.val<P.length := by have := j.isLt;omega
  have indices := cycleRotation_injective P.window.base
    (show cycleStep P.window.base (⟨P.window.lastOffset+1+i.val,iSmall⟩ : Fin P.length).val=
      cycleStep P.window.base (⟨P.window.lastOffset+1+j.val,jSmall⟩ : Fin P.length).val from equal)
  have values := congrArg (fun k : Fin P.length => k.val) indices
  change P.window.lastOffset+1+i.val=P.window.lastOffset+1+j.val at values
  exact Fin.ext (by omega)



private theorem part5_tail_outside_path {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (room : P.window.lastOffset+5≤P.length) (j : Fin 4) :
    ∀ k,P.cycle (P.tailPosition j)≠P.path.vertex k := by
  intro k equal
  rw [P.path_order] at equal
  split at equal
  · exact P.outside _ (P.window.outer_mem _) _ equal.symm
  · let i : Fin P.window.anchors := ⟨k.val/2,by have := k.isLt;omega⟩
    have cap := part5_offset_le_last P.window i
    have jSmall : P.window.lastOffset+1+j.val<P.length := by have := j.isLt;omega
    have span := P.window.span i
    have indices := cycleRotation_injective P.window.base
      (show cycleStep P.window.base (⟨P.window.lastOffset+1+j.val,jSmall⟩ : Fin P.length).val=
        cycleStep P.window.base (⟨P.window.offset i,by omega⟩ : Fin P.length).val from P.cycle_injective equal)
    have values := congrArg (fun t : Fin P.length => t.val) indices
    change P.window.lastOffset+1+j.val=P.window.offset i at values
    omega



private theorem part5_orient_cover {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]



private theorem part5_red_max {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first



private theorem part5_recruit_common_tail {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v) :
    ∃ j : Fin 4,P.commonTail u v j := by
  have common := MaximalCycleWindows.four_consecutive_have_common_complement_neighbour P.four
    (if P.red_first then G else H) (if P.red_first then H else G) (part5_orient_cover P covers)
    P.cycle P.cycle_injective P.red_rim (part5_red_max P) u v
    (fun i => Ne.symm (P.outside u uIn i)) (fun i => Ne.symm (P.outside v vIn i)) different
    (cycleStep P.window.base (P.window.lastOffset+1))
  obtain ⟨j,edges⟩ := common
  exact ⟨j,by simpa only [Prepared.commonTail,Prepared.tailPosition,cycleStep_add] using edges⟩



private theorem part5_close_at_distinct_tail_positions {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (i j : Fin 4) (different : i≠j)
    (first : P.commonTail u (P.window.outer 0) i)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  apply SimplePathClosure.close_through_three_clean_vertices B P.path
    (by have := P.window.positive;omega) (P.cycle (P.tailPosition j)) u (P.cycle (P.tailPosition i))
    (part5_tail_outside_path P room j) avoid (part5_tail_outside_path P room i)
  · exact Ne.symm (P.outside u inside _)
  · intro equal
    exact different ((part5_tail_position_injective P room (P.cycle_injective equal)).symm)
  · exact P.outside u inside _
  · exact last.2
  · exact B.symmetric last.1
  · exact first.1
  · exact B.symmetric first.2



theorem recruit_closure_or_singleton_collision {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ∃ u∈P.E,(∀ k,u≠P.path.vertex k) ∧
        (ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
          ∃ z : Fin 4,P.commonTail u (P.window.outer 0) z ∧
            P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z ∧
            ∀ j : Fin 4,P.commonTail u (P.window.outer 0) j ∨
              P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j → j=z)) := by
  obtain ⟨P,_,_,span⟩ := recruit_window_span six G H given covers
  refine ⟨P,span,?_⟩
  intro room
  obtain ⟨fresh,_,inE,_,avoid⟩ := P.reserves 1 (by have := P.stock;have := P.window.bounded;omega)
  let u := fresh 0
  have uIn : u∈P.E := inE 0
  have uAvoid : ∀ k,u≠P.path.vertex k := avoid 0
  have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using uAvoid ⟨0,by omega⟩
  have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using uAvoid (Fin.last (2*P.window.anchors))
  obtain ⟨i,first⟩ := part5_recruit_common_tail P covers u _ uIn (P.window.outer_mem 0) notFirst
  obtain ⟨j,last⟩ := part5_recruit_common_tail P covers u _ uIn (P.window.outer_mem _) notLast
  refine ⟨u,uIn,uAvoid,?_⟩
  by_cases closed : ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)
  · exact Or.inl closed
  · have pairs : ∀ a b : Fin 4,P.commonTail u (P.window.outer 0) a →
        P.commonTail u (P.window.outer (Fin.last P.window.anchors)) b → a=b := by
      intro a b left right
      apply Classical.byContradiction
      intro different
      exact closed (part5_close_at_distinct_tail_positions P room u uIn uAvoid a b different left right)
    have same := pairs i j first last
    refine Or.inr ⟨i,first,?_,?_⟩
    · exact same ▸ last
    · intro k either
      rcases either with left | right
      · exact (pairs k j left last).trans same.symm
      · exact (pairs i k first right).symm



/- Source AlternatingPathFrames.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.cycle_position_outside_path {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (r : Nat) (after : P.window.lastOffset<r) (small : r<P.length) :
    ∀ k,P.cycle (cycleStep P.window.base r)≠P.path.vertex k := by
  intro k equal
  rw [P.path_order] at equal
  split at equal
  · exact P.outside _ (P.window.outer_mem _) _ equal.symm
  · let i : Fin P.window.anchors := ⟨k.val/2,by have := k.isLt;omega⟩
    have cap := P.window.offset_before_last i
    have span := P.window.span i
    have four := P.four
    have indices := cycleRotation_injective P.window.base
      (show cycleStep P.window.base (⟨r,small⟩ : Fin P.length).val=
        cycleStep P.window.base (⟨P.window.offset i,by omega⟩ : Fin P.length).val from P.cycle_injective equal)
    have values := congrArg (fun j : Fin P.length => j.val) indices
    change r=P.window.offset i at values
    omega



theorem Prepared.cycle_positions_ne {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (r s : Nat) (rSmall : r<P.length) (sSmall : s<P.length) (different : r≠s) :
    P.cycle (cycleStep P.window.base r)≠P.cycle (cycleStep P.window.base s) := by
  intro equal
  have indices := cycleRotation_injective P.window.base
    (show cycleStep P.window.base (⟨r,rSmall⟩ : Fin P.length).val=
      cycleStep P.window.base (⟨s,sSmall⟩ : Fin P.length).val from P.cycle_injective equal)
  exact different (congrArg (fun i : Fin P.length => i.val) indices)



theorem Prepared.path_last_interior {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    P.path.vertex ⟨2*P.window.anchors-1,by have := P.window.positive;omega⟩=
      P.cycle (cycleStep P.window.base P.window.lastOffset) := by
  have positive := P.window.positive
  rw [P.path_order]
  split
  · rename_i even
    change (2*P.window.anchors-1)%2=0 at even
    omega
  · apply congrArg P.cycle
    apply congrArg (cycleStep P.window.base)
    apply congrArg P.window.offset
    apply Fin.ext
    change (2*P.window.anchors-1)/2=P.window.anchors-1
    omega



theorem Prepared.path_first_interior {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    P.path.vertex ⟨1,by have := P.window.positive;omega⟩=P.cycle P.window.base := by
  have positive := P.window.positive
  rw [P.path_order]
  split
  · rename_i even
    change (1 : Nat)%2=0 at even
    omega
  · have zeroOffset : P.window.offset ⟨(1 : Nat)/2,by omega⟩=0 := by
      simp only [show (1 : Nat)/2=0 by decide]
      exact P.window.first_zero
    change P.cycle (cycleStep P.window.base (P.window.offset ⟨(1 : Nat)/2,by omega⟩))=P.cycle P.window.base
    rw [zeroOffset]
    apply congrArg P.cycle
    apply Fin.ext
    change (P.window.base.val+0)%P.length=P.window.base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt P.window.base.isLt]



noncomputable def Prepared.withoutLastOuter {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).SimplePath (2*P.window.anchors-1)
      (P.window.outer 0) (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  have positive := P.window.positive
  let finish : Fin (2*P.window.anchors+1) := ⟨2*P.window.anchors-1,by omega⟩
  exact (P.path.segment ⟨0,by omega⟩ finish (by change (0 : Nat)≤2*P.window.anchors-1;omega)).reframe
    P.path.first P.path_last_interior



theorem Prepared.withoutLast_vertex {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (i : Fin (2*P.window.anchors-1+1)) :
    P.withoutLastOuter.vertex i=P.path.vertex ⟨i.val,by have := i.isLt;have := P.window.positive;omega⟩ := by
  change P.path.vertex ⟨0+i.val,by omega⟩=P.path.vertex ⟨i.val,by have := i.isLt;have := P.window.positive;omega⟩
  apply congrArg P.path.vertex
  exact Fin.ext (Nat.zero_add _)



theorem Prepared.withoutLast_old_end_fresh {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ∀ i,P.window.outer (Fin.last P.window.anchors)≠P.withoutLastOuter.vertex i := by
  intro i equal
  rw [P.withoutLast_vertex] at equal
  have same := P.path.injective (P.path.last.trans equal)
  have values := congrArg (fun j : Fin (2*P.window.anchors+1) => j.val) same
  change 2*P.window.anchors=i.val at values
  have bound := i.isLt
  have positive := P.window.positive
  omega



noncomputable def Prepared.withoutFirstOuter {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).SimplePath (2*P.window.anchors-1)
      (P.cycle P.window.base) (P.window.outer (Fin.last P.window.anchors)) := by
  have positive := P.window.positive
  exact (P.path.segment ⟨1,by omega⟩ (Fin.last (2*P.window.anchors))
    (by change (1 : Nat)≤2*P.window.anchors;omega)).reframe
    P.path_first_interior P.path.last



theorem Prepared.withoutFirst_vertex {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (i : Fin (2*P.window.anchors-1+1)) :
    P.withoutFirstOuter.vertex i=P.path.vertex ⟨1+i.val,by have := i.isLt;have := P.window.positive;omega⟩ := rfl



theorem Prepared.withoutFirst_old_start_fresh {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ∀ i,P.window.outer 0≠P.withoutFirstOuter.vertex i := by
  intro i equal
  rw [P.withoutFirst_vertex] at equal
  have same := P.path.injective (P.path.first.trans equal)
  have values := congrArg (fun j : Fin (2*P.window.anchors+1) => j.val) same
  change 0=1+i.val at values
  omega



/- Source AlternatingCollisionEdges.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.blue_edge_of_singleton_common_tail {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v) (z : Fin 4)
    (unique : ∀ i : Fin 4,P.commonTail u v i → i=z) :
    (if P.red_first then H else G).Adj u v := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  have cover : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y := by
    intro x y apart
    rcases covers x y apart with first | second
    · cases flag : P.red_first <;> simp [R,B,flag,first]
    · cases flag : P.red_first <;> simp [R,B,flag,second]
  have maximal : ¬R.HasCycleAtLeast (P.length+1) := by
    cases flag : P.red_first
    · simpa [R,flag] using P.max_second
    · simpa [R,flag] using P.max_first
  rcases cover u v different with red | blue
  · let start : Nat := if z.val<2 then 2 else 0
    have startSmall : start≤2 := by unfold start;split <;> omega
    have away : ∀ i : Fin 2,start+i.val≠z.val := by
      intro i
      have bound := i.isLt
      have zBound := z.isLt
      unfold start
      split <;> omega
    obtain ⟨i,edges⟩ := MaximalCycleClosingWindows.common_two_from_red_exterior_edge P.four R B cover
      P.cycle P.cycle_injective P.red_rim maximal (cycleStep P.window.base (P.window.lastOffset+1+start))
      u v (P.outside u uIn) (P.outside v vIn) different red
    let j : Fin 4 := ⟨start+i.val,by have := i.isLt;omega⟩
    have contact : P.commonTail u v j := by
      simpa only [Prepared.commonTail,Prepared.tailPosition,j,cycleStep_add,Nat.add_assoc] using edges
    have same := congrArg (fun k : Fin 4 => k.val) (unique j contact)
    exact False.elim (away i same)
  · exact blue



theorem recruit_closure_or_blue_reserve_edges_collision {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ∃ u∈P.E,(∀ k,u≠P.path.vertex k) ∧
        (ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
          (if P.red_first then H else G).Adj u (P.window.outer 0) ∧
          (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)) ∧
          ∃ z : Fin 4,P.commonTail u (P.window.outer 0) z ∧
            P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z ∧
            ∀ j : Fin 4,P.commonTail u (P.window.outer 0) j ∨
              P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j → j=z)) := by
  obtain ⟨P,span,closing⟩ := recruit_closure_or_singleton_collision six G H given covers
  refine ⟨P,span,?_⟩
  intro room
  obtain ⟨u,inE,avoid,either⟩ := closing room
  refine ⟨u,inE,avoid,?_⟩
  rcases either with cycle | ⟨z,first,last,unique⟩
  · exact Or.inl cycle
  · have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
    have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
      simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
    have firstEdge := P.blue_edge_of_singleton_common_tail covers u _ inE (P.window.outer_mem 0) notFirst z
      (fun i common => unique i (Or.inl common))
    have lastEdge := P.blue_edge_of_singleton_common_tail covers u _ inE (P.window.outer_mem _) notLast z
      (fun i common => unique i (Or.inr common))
    exact Or.inr ⟨firstEdge,lastEdge,z,first,last,unique⟩



/- Source ClosureContactFidelity.lean -/
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles

noncomputable def Prepared.blueContact {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (i : Fin 4) : Bool := by
  classical
  exact decide ((if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)))



noncomputable def Prepared.contactCode {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) : Nat :=
  encode (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2) (P.blueContact w 3)



theorem Prepared.blueContact_true {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (i : Fin 4) :
    P.blueContact w i=true ↔ (if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)) := by
  classical
  simp [Prepared.blueContact]



theorem Prepared.blueContact_code {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (i : Fin 4) :
    P.blueContact w i=codeBit (P.contactCode w) i :=
  (bit_eta (P.blueContact w) i).symm.trans (bit_eq_codeBit _ _ _ _ i)



theorem Prepared.cover_red_blue {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]



theorem Prepared.red_cycle_maximum {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first



theorem Prepared.contact_code_blue {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (code : Nat) (equal : P.contactCode w=code)
    (i : Fin 4) (present : codeBit code i=true) :
    (if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)) := by
  apply (P.blueContact_true w i).mp
  rw [P.blueContact_code,equal]
  exact present



theorem Prepared.contact_code_red {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (code : Nat) (equal : P.contactCode w=code)
    (i : Fin 4) (absent : codeBit code i=false) :
    (if P.red_first then G else H).Adj w (P.cycle (P.tailPosition i)) := by
  rcases P.cover_red_blue covers w _ (P.outside w inside _) with red | blue
  · exact red
  · have value := (P.blueContact_true w i).mpr blue
    rw [P.blueContact_code,equal,absent] at value
    contradiction



theorem Prepared.contact_covers_path {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) :
    covers_path (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2) (P.blueContact w 3) := by
  have pair (i : Fin 3) : (P.blueContact w i.castSucc || P.blueContact w i.succ)=true := by
    rcases P.cover_red_blue covers w _ (P.outside w inside (P.tailPosition i.castSucc)) with red | blue
    · have next := MaximalCycleClosingWindows.blue_next_to_red P.four
        (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
        P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum (P.tailPosition i.castSucc) w
        (P.outside w inside) red
      have step : cycleStep (P.tailPosition i.castSucc) 1=P.tailPosition i.succ := by
        unfold Prepared.tailPosition
        rw [cycleStep_add]
        apply congrArg (cycleStep P.window.base)
        change P.window.lastOffset+1+i.val+1=P.window.lastOffset+1+(i.val+1)
        omega
      rw [step] at next
      have present := (P.blueContact_true w i.succ).mpr next
      simp only [present,Bool.or_true]
    · have present := (P.blueContact_true w i.castSucc).mpr blue
      simp only [present,Bool.true_or]
  exact ⟨pair 0,pair 1,pair 2⟩



theorem Prepared.commonTail_iff_bits {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 4) :
    P.commonTail u v i ↔
      (bit (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2) (P.blueContact u 3) i &&
       bit (P.blueContact v 0) (P.blueContact v 1) (P.blueContact v 2) (P.blueContact v 3) i)=true := by
  rw [bit_eta,bit_eta]
  constructor
  · intro edges
    exact Bool.and_eq_true_iff.mpr ⟨(P.blueContact_true u i).mpr edges.1,(P.blueContact_true v i).mpr edges.2⟩
  · intro value
    have edges := Bool.and_eq_true_iff.mp value
    exact ⟨(P.blueContact_true u i).mp edges.1,(P.blueContact_true v i).mp edges.2⟩



def Prepared.CollisionProfile {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u : Fin N) (z : Fin 4) : Prop :=
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=1) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=14 ∧ z.val=1) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=11 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=11 ∧ z.val=3) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=14 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=1) ∨
    (P.contactCode u=5 ∧ P.contactCode (P.window.outer 0)=14 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=14 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=11 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=11 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=11 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=11 ∧ z.val=2) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=13 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=1) ∨
    (P.contactCode u=6 ∧ P.contactCode (P.window.outer 0)=13 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=1) ∨
    (P.contactCode u=7 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=7 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=7 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=7 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=7 ∧ z.val=2) ∨
    (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=13 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=0) ∨
    (P.contactCode u=11 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=3) ∨
    (P.contactCode u=11 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=2) ∨
    (P.contactCode u=13 ∧ P.contactCode (P.window.outer 0)=6 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=6 ∧ z.val=1) ∨
    (P.contactCode u=13 ∧ P.contactCode (P.window.outer 0)=10 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=10 ∧ z.val=0) ∨
    (P.contactCode u=14 ∧ P.contactCode (P.window.outer 0)=5 ∧ P.contactCode (P.window.outer (Fin.last P.window.anchors))=5 ∧ z.val=1)



theorem Prepared.singleton_contact_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z) :
    P.CollisionProfile u z := by
  apply singleton_profiles_exhaustive
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2) (P.blueContact u 3)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1)
    (P.blueContact (P.window.outer 0) 2) (P.blueContact (P.window.outer 0) 3)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 3) z
    (P.contact_covers_path covers u inside)
    (P.contact_covers_path covers _ (P.window.outer_mem 0))
    (P.contact_covers_path covers _ (P.window.outer_mem _))
    ((P.commonTail_iff_bits _ _ _).mp first) ((P.commonTail_iff_bits _ _ _).mp last)
  intro i either
  apply unique i
  rcases either with left | right
  · exact Or.inl ((P.commonTail_iff_bits _ _ _).mpr left)
  · exact Or.inr ((P.commonTail_iff_bits _ _ _).mpr right)



theorem recruit_closure_or_faithful_profile {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ∃ u∈P.E,(∀ k,u≠P.path.vertex k) ∧
        (ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
          (if P.red_first then H else G).Adj u (P.window.outer 0) ∧
          (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)) ∧
          ∃ z : Fin 4,P.commonTail u (P.window.outer 0) z ∧
            P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z ∧
            (∀ j : Fin 4,P.commonTail u (P.window.outer 0) j ∨
              P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j → j=z) ∧
            P.CollisionProfile u z)) := by
  obtain ⟨P,span,closing⟩ := recruit_closure_or_blue_reserve_edges_collision six G H given covers
  refine ⟨P,span,?_⟩
  intro room
  obtain ⟨u,inside,avoid,either⟩ := closing room
  refine ⟨u,inside,avoid,?_⟩
  rcases either with cycle | ⟨firstEdge,lastEdge,z,first,last,unique⟩
  · exact Or.inl cycle
  · exact Or.inr ⟨firstEdge,lastEdge,z,first,last,unique,
      P.singleton_contact_profiles covers u inside z first last unique⟩



/- Source ClosureProfileConsequences.lean -/
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles

private theorem part9_secondary_common_bits :
    ∀ (u0 u1 u2 u3 a0 a1 a2 a3 b0 b1 b2 b3 : Bool) (z : Fin 4),
      covers_path u0 u1 u2 u3 → covers_path a0 a1 a2 a3 → covers_path b0 b1 b2 b3 →
      (bit u0 u1 u2 u3 z && bit a0 a1 a2 a3 z)=true →
      (bit u0 u1 u2 u3 z && bit b0 b1 b2 b3 z)=true →
      (∀ i : Fin 4,(bit u0 u1 u2 u3 i && bit a0 a1 a2 a3 i)=true ∨
        (bit u0 u1 u2 u3 i && bit b0 b1 b2 b3 i)=true → i=z) →
      ∃ w : Fin 4,w≠z ∧ (bit a0 a1 a2 a3 w && bit b0 b1 b2 b3 w)=true := by
  decide



theorem Prepared.secondary_common_tail {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z) :
    ∃ w : Fin 4,w≠z ∧ P.commonTail (P.window.outer 0) (P.window.outer (Fin.last P.window.anchors)) w := by
  have bits := part9_secondary_common_bits
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2) (P.blueContact u 3)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1)
    (P.blueContact (P.window.outer 0) 2) (P.blueContact (P.window.outer 0) 3)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 3) z
    (P.contact_covers_path covers u inside)
    (P.contact_covers_path covers _ (P.window.outer_mem 0))
    (P.contact_covers_path covers _ (P.window.outer_mem _))
    ((P.commonTail_iff_bits _ _ _).mp first) ((P.commonTail_iff_bits _ _ _).mp last)
    (by
      intro i either
      apply unique i
      rcases either with left | right
      · exact Or.inl ((P.commonTail_iff_bits _ _ _).mpr left)
      · exact Or.inr ((P.commonTail_iff_bits _ _ _).mpr right))
  obtain ⟨w,different,common⟩ := bits
  exact ⟨w,different,(P.commonTail_iff_bits _ _ _).mpr common⟩



theorem Prepared.contact_code_not_blue {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) (code : Nat) (equal : P.contactCode w=code)
    (i : Fin 4) (absent : codeBit code i=false) :
    ¬(if P.red_first then H else G).Adj w (P.cycle (P.tailPosition i)) := by
  intro edge
  have value := (P.blueContact_true w i).mpr edge
  rw [P.blueContact_code,equal,absent] at value
  contradiction



/- Source SingletonClosureCommon.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.close_singleton_when_reserve_blue_last_anchor {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (anchor : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  obtain ⟨w,different,common⟩ := P.secondary_common_tail covers u inside z first last unique
  let B := if P.red_first then H else G
  let xz := P.cycle (P.tailPosition z)
  let xw := P.cycle (P.tailPosition w)
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have zSmall : P.window.lastOffset+1+z.val<P.length := by have := z.isLt;omega
  have wSmall : P.window.lastOffset+1+w.val<P.length := by have := w.isLt;omega
  have zOutside : ∀ k,xz≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) zSmall
  have wOutside : ∀ k,xw≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) wSmall
  have zNeW : xz≠xw := P.cycle_positions_ne _ _ zSmall wSmall (by
    intro equal
    exact different (Fin.ext (show w.val=z.val by omega)))
  have uNeEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have offTrim (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutLastOuter.vertex k := by
    intro k
    rw [P.withoutLast_vertex]
    exact outside _
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) u xz oldEnd xw
    · exact P.outside u inside _
    · exact uNeEnd
    · exact P.outside u inside _
    · exact Ne.symm (P.outside oldEnd (P.window.outer_mem _) _)
    · exact zNeW
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact offTrim u avoid
    · exact offTrim xz zOutside
    · exact P.withoutLast_old_end_fresh
    · exact offTrim xw wOutside
    · exact B.symmetric anchor
    · exact first.1
    · exact B.symmetric last.2
    · exact common.2
    · exact B.symmetric common.1
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual



/- Source SingletonAnchorForcing.lean -/
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles

theorem Prepared.red_at_tail_code {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) (w : Fin N) (inside : w∈P.E)
    (code : Nat) (equal : P.contactCode w=code) (i : Fin 4) (absent : codeBit code i=false) :
    (if P.red_first then G else H).Adj w
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (1+i.val))) := by
  have edge := P.contact_code_red covers w inside code equal i absent
  simpa only [Prepared.tailPosition,cycleStep_add,Nat.add_assoc] using edge



theorem Prepared.blue_anchor_of_missing_first_tail_contact {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (code : Nat) (equal : P.contactCode u=code)
    (absent : codeBit code 0=false) :
    (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  rcases P.cover_red_blue covers u (P.cycle T) (P.outside u inside T) with red | blue
  · have next := MaximalCycleClosingWindows.blue_next_to_red P.four R B (P.cover_red_blue covers)
      P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum T u (P.outside u inside) red
    have actual : B.Adj u (P.cycle (P.tailPosition 0)) := by
      simpa [T,Prepared.tailPosition,cycleStep_add] using next
    exact False.elim (P.contact_code_not_blue u code equal 0 absent actual)
  · exact blue



theorem Prepared.blue_anchor_from_shifted_triple {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (five : 5≤P.length) (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (s : Nat) (sSize : s=1 ∨ s=2)
    (left : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) s)))
    (right : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (s+2))))
    (middle : (if P.red_first then G else H).Adj u
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (s+1)))) :
    (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  let R := if P.red_first then G else H
  let T := cycleStep P.window.base P.window.lastOffset
  have one : 1≤s := by rcases sSize with first | second <;> omega
  have small : s≤2 := by rcases sSize with first | second <;> omega
  have first : R.Adj v (P.cycle (cycleStep (cycleStep T s) 0)) := by
    simpa only [R,T,cycleStep_add,Nat.add_zero] using left
  have second : R.Adj v (P.cycle (cycleStep (cycleStep T s) 2)) := by
    simpa only [R,T,cycleStep_add,Nat.add_assoc] using right
  have contact : R.Adj u (P.cycle (cycleStep (cycleStep T s) 1)) := by
    simpa only [R,T,cycleStep_add,Nat.add_assoc] using middle
  have forbidden := MaximalCycleReplacement.two_contacts_forbid_backward_contacts five R P.cycle P.cycle_injective
    P.red_rim P.red_cycle_maximum (cycleStep T s) v u (P.outside v vIn) (P.outside u uIn)
    different first second contact s sSize
  have turn : cycleStep (cycleStep T s) (P.length-s)=T := by
    rw [cycleStep_add,show s+(P.length-s)=P.length by omega,cycleStep_period]
  rw [turn] at forbidden
  rcases P.cover_red_blue covers u (P.cycle T) (P.outside u uIn T) with red | blue
  · exact False.elim (forbidden red)
  · exact blue



theorem Prepared.blue_anchor_from_shifted_detour {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (h k : Nat) (two : 2≤h) (shift : k=h+1 ∨ k=h+2) (small : k<P.length)
    (uh : (if P.red_first then G else H).Adj u
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) h)))
    (v1 : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) 1)))
    (vk : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) k))) :
    (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  let R := if P.red_first then G else H
  let T := cycleStep P.window.base P.window.lastOffset
  rcases P.cover_red_blue covers u (P.cycle T) (P.outside u uIn T) with red | blue
  · have zero : cycleStep T 0=T := by
      apply Fin.ext
      change (T.val+0)%P.length=T.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt T.isLt]
    have u0 : R.Adj u (P.cycle (cycleStep T 0)) := by rw [zero];exact red
    have longer := ShiftedExteriorDetour.long_cycle_from_shifted_contacts R P.cycle P.cycle_injective P.red_rim
      T h k two shift small u v (P.outside u uIn) (P.outside v vIn) different u0 uh v1 vk
    exact False.elim (P.red_cycle_maximum longer)
  · exact blue



/- Source SingletonOrdinaryProfiles.lean -/
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles

def Prepared.ThreeExceptionalProfiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u : Fin N) (z : Fin 4) : Prop :=
  (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=7 ∧
    P.contactCode (P.window.outer (Fin.last P.window.anchors))=7) ∨
  (P.contactCode u=14 ∧ P.contactCode (P.window.outer 0)=5 ∧
    P.contactCode (P.window.outer (Fin.last P.window.anchors))=5) ∨
  (P.contactCode u=10 ∧ P.contactCode (P.window.outer 0)=13 ∧
    P.contactCode (P.window.outer (Fin.last P.window.anchors))=13 ∧ z.val=0)



theorem Prepared.close_or_three_exceptional_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (profile : P.CollisionProfile u z) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
      P.ThreeExceptionalProfiles u z := by
  let B := if P.red_first then H else G
  have five : 5≤P.length := by omega
  have uNotFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
  have uNotLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have finish (edge : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))) :
      ContainsExact B (2*P.window.anchors+4) :=
    P.close_singleton_when_reserve_blue_last_anchor covers room u inside avoid z first last unique edge
  have triple1 (codeU : P.contactCode u=11) (v : Fin N) (vIn : v∈P.E) (different : u≠v)
      (codeV : P.contactCode v=5) : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_triple covers five u v inside vIn different 1 (Or.inl rfl)
      (P.red_at_tail_code covers v vIn 5 codeV (⟨0,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 5 codeV (⟨2,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers u inside 11 codeU (⟨1,by decide⟩ : Fin 4) (by decide))
  have triple2 (codeU : P.contactCode u=13) (v : Fin N) (vIn : v∈P.E) (different : u≠v)
      (codeV : P.contactCode v=10) : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_triple covers five u v inside vIn different 2 (Or.inr rfl)
      (P.red_at_tail_code covers v vIn 10 codeV (⟨1,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 10 codeV (⟨3,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers u inside 13 codeU (⟨2,by decide⟩ : Fin 4) (by decide))
  have detour2 (code : Nat) (codeU : P.contactCode u=code)
      (absent : codeBit code (⟨1,by decide⟩ : Fin 4)=false)
      (v : Fin N) (vIn : v∈P.E) (different : u≠v) (codeV : P.contactCode v=6) :
      B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_detour covers u v inside vIn different 2 4 (by omega) (Or.inr rfl) (by omega)
      (P.red_at_tail_code covers u inside code codeU (⟨1,by decide⟩ : Fin 4) absent)
      (P.red_at_tail_code covers v vIn 6 codeV (⟨0,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 6 codeV (⟨3,by decide⟩ : Fin 4) (by decide))
  have detour3 (codeU : P.contactCode u=13) (v : Fin N) (vIn : v∈P.E) (different : u≠v)
      (codeV : P.contactCode v=6) : B.Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) :=
    P.blue_anchor_from_shifted_detour covers u v inside vIn different 3 4 (by omega) (Or.inl rfl) (by omega)
      (P.red_at_tail_code covers u inside 13 codeU (⟨2,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 6 codeV (⟨0,by decide⟩ : Fin 4) (by decide))
      (P.red_at_tail_code covers v vIn 6 codeV (⟨3,by decide⟩ : Fin 4) (by decide))
  unfold Prepared.CollisionProfile at profile
  rcases profile with p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p15 | p16 | p17 | p18 | p19 | p20 | p21 | p22 | p23
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p0.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p1.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p2.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p3.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 5 p4.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p5.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p6.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p7.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p8.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p9.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p10.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p11.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 6 p12.1 (by decide)))
  · exact Or.inl (finish (P.blue_anchor_of_missing_first_tail_contact covers u inside 7 p13.1 (by decide)))
  · exact Or.inl (finish (detour2 10 p14.1 (by decide) _ (P.window.outer_mem 0) uNotFirst p14.2.1))
  · exact Or.inl (finish (detour2 10 p15.1 (by decide) _ (P.window.outer_mem 0) uNotFirst p15.2.1))
  · exact Or.inl (finish (detour2 10 p16.1 (by decide) _ (P.window.outer_mem (Fin.last P.window.anchors)) uNotLast p16.2.2.1))
  · exact Or.inr (Or.inl ⟨p17.1,p17.2.1,p17.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inr p18))
  · exact Or.inl (finish (triple1 p19.1 _ (P.window.outer_mem 0) uNotFirst p19.2.1))
  · exact Or.inl (finish (detour2 11 p20.1 (by decide) _ (P.window.outer_mem 0) uNotFirst p20.2.1))
  · exact Or.inl (finish (detour3 p21.1 _ (P.window.outer_mem 0) uNotFirst p21.2.1))
  · exact Or.inl (finish (triple2 p22.1 _ (P.window.outer_mem 0) uNotFirst p22.2.1))
  · exact Or.inr (Or.inr (Or.inl ⟨p23.1,p23.2.1,p23.2.2.1⟩))



/- Source SingletonExceptionalProfiles.lean -/
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles

theorem Prepared.last_anchor_edge {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).Adj (P.cycle (cycleStep P.window.base P.window.lastOffset))
      (P.window.outer (Fin.last P.window.anchors)) := by
  have edge := P.window.right_edge P.window.lastIndex
  have index : P.window.lastIndex.succ=Fin.last P.window.anchors :=
    Fin.ext (show P.window.anchors-1+1=P.window.anchors by have := P.window.positive;omega)
  rw [index] at edge
  exact edge



theorem Prepared.first_anchor_edge {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).Adj (P.window.outer 0) (P.cycle P.window.base) := by
  have positive := P.window.positive
  have edge := P.path.consecutive ⟨0,by omega⟩
  change (if P.red_first then H else G).Adj (P.path.vertex ⟨0,by omega⟩) (P.path.vertex ⟨1,by omega⟩) at edge
  rw [P.path.first,P.path_first_interior] at edge
  exact edge



theorem Prepared.close_at_two_unused_positions {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (r s : Nat) (rAfter : P.window.lastOffset<r) (sAfter : P.window.lastOffset<s)
    (rSmall : r<P.length) (sSmall : s<P.length) (different : r≠s)
    (first : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base r)) ∧
      (if P.red_first then H else G).Adj (P.window.outer 0) (P.cycle (cycleStep P.window.base r)))
    (last : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base s)) ∧
      (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
        (P.cycle (cycleStep P.window.base s))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  exact SimplePathClosure.close_through_three_clean_vertices B P.path (by have := P.window.positive;omega)
    (P.cycle (cycleStep P.window.base s)) u (P.cycle (cycleStep P.window.base r))
    (P.cycle_position_outside_path s sAfter sSmall) avoid (P.cycle_position_outside_path r rAfter rSmall)
    (Ne.symm (P.outside u inside _)) (P.cycle_positions_ne s r sSmall rSmall (Ne.symm different))
    (P.outside u inside _) last.2 (B.symmetric last.1) first.1 (B.symmetric first.2)



theorem Prepared.close_code10_code7_with_red_anchor {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.contactCode u=10)
    (codeA : P.contactCode (P.window.outer 0)=7)
    (lastEdge : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)))
    (redAnchor : (if P.red_first then G else H).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  let x0 := P.cycle (P.tailPosition (⟨0,by decide⟩ : Fin 4))
  let x2 := P.cycle (P.tailPosition (⟨2,by decide⟩ : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have zero : cycleStep T 0=T := by
    apply Fin.ext
    change (T.val+0)%P.length=T.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt T.isLt]
  have u0 : R.Adj u (P.cycle (cycleStep T 0)) := by rw [zero];exact redAnchor
  have u2 := P.red_at_tail_code covers u inside 10 codeU (⟨1,by decide⟩ : Fin 4) (by decide)
  have chord := MaximalCycleChordForcing.forward_chord_blue P.four R B (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum T u (P.outside u inside) u0 u2
  have actualChord : B.Adj x0 x2 := by
    simpa only [x0,x2,Prepared.tailPosition,T,cycleStep_add,Nat.add_assoc] using chord
  have uNotEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have small0 : P.window.lastOffset+1<P.length := by omega
  have small2 : P.window.lastOffset+3<P.length := by omega
  have out0 : ∀ k,x0≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small0
  have out2 : ∀ k,x2≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small2
  have n02 : x0≠x2 := P.cycle_positions_ne (P.window.lastOffset+1) (P.window.lastOffset+3) small0 small2 (by omega)
  have off (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) oldEnd u x0 x2
    · exact Ne.symm uNotEnd
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact P.outside u inside _
    · exact P.outside u inside _
    · exact n02
    · exact P.withoutLast_old_end_fresh
    · exact off u avoid
    · exact off x0 out0
    · exact off x2 out2
    · exact P.last_anchor_edge
    · exact B.symmetric lastEdge
    · exact P.contact_code_blue u 10 codeU (⟨0,by decide⟩ : Fin 4) (by decide)
    · exact actualChord
    · exact B.symmetric (P.contact_code_blue _ 7 codeA (⟨2,by decide⟩ : Fin 4) (by decide))
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual



theorem Prepared.close_code14_code5 {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.contactCode u=14)
    (codeA : P.contactCode (P.window.outer 0)=5)
    (codeB : P.contactCode (P.window.outer (Fin.last P.window.anchors))=5)
    (lastEdge : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  let base := cycleStep T 1
  let x1 := P.cycle (P.tailPosition (⟨1,by decide⟩ : Fin 4))
  let x3 := P.cycle (P.tailPosition (⟨3,by decide⟩ : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have zero : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%P.length=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  have first : R.Adj (P.window.outer 0) (P.cycle (cycleStep base 0)) := by
    rw [zero]
    exact P.red_at_tail_code covers _ (P.window.outer_mem 0) 5 codeA (⟨0,by decide⟩ : Fin 4) (by decide)
  have second : R.Adj (P.window.outer 0) (P.cycle (cycleStep base 2)) := by
    have edge := P.red_at_tail_code covers _ (P.window.outer_mem 0) 5 codeA (⟨2,by decide⟩ : Fin 4) (by decide)
    simpa only [R,T,base,cycleStep_add,Nat.add_assoc] using edge
  have chord := MaximalCycleChordForcing.backward_chord_blue P.four R B (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum base (P.window.outer 0)
    (P.outside _ (P.window.outer_mem 0)) first second
  have turn : cycleStep base (P.length-1)=T := by
    change cycleStep (cycleStep T 1) (P.length-1)=T
    rw [cycleStep_add,show 1+(P.length-1)=P.length by have := P.four;omega,cycleStep_period]
  have actualChord : B.Adj (P.cycle T) x1 := by
    rw [turn] at chord
    simpa only [base,x1,Prepared.tailPosition,T,cycleStep_add,Nat.add_assoc] using chord
  have uNotEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have small1 : P.window.lastOffset+2<P.length := by omega
  have small3 : P.window.lastOffset+4<P.length := by omega
  have out1 : ∀ k,x1≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small1
  have out3 : ∀ k,x3≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small3
  have n13 : x1≠x3 := P.cycle_positions_ne (P.window.lastOffset+2) (P.window.lastOffset+4) small1 small3 (by omega)
  have off (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) x1 u oldEnd x3
    · exact Ne.symm (P.outside u inside _)
    · exact Ne.symm (P.outside oldEnd (P.window.outer_mem _) _)
    · exact n13
    · exact uNotEnd
    · exact P.outside u inside _
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact off x1 out1
    · exact off u avoid
    · exact P.withoutLast_old_end_fresh
    · exact off x3 out3
    · exact actualChord
    · exact B.symmetric (P.contact_code_blue u 14 codeU (⟨1,by decide⟩ : Fin 4) (by decide))
    · exact lastEdge
    · exact P.contact_code_blue _ 5 codeB (⟨3,by decide⟩ : Fin 4) (by decide)
    · exact B.symmetric (P.contact_code_blue _ 5 codeA (⟨3,by decide⟩ : Fin 4) (by decide))
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual



/- Source SingletonBoundaryProfile.lean -/
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles

theorem Prepared.close_code10_code13 {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.contactCode u=10)
    (codeA : P.contactCode (P.window.outer 0)=13)
    (codeB : P.contactCode (P.window.outer (Fin.last P.window.anchors))=13) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  let p0 := P.tailPosition (⟨0,by decide⟩ : Fin 4)
  let p1 := P.tailPosition (⟨1,by decide⟩ : Fin 4)
  let p2 := P.tailPosition (⟨2,by decide⟩ : Fin 4)
  let p3 := P.tailPosition (⟨3,by decide⟩ : Fin 4)
  let oldStart := P.window.outer 0
  have r3 : R.Adj u (P.cycle p3) := P.contact_code_red covers u inside 10 codeU (⟨3,by decide⟩ : Fin 4) (by decide)
  have after3 := MaximalCycleClosingWindows.blue_next_to_red P.four R B (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum p3 u (P.outside u inside) r3
  have small0 : P.window.lastOffset+1<P.length := by omega
  have small3 : P.window.lastOffset+4<P.length := by omega
  by_cases short : P.length=P.window.lastOffset+5
  · have turn : cycleStep p3 1=P.window.base := by
      change cycleStep (cycleStep P.window.base (P.window.lastOffset+4)) 1=P.window.base
      rw [cycleStep_add,show P.window.lastOffset+4+1=P.length by omega,cycleStep_period]
    have uFirst : B.Adj u (P.cycle P.window.base) := by rw [turn] at after3;exact after3
    have out0 : ∀ k,P.cycle p0≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small0
    have out3 : ∀ k,P.cycle p3≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small3
    have n30 : P.cycle p3≠P.cycle p0 :=
      P.cycle_positions_ne (P.window.lastOffset+4) (P.window.lastOffset+1) small3 small0 (by omega)
    have uNotStart : u≠oldStart := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
    have off (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutFirstOuter.vertex k := by
      intro k;rw [P.withoutFirst_vertex];exact outside _
    have actual : ContainsExact B (2*P.window.anchors-1+5) := by
      apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutFirstOuter
        (by have := P.window.positive;omega) (P.cycle p3) oldStart (P.cycle p0) u
      · exact Ne.symm (P.outside oldStart (P.window.outer_mem 0) _)
      · exact n30
      · exact Ne.symm (P.outside u inside _)
      · exact P.outside oldStart (P.window.outer_mem 0) _
      · exact Ne.symm uNotStart
      · exact Ne.symm (P.outside u inside _)
      · exact off _ out3
      · exact P.withoutFirst_old_start_fresh
      · exact off _ out0
      · exact off u avoid
      · exact P.contact_code_blue _ 13 codeB (⟨3,by decide⟩ : Fin 4) (by decide)
      · exact B.symmetric (P.contact_code_blue _ 13 codeA (⟨3,by decide⟩ : Fin 4) (by decide))
      · exact P.contact_code_blue _ 13 codeA (⟨0,by decide⟩ : Fin 4) (by decide)
      · exact B.symmetric (P.contact_code_blue u 10 codeU (⟨0,by decide⟩ : Fin 4) (by decide))
      · exact uFirst
    have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
    rwa [length] at actual
  · have long : P.window.lastOffset+6≤P.length := by omega
    apply Classical.byContradiction
    intro noCycle
    let p4 := cycleStep T 5
    let extra := P.cycle p4
    have extraSmall : P.window.lastOffset+5<P.length := by omega
    have uExtra : B.Adj u extra := by
      simpa only [extra,p4,p3,Prepared.tailPosition,T,cycleStep_add,Nat.add_assoc] using after3
    have lastCommon : B.Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
        B.Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) :=
      ⟨P.contact_code_blue u 10 codeU (⟨0,by decide⟩ : Fin 4) (by decide),
       P.contact_code_blue _ 13 codeB (⟨0,by decide⟩ : Fin 4) (by decide)⟩
    have notAExtra : ¬B.Adj oldStart extra := by
      intro edge
      have firstCommon : B.Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+5))) ∧
          B.Adj oldStart (P.cycle (cycleStep P.window.base (P.window.lastOffset+5))) := by
        simpa only [extra,p4,T,cycleStep_add] using (show B.Adj u extra ∧ B.Adj oldStart extra from ⟨uExtra,edge⟩)
      exact noCycle (P.close_at_two_unused_positions u inside avoid
        (P.window.lastOffset+5) (P.window.lastOffset+1) (by omega) (by omega) extraSmall small0
        (by omega) firstCommon lastCommon)
    have aExtra : R.Adj oldStart extra := by
      rcases P.cover_red_blue covers oldStart extra (P.outside oldStart (P.window.outer_mem 0) p4) with red | blue
      · exact red
      · exact False.elim (notAExtra blue)
    have a2 := P.contact_code_red covers oldStart (P.window.outer_mem 0) 13 codeA (⟨2,by decide⟩ : Fin 4) (by decide)
    have first : R.Adj oldStart (P.cycle (cycleStep p2 0)) := by
      simpa only [R,p2,Prepared.tailPosition,cycleStep_add,Nat.add_zero] using a2
    have second : R.Adj oldStart (P.cycle (cycleStep p2 2)) := by
      simpa only [R,extra,p4,T,p2,Prepared.tailPosition,cycleStep_add,Nat.add_assoc] using aExtra
    have middle : R.Adj u (P.cycle (cycleStep p2 1)) := by
      simpa only [R,p2,p3,Prepared.tailPosition,cycleStep_add,Nat.add_assoc] using r3
    have uNotStart : u≠oldStart := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
    have forbidden := MaximalCycleReplacement.two_contacts_forbid_backward_contacts (by omega) R P.cycle
      P.cycle_injective P.red_rim P.red_cycle_maximum p2 oldStart u
      (P.outside oldStart (P.window.outer_mem 0)) (P.outside u inside) uNotStart
      first second middle 1 (Or.inl rfl)
    have turn : cycleStep p2 (P.length-1)=p1 := by
      change cycleStep (cycleStep P.window.base (P.window.lastOffset+3)) (P.length-1)=
        cycleStep P.window.base (P.window.lastOffset+2)
      calc
        cycleStep (cycleStep P.window.base (P.window.lastOffset+3)) (P.length-1)=
            cycleStep P.window.base (P.window.lastOffset+3+(P.length-1)) := cycleStep_add _ _ _
        _=cycleStep P.window.base ((P.window.lastOffset+2)+P.length) := congrArg (cycleStep P.window.base) (by omega)
        _=cycleStep (cycleStep P.window.base (P.window.lastOffset+2)) P.length := (cycleStep_add _ _ _).symm
        _=cycleStep P.window.base (P.window.lastOffset+2) := cycleStep_period _
    rw [turn] at forbidden
    have u1 : B.Adj u (P.cycle p1) := by
      rcases P.cover_red_blue covers u _ (P.outside u inside p1) with red | blue
      · exact False.elim (forbidden red)
      · exact blue
    have firstCommon : B.Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) ∧
        B.Adj oldStart (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) :=
      ⟨u1,P.contact_code_blue _ 13 codeA (⟨1,by decide⟩ : Fin 4) (by decide)⟩
    exact noCycle (P.close_at_two_unused_positions u inside avoid
      (P.window.lastOffset+2) (P.window.lastOffset+1) (by omega) (by omega) (by omega) small0
      (by omega) firstCommon lastCommon)



/- Source FourTailClosure.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.close_all_four_tail_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (profile : P.CollisionProfile u z)
    (lastEdge : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  rcases P.close_or_three_exceptional_profiles covers room u inside avoid z first last unique profile with cycle | exceptional
  · exact cycle
  · by_cases anchor : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))
    · exact P.close_singleton_when_reserve_blue_last_anchor covers room u inside avoid z first last unique anchor
    · have redAnchor : (if P.red_first then G else H).Adj u
          (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
        rcases P.cover_red_blue covers u _ (P.outside u inside _) with red | blue
        · exact red
        · exact False.elim (anchor blue)
      rcases exceptional with code7 | code5 | code13
      · exact P.close_code10_code7_with_red_anchor covers room u inside avoid code7.1 code7.2.1 lastEdge redAnchor
      · exact P.close_code14_code5 covers room u inside avoid code5.1 code5.2.1 code5.2.2 lastEdge
      · exact P.close_code10_code13 covers room u inside avoid code13.1 code13.2.1 code13.2.2.1



theorem recruit_four_tail_closure {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      P.window.lastOffset+4≤P.length ∧ P.window.lastOffset+2≤2*P.window.anchors ∧
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) := by
  obtain ⟨P,span,closing⟩ := recruit_closure_or_faithful_profile six G H given covers
  have bounds := P.window.last_offset_bounds P.four
  refine ⟨P,bounds.1,bounds.2,span,?_⟩
  intro room
  obtain ⟨u,inside,avoid,either⟩ := closing room
  rcases either with cycle | ⟨_,lastEdge,z,first,last,unique,profile⟩
  · exact cycle
  · exact P.close_all_four_tail_profiles covers room u inside avoid z first last unique profile lastEdge



/- Source ShortTailAttachments.lean -/
open RamseyC9 ExteriorBlockReduction

private theorem part16_close_two_fresh {N d : Nat} (B : Graph N) {a b : Fin N}
    (P : B.SimplePath d a b) (positive : 1≤d) (x y : Fin N)
    (different : x≠y) (xOutside : ∀ i,x≠P.vertex i) (yOutside : ∀ i,y≠P.vertex i)
    (first : B.Adj b x) (middle : B.Adj x y) (last : B.Adj y a) :
    ContainsExact B (d+3) := by
  let chain : Fin 2 → Fin N := fun i => if i.val=0 then x else y
  have injective : Function.Injective chain := by
    intro i j equal
    dsimp only [chain] at equal
    split at equal <;> split at equal
    · exact Fin.ext (by omega)
    · exact False.elim (different equal)
    · exact False.elim (different equal.symm)
    · exact Fin.ext (show i.val=j.val by have := i.isLt;have := j.isLt;omega)
  have avoid : ∀ i k,chain i≠P.vertex k := by
    intro i k
    dsimp only [chain]
    split
    · exact xOutside k
    · exact yOutside k
  have edges : ∀ i : Fin 1,B.Adj (chain i.castSucc) (chain i.succ) := by
    intro i
    have only : i=0 := Fin.ext (show i.val=0 by have := i.isLt;omega)
    subst i
    exact middle
  have actual := FreshChainClosure.cycle_by_adjoining_fresh_chain B P positive
    (t:=2) (by decide) chain injective avoid first edges last
  exact actual



def Prepared.shortCommon {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 3) : Prop :=
  P.commonTail u v i.castSucc



theorem Prepared.close_short_mixed_first {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+4≤P.length)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (i : Fin 3) (common : P.shortCommon u (P.window.outer 0) i)
    (direct : (if P.red_first then H else G).Adj u
      (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) := by
  let B := if P.red_first then H else G
  let x := P.cycle (P.tailPosition i.castSucc)
  have small : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  exact part16_close_two_fresh B P.path (by have := P.window.positive;omega) u x
    (P.outside u inside _) avoid
    (P.cycle_position_outside_path _ (by omega) small)
    (B.symmetric direct) common.1 (B.symmetric common.2)



theorem Prepared.close_short_mixed_last {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+4≤P.length)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (i : Fin 3) (common : P.shortCommon u
      (P.window.outer (Fin.last P.window.anchors)) i)
    (direct : (if P.red_first then H else G).Adj u (P.window.outer 0)) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) := by
  let B := if P.red_first then H else G
  let x := P.cycle (P.tailPosition i.castSucc)
  have small : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  exact part16_close_two_fresh B P.path (by have := P.window.positive;omega) x u
    (Ne.symm (P.outside u inside _))
    (P.cycle_position_outside_path _ (by omega) small) avoid
    common.2 (B.symmetric common.1) direct



theorem Prepared.close_short_distinct {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+4≤P.length)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (i j : Fin 3) (different : i≠j)
    (first : P.shortCommon u (P.window.outer 0) i)
    (last : P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) j) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  have iSmall : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  have jSmall : P.window.lastOffset+1+j.val<P.length := by have := j.isLt;omega
  exact P.close_at_two_unused_positions u inside avoid
    (P.window.lastOffset+1+i.val) (P.window.lastOffset+1+j.val)
    (by omega) (by omega) iSmall jSmall
    (fun equal => different (Fin.ext (by omega))) first last



theorem Prepared.short_direct_or_common {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v) :
    (if P.red_first then H else G).Adj u v ∨ ∃ i : Fin 3,P.shortCommon u v i := by
  rcases P.cover_red_blue covers u v different with red | blue
  · obtain ⟨j,edges⟩ := MaximalCycleClosingWindows.common_two_from_red_exterior_edge P.four
      (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
      P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum
      (cycleStep P.window.base (P.window.lastOffset+1)) u v
      (P.outside u uIn) (P.outside v vIn) different red
    refine Or.inr ⟨j.castSucc,?_⟩
    change (if P.red_first then H else G).Adj u
      (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+j.val))) ∧
      (if P.red_first then H else G).Adj v
      (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+j.val)))
    simpa only [cycleStep_add] using edges
  · exact Or.inl blue



/- Source ShortTailResidual.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.short_residual_of_no_closure {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+4≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k)
    (noOdd : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3))
    (noEven : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) :
    ((if P.red_first then H else G).Adj u (P.window.outer 0) ∧
      (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)) ∧
      ∀ i : Fin 3,¬P.shortCommon u (P.window.outer 0) i ∧
        ¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i) ∨
    ∃ z : Fin 3,P.shortCommon u (P.window.outer 0) z ∧
      P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) z ∧
      (∀ i : Fin 3,P.shortCommon u (P.window.outer 0) i ∨
        P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i → i=z) ∧
      (if P.red_first then G else H).Adj u (P.window.outer 0) ∧
      (if P.red_first then G else H).Adj u (P.window.outer (Fin.last P.window.anchors)) := by
  have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
  have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have firstChoice := P.short_direct_or_common covers u _ inside (P.window.outer_mem 0) notFirst
  have lastChoice := P.short_direct_or_common covers u _ inside (P.window.outer_mem _) notLast
  by_cases directFirst : (if P.red_first then H else G).Adj u (P.window.outer 0)
  · have noLast : ∀ i : Fin 3,¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i := by
      intro i common
      exact noOdd (P.close_short_mixed_last room u inside avoid i common directFirst)
    have directLast : (if P.red_first then H else G).Adj u
        (P.window.outer (Fin.last P.window.anchors)) := by
      rcases lastChoice with direct | ⟨i,common⟩
      · exact direct
      · exact False.elim (noLast i common)
    refine Or.inl ⟨directFirst,directLast,?_⟩
    intro i
    exact ⟨fun common => noOdd (P.close_short_mixed_first room u inside avoid i common directLast),noLast i⟩
  · have directLastFalse : ¬(if P.red_first then H else G).Adj u
        (P.window.outer (Fin.last P.window.anchors)) := by
      intro direct
      rcases firstChoice with first | ⟨i,common⟩
      · exact directFirst first
      · exact noOdd (P.close_short_mixed_first room u inside avoid i common direct)
    obtain ⟨i,first⟩ := firstChoice.resolve_left directFirst
    obtain ⟨j,last⟩ := lastChoice.resolve_left directLastFalse
    have pairs : ∀ a b : Fin 3,P.shortCommon u (P.window.outer 0) a →
        P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) b → a=b := by
      intro a b left right
      apply Classical.byContradiction
      intro different
      exact noEven (P.close_short_distinct room u inside avoid a b different left right)
    have same := pairs i j first last
    have redFirst : (if P.red_first then G else H).Adj u (P.window.outer 0) := by
      rcases P.cover_red_blue covers u _ notFirst with red | blue
      · exact red
      · exact False.elim (directFirst blue)
    have redLast : (if P.red_first then G else H).Adj u
        (P.window.outer (Fin.last P.window.anchors)) := by
      rcases P.cover_red_blue covers u _ notLast with red | blue
      · exact red
      · exact False.elim (directLastFalse blue)
    refine Or.inr ⟨i,first,same ▸ last,?_,redFirst,redLast⟩
    intro k either
    rcases either with left | right
    · exact (pairs k j left last).trans same.symm
    · exact (pairs i k first right).symm



theorem Prepared.short_red_pair_contacts {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (red : (if P.red_first then G else H).Adj u v) (start : Nat) (small : start≤1) :
    ∃ i : Fin 3,start≤i.val ∧ i.val≤start+1 ∧ P.shortCommon u v i := by
  obtain ⟨j,edges⟩ := MaximalCycleClosingWindows.common_two_from_red_exterior_edge P.four
    (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum
    (cycleStep P.window.base (P.window.lastOffset+1+start)) u v
    (P.outside u uIn) (P.outside v vIn) different red
  refine ⟨⟨start+j.val,by have := j.isLt;omega⟩,
    (by change start≤start+j.val;omega),
    (by change start+j.val≤start+1;have := j.isLt;omega),?_⟩
  change (if P.red_first then H else G).Adj u
    (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+(start+j.val)))) ∧
    (if P.red_first then H else G).Adj v
    (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+(start+j.val))))
  simpa only [cycleStep_add,Nat.add_assoc] using edges



/- Source ShortTailFidelity.lean -/
open RamseyC9 ExteriorBlockReduction ShortTailProfiles

noncomputable def Prepared.shortCode {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (w : Fin N) : Nat :=
  pack3 (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2)



theorem Prepared.short_covers {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) :
    covers3 (P.blueContact w 0) (P.blueContact w 1) (P.blueContact w 2) := by
  have cover := P.contact_covers_path covers w inside
  exact ⟨cover.1,cover.2.1⟩



theorem Prepared.short_common_bits {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 3) :
    P.shortCommon u v i ↔ (P.blueContact u i.castSucc && P.blueContact v i.castSucc)=true := by
  constructor
  · intro common
    exact Bool.and_eq_true_iff.mpr
      ⟨(P.blueContact_true u i.castSucc).mpr common.1,(P.blueContact_true v i.castSucc).mpr common.2⟩
  · intro bits
    have pair := Bool.and_eq_true_iff.mp bits
    exact ⟨(P.blueContact_true u i.castSucc).mp pair.1,(P.blueContact_true v i.castSucc).mp pair.2⟩



theorem Prepared.short_missing_bits {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 3) (missing : ¬P.shortCommon u v i) :
    (P.blueContact u i.castSucc && P.blueContact v i.castSucc)=false := by
  cases value : (P.blueContact u i.castSucc && P.blueContact v i.castSucc)
  · rfl
  · exact False.elim (missing ((P.short_common_bits u v i).mpr value))



theorem Prepared.short_red_contact {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin 3) (absent : P.blueContact w i.castSucc=false) :
    (if P.red_first then G else H).Adj w (P.cycle (P.tailPosition i.castSucc)) := by
  rcases P.cover_red_blue covers w _ (P.outside w inside _) with red | blue
  · exact red
  · have present := (P.blueContact_true w i.castSucc).mpr blue
    rw [absent] at present
    contradiction



theorem Prepared.short_cross_cover {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (edge : (if P.red_first then G else H).Adj u v) :
    (P.blueContact u 0 || P.blueContact v 2)=true := by
  cases first : P.blueContact u 0
  · cases last : P.blueContact v 2
    · have ru := P.short_red_contact covers u uIn (0 : Fin 3) first
      have rv := P.short_red_contact covers v vIn (2 : Fin 3) last
      have far : cycleStep (P.tailPosition (0 : Fin 4)) 2=P.tailPosition (2 : Fin 4) := by
        unfold Prepared.tailPosition
        rw [cycleStep_add]
        apply congrArg (cycleStep P.window.base)
        change P.window.lastOffset+1+0+2=P.window.lastOffset+1+2
        omega
      have impossible := ExteriorChainEar.forbid_two_exterior_vertices P.four
        (if P.red_first then G else H) P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum
        (P.tailPosition 0) u v different (P.outside u uIn) (P.outside v vIn)
        ((if P.red_first then G else H).symmetric ru) edge (by rw [far];exact rv)
      exact False.elim impossible
    · rfl
  · simp only [Bool.true_or]



theorem Prepared.short_direct_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E)
    (missing : ∀ i : Fin 3,¬P.shortCommon u (P.window.outer 0) i ∧
      ¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i) :
    (P.shortCode u=2 ∧ P.shortCode (P.window.outer 0)=5 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=5) ∨
    (P.shortCode u=5 ∧ P.shortCode (P.window.outer 0)=2 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=2) := by
  exact direct_profiles
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1) (P.blueContact (P.window.outer 0) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.short_covers covers u inside) (P.short_covers covers _ (P.window.outer_mem 0))
    (P.short_covers covers _ (P.window.outer_mem _))
    (P.short_missing_bits _ _ 0 (missing 0).1) (P.short_missing_bits _ _ 1 (missing 1).1)
    (P.short_missing_bits _ _ 2 (missing 2).1) (P.short_missing_bits _ _ 0 (missing 0).2)
    (P.short_missing_bits _ _ 1 (missing 1).2) (P.short_missing_bits _ _ 2 (missing 2).2)



theorem Prepared.short_singleton_profiles {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 3)
    (first : P.shortCommon u (P.window.outer 0) z)
    (last : P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 3,P.shortCommon u (P.window.outer 0) i ∨
      P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (redFirst : (if P.red_first then G else H).Adj u (P.window.outer 0))
    (redLast : (if P.red_first then G else H).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    (P.shortCode u=2 ∧ P.shortCode (P.window.outer 0)=7 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=7) ∨
    (P.shortCode u=7 ∧ P.shortCode (P.window.outer 0)=2 ∧
      P.shortCode (P.window.outer (Fin.last P.window.anchors))=2) := by
  have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
  have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  obtain ⟨i,lowerI,upperI,commonI⟩ := P.short_red_pair_contacts covers u _ inside
    (P.window.outer_mem 0) notFirst redFirst 0 (by omega)
  obtain ⟨j,lowerJ,upperJ,commonJ⟩ := P.short_red_pair_contacts covers u _ inside
    (P.window.outer_mem 0) notFirst redFirst 1 (by omega)
  have equalI := unique i (Or.inl commonI)
  have equalJ := unique j (Or.inl commonJ)
  have middle : z=(1 : Fin 3) := by
    have valueI := congrArg (fun k : Fin 3 => k.val) equalI
    have valueJ := congrArg (fun k : Fin 3 => k.val) equalJ
    exact Fin.ext (show z.val=1 by omega)
  rw [middle] at first last unique
  have miss (k : Fin 3) (different : k≠1) :
      ¬P.shortCommon u (P.window.outer 0) k ∧
      ¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) k :=
    ⟨fun common => different (unique k (Or.inl common)),
      fun common => different (unique k (Or.inr common))⟩
  have bitsFirst := Bool.and_eq_true_iff.mp ((P.short_common_bits _ _ 1).mp first)
  have bitsLast := Bool.and_eq_true_iff.mp ((P.short_common_bits _ _ 1).mp last)
  exact singleton_profiles
    (P.blueContact u 0) (P.blueContact u 1) (P.blueContact u 2)
    (P.blueContact (P.window.outer 0) 0) (P.blueContact (P.window.outer 0) 1) (P.blueContact (P.window.outer 0) 2)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 0)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 1)
    (P.blueContact (P.window.outer (Fin.last P.window.anchors)) 2)
    (P.short_covers covers u inside) (P.short_covers covers _ (P.window.outer_mem 0))
    (P.short_covers covers _ (P.window.outer_mem _)) bitsFirst.1 bitsFirst.2 bitsLast.2
    (P.short_missing_bits _ _ 0 (miss 0 (by decide)).1)
    (P.short_missing_bits _ _ 2 (miss 2 (by decide)).1)
    (P.short_missing_bits _ _ 0 (miss 0 (by decide)).2)
    (P.short_missing_bits _ _ 2 (miss 2 (by decide)).2)
    (P.short_cross_cover covers u _ inside (P.window.outer_mem 0) notFirst redFirst)
    (P.short_cross_cover covers _ u (P.window.outer_mem 0) inside (Ne.symm notFirst)
      ((if P.red_first then G else H).symmetric redFirst))
    (P.short_cross_cover covers u _ inside (P.window.outer_mem _) notLast redLast)
    (P.short_cross_cover covers _ u (P.window.outer_mem _) inside (Ne.symm notLast)
      ((if P.red_first then G else H).symmetric redLast))



/- Source ShortTailCycleConsumers.lean -/
open RamseyC9 ExteriorBlockReduction ShortTailProfiles

theorem Prepared.short_values_two {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (code : P.shortCode w=2) :
    P.blueContact w 0=false ∧ P.blueContact w 1=true ∧ P.blueContact w 2=false :=
  (decode3 _ _ _).1 code



theorem Prepared.short_values_five {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (code : P.shortCode w=5) :
    P.blueContact w 0=true ∧ P.blueContact w 1=false ∧ P.blueContact w 2=true :=
  (decode3 _ _ _).2.1 code



theorem Prepared.short_values_seven {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (code : P.shortCode w=7) :
    P.blueContact w 0=true ∧ P.blueContact w 1=true ∧ P.blueContact w 2=true :=
  (decode3 _ _ _).2.2 code



private theorem part19_short_step_zero {L : Nat} (base : Fin L) : cycleStep base 0=base := by
  apply Fin.ext
  change (base.val+0)%L=base.val
  rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]



theorem Prepared.short_forced_middle_chord {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (code : P.shortCode w=2) :
    (if P.red_first then H else G).Adj
      (P.cycle (cycleStep P.window.base P.window.lastOffset)) (P.cycle (P.tailPosition 1)) := by
  have values := P.short_values_two w code
  have first := P.short_red_contact covers w inside (0 : Fin 3) values.1
  have last := P.short_red_contact covers w inside (2 : Fin 3) values.2.2
  have far : cycleStep (P.tailPosition (0 : Fin 4)) 2=P.tailPosition (2 : Fin 4) := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    apply congrArg (cycleStep P.window.base)
    change P.window.lastOffset+1+0+2=P.window.lastOffset+1+2
    omega
  have chord := MaximalCycleChordForcing.backward_chord_blue P.four
    (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum (P.tailPosition 0) w (P.outside w inside)
    (by rw [part19_short_step_zero];exact first) (by rw [far];exact last)
  have before : cycleStep (P.tailPosition (0 : Fin 4)) (P.length-1)=
      cycleStep P.window.base P.window.lastOffset := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    change cycleStep P.window.base (P.window.lastOffset+1+0+(P.length-1))=_
    rw [show P.window.lastOffset+1+0+(P.length-1)=P.window.lastOffset+P.length by have := P.four;omega,
      ←cycleStep_add,cycleStep_period]
  have after : cycleStep (P.tailPosition (0 : Fin 4)) 1=P.tailPosition (1 : Fin 4) := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    apply congrArg (cycleStep P.window.base)
    change P.window.lastOffset+1+0+1=P.window.lastOffset+1+1
    omega
  rwa [before,after] at chord



theorem Prepared.close_short_direct_two_five {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+4≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.shortCode u=2)
    (codeA : P.shortCode (P.window.outer 0)=5)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=5)
    (direct : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  let mid := P.cycle (P.tailPosition (1 : Fin 4))
  let far := P.cycle (P.tailPosition (2 : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have smallMid : P.window.lastOffset+2<P.length := by omega
  have smallFar : P.window.lastOffset+3<P.length := by omega
  have midOut : ∀ k,mid≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) smallMid
  have farOut : ∀ k,far≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) smallFar
  have off (w : Fin N) (outside : ∀ k,w≠P.path.vertex k) : ∀ k,w≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have uEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have valuesU := P.short_values_two u codeU
  have valuesA := P.short_values_five _ codeA
  have valuesB := P.short_values_five _ codeB
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) mid u oldEnd far
    · exact Ne.symm (P.outside u inside _)
    · exact Ne.symm (P.outside oldEnd (P.window.outer_mem _) _)
    · exact P.cycle_positions_ne (P.window.lastOffset+2) (P.window.lastOffset+3) smallMid smallFar (by omega)
    · exact uEnd
    · exact P.outside u inside _
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact off mid midOut
    · exact off u avoid
    · exact P.withoutLast_old_end_fresh
    · exact off far farOut
    · exact P.short_forced_middle_chord covers u inside codeU
    · exact B.symmetric ((P.blueContact_true u 1).mp valuesU.2.1)
    · exact direct
    · exact (P.blueContact_true _ 2).mp valuesB.2.2
    · exact B.symmetric ((P.blueContact_true _ 2).mp valuesA.2.2)
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual



theorem Prepared.close_short_direct_endpoints_two {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+4≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k)
    (codeA : P.shortCode (P.window.outer 0)=2)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=2)
    (directFirst : (if P.red_first then H else G).Adj u (P.window.outer 0))
    (directLast : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) := by
  let B := if P.red_first then H else G
  let mid := P.cycle (P.tailPosition (1 : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have small : P.window.lastOffset+2<P.length := by omega
  have midOut : ∀ k,mid≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small
  have off (w : Fin N) (outside : ∀ k,w≠P.path.vertex k) : ∀ k,w≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have uEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have actual := SimplePathClosure.close_through_three_clean_vertices B P.withoutLastOuter
    (by have := P.window.positive;omega) mid oldEnd u (off mid midOut)
    P.withoutLast_old_end_fresh (off u avoid)
    (Ne.symm (P.outside oldEnd (P.window.outer_mem _) _))
    (Ne.symm (P.outside u inside _)) (Ne.symm uEnd)
    (P.short_forced_middle_chord covers _ (P.window.outer_mem 0) codeA)
    (B.symmetric ((P.blueContact_true _ 1).mp (P.short_values_two _ codeB).2.1))
    (B.symmetric directLast) directFirst
  have length : 2*P.window.anchors-1+4=2*P.window.anchors+3 := by have := P.window.positive;omega
  rwa [length] at actual



/- Source ShortTailSingletonConsumers.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.close_short_singleton_two_seven {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (boundary : P.window.lastOffset+4=P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.shortCode u=2)
    (codeA : P.shortCode (P.window.outer 0)=7)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=7) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  let x1 := P.cycle (P.tailPosition (1 : Fin 4))
  let x2 := P.cycle (P.tailPosition (2 : Fin 4))
  let oldStart := P.window.outer 0
  have valuesU := P.short_values_two u codeU
  have valuesA := P.short_values_seven _ codeA
  have valuesB := P.short_values_seven _ codeB
  have red := P.short_red_contact covers u inside (2 : Fin 3) valuesU.2.2
  have turn : cycleStep (P.tailPosition (2 : Fin 4)) 1=P.window.base := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    change cycleStep P.window.base (P.window.lastOffset+1+2+1)=P.window.base
    rw [show P.window.lastOffset+1+2+1=P.length by omega,cycleStep_period]
  have next := MaximalCycleClosingWindows.blue_next_to_red P.four
    (if P.red_first then G else H) B (P.cover_red_blue covers) P.cycle P.cycle_injective
    P.red_rim P.red_cycle_maximum (P.tailPosition 2) u (P.outside u inside) red
  rw [turn] at next
  have small1 : P.window.lastOffset+2<P.length := by omega
  have small2 : P.window.lastOffset+3<P.length := by omega
  have out1 : ∀ k,x1≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small1
  have out2 : ∀ k,x2≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small2
  have off (w : Fin N) (outside : ∀ k,w≠P.path.vertex k) : ∀ k,w≠P.withoutFirstOuter.vertex k := by
    intro k;rw [P.withoutFirst_vertex];exact outside _
  have startU : oldStart≠u := by
    exact Ne.symm (by simpa only [P.path.first] using avoid ⟨0,by omega⟩)
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutFirstOuter
      (by have := P.window.positive;omega) x2 oldStart x1 u
    · exact Ne.symm (P.outside oldStart (P.window.outer_mem 0) _)
    · exact P.cycle_positions_ne (P.window.lastOffset+3) (P.window.lastOffset+2) small2 small1 (by omega)
    · exact Ne.symm (P.outside u inside _)
    · exact P.outside oldStart (P.window.outer_mem 0) _
    · exact startU
    · exact Ne.symm (P.outside u inside _)
    · exact off x2 out2
    · exact P.withoutFirst_old_start_fresh
    · exact off x1 out1
    · exact off u avoid
    · exact (P.blueContact_true _ 2).mp valuesB.2.2
    · exact B.symmetric ((P.blueContact_true _ 2).mp valuesA.2.2)
    · exact (P.blueContact_true _ 1).mp valuesA.2.1
    · exact B.symmetric ((P.blueContact_true u 1).mp valuesU.2.1)
    · exact next
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual



theorem Prepared.short_singleton_endpoints_two_impossible {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (codeA : P.shortCode (P.window.outer 0)=2)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=2)
    (redFirst : (if P.red_first then G else H).Adj u (P.window.outer 0))
    (redLast : (if P.red_first then G else H).Adj u (P.window.outer (Fin.last P.window.anchors))) : False := by
  let R := if P.red_first then G else H
  let A := P.window.outer 0
  let B := P.window.outer (Fin.last P.window.anchors)
  have Au : A≠u := by exact Ne.symm (by simpa only [P.path.first] using avoid ⟨0,by omega⟩)
  have uB : u≠B := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have AB : A≠B := by
    intro equal
    have indices := P.window.outer_injective equal
    have values := congrArg (fun i : Fin (P.window.anchors+1) => i.val) indices
    change 0=P.window.anchors at values
    have := P.window.positive
    omega
  have first := P.short_red_contact covers A (P.window.outer_mem 0) (0 : Fin 3)
    (P.short_values_two A codeA).1
  have last := P.short_red_contact covers B (P.window.outer_mem _) (2 : Fin 3)
    (P.short_values_two B codeB).2.2
  have far : cycleStep (P.tailPosition (0 : Fin 4)) 2=P.tailPosition (2 : Fin 4) := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    apply congrArg (cycleStep P.window.base)
    change P.window.lastOffset+1+0+2=P.window.lastOffset+1+2
    omega
  exact ExteriorChainEar.forbid_three_exterior_vertices P.four R P.cycle P.cycle_injective
    P.red_rim P.red_cycle_maximum (P.tailPosition 0) A u B Au AB uB
    (P.outside A (P.window.outer_mem 0)) (P.outside u inside) (P.outside B (P.window.outer_mem _))
    (R.symmetric first) (R.symmetric redFirst) redLast (by rw [far];exact last)



/- Source AlternatingWindowFullClosure.lean -/
open RamseyC9 ExteriorBlockReduction

theorem Prepared.close_three_tail {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (boundary : P.window.lastOffset+4=P.length) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) ∨
      ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  apply Classical.byContradiction
  intro missing
  have noOdd : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) :=
    fun cycle => missing (Or.inl cycle)
  have noEven : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) :=
    fun cycle => missing (Or.inr cycle)
  obtain ⟨fresh,_,inE,_,avoid⟩ := P.reserves 1 (by have := P.stock;have := P.window.bounded;omega)
  let u := fresh 0
  have uIn : u∈P.E := inE 0
  have uAvoid : ∀ k,u≠P.path.vertex k := avoid 0
  rcases P.short_residual_of_no_closure covers (by omega) u uIn uAvoid noOdd noEven with
    direct | ⟨z,first,last,unique,redFirst,redLast⟩
  · rcases P.short_direct_profiles covers u uIn direct.2.2 with typeTwo | typeFive
    · exact noEven (P.close_short_direct_two_five covers (by omega) u uIn uAvoid
        typeTwo.1 typeTwo.2.1 typeTwo.2.2 direct.2.1)
    · exact noOdd (P.close_short_direct_endpoints_two covers (by omega) u uIn uAvoid
        typeFive.2.1 typeFive.2.2 direct.1 direct.2.1)
  · rcases P.short_singleton_profiles covers u uIn uAvoid z first last unique redFirst redLast with
      typeTwo | typeSeven
    · exact noEven (P.close_short_singleton_two_seven covers boundary u uIn uAvoid
        typeTwo.1 typeTwo.2.1 typeTwo.2.2)
    · exact P.short_singleton_endpoints_two_impossible covers u uIn uAvoid
        typeSeven.2.1 typeSeven.2.2 redFirst redLast



theorem recruit_full_window_closure {N m : Nat} (six : 6≤m) (G H : Graph N) (given : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    :
    ∃ P : Prepared G H m,
      P.window.lastOffset+4≤P.length ∧ P.window.lastOffset+2≤2*P.window.anchors ∧
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) ∧
      (P.window.lastOffset+4=P.length →
        ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) ∨
        ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) := by
  obtain ⟨P,room,bound,span,fourTail⟩ := recruit_four_tail_closure six G H given covers
  exact ⟨P,room,bound,span,fourTail,P.close_three_tail covers⟩



/- Source ConsecutiveCycleUpper.lean -/
open RamseyC9 ExteriorBlockReduction ConsecutiveCycleRequirement

theorem Prepared.used_predecessor_span_bound {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+6≤P.length)
    (used : ∃ k,P.path.vertex k=P.cycle
      (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1))) :
    P.window.lastOffset+3≤2*P.window.anchors := by
  let W := P.window
  have roomW : W.lastOffset+6≤P.length := room
  let pred := if W.lastOffset=0 then P.length-1 else W.lastOffset-1
  have predSmall : pred<P.length := by
    dsimp only [pred]
    split <;> have := P.four <;> omega
  have predEq : cycleStep (cycleStep W.base W.lastOffset) (P.length-1)=cycleStep W.base pred := by
    rw [cycleStep_add]
    by_cases zero : W.lastOffset=0
    · simp only [pred,zero,Nat.zero_add,ite_true]
    · change cycleStep W.base (W.lastOffset+(P.length-1))=cycleStep W.base
        (if W.lastOffset=0 then P.length-1 else W.lastOffset-1)
      rw [ite_eq_right zero,show W.lastOffset+(P.length-1)=(W.lastOffset-1)+P.length by have := P.four;omega,
        ←cycleStep_add,cycleStep_period]
  obtain ⟨k,onPath⟩ := used
  rw [P.path_order] at onPath
  split at onPath
  · exact False.elim (P.outside _ (W.outer_mem _) _ onPath)
  · have kBound : k.val<2*W.anchors+1 := k.isLt
    let i : Fin W.anchors := ⟨k.val/2,by omega⟩
    have same : P.cycle (cycleStep W.base (W.offset i))=P.cycle (cycleStep W.base pred) :=
      onPath.trans (congrArg P.cycle predEq)
    have cap := W.offset_before_last i
    have twice := W.offset_le_twice_index i
    have span := W.span i
    have rotations := cycleRotation_injective W.base
      (show cycleStep W.base (⟨W.offset i,by omega⟩ : Fin P.length).val=
        cycleStep W.base (⟨pred,predSmall⟩ : Fin P.length).val from P.cycle_injective same)
    have coordinates := congrArg (fun j : Fin P.length => j.val) rotations
    change W.offset i=pred at coordinates
    have positive : 1≤W.lastOffset := by
      by_cases zero : W.lastOffset=0
      · have eq : pred=P.length-1 := by simp only [pred,zero,ite_true]
        rw [eq] at coordinates
        have := P.four
        omega
      · omega
    have eq : pred=W.lastOffset-1 := by simp only [pred,ite_eq_right (show W.lastOffset≠0 by omega)]
    rw [eq] at coordinates
    have notLast : i.val≠W.anchors-1 := by
      intro equal
      have index : i=W.lastIndex := Fin.ext equal
      have value : W.offset i=W.lastOffset := congrArg W.offset index
      omega
    have earlier : i.val+2≤W.anchors := by have := i.isLt;omega
    change W.lastOffset+3≤2*W.anchors
    omega



theorem Prepared.blue_cycle_maximum {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then H else G).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_first
  · simpa [flag] using P.max_second



theorem Prepared.reject_long_blue_cycle {N m n : Nat} {G H : Graph N}
    (P : Prepared G H m) (long : P.length<n)
    (actual : ContainsExact (if P.red_first then H else G) n) : False := by
  obtain ⟨vertices,distinct,rim⟩ := actual
  exact P.blue_cycle_maximum ⟨n,by omega,vertices,distinct,rim⟩





/- The generalized source proof cone above has compiled. The following
public targets consume it; no missing mathematical premise is introduced. -/
theorem even_cycle_from_prepared {N m : Nat} (six : 6≤m) (G H : Graph N)
    (given : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∃ P : Prepared G H m,ContainsExact (if P.red_first then H else G) (2*m+2) := by
  obtain ⟨P,room,bound,span,fourTail,threeTail⟩ := recruit_full_window_closure six G H given covers
  have notThree : P.window.lastOffset+4≠P.length := by
    intro boundary
    rcases threeTail boundary with odd | even
    · exact P.reject_long_blue_cycle (by omega) odd
    · exact P.reject_long_blue_cycle (by omega) even
  have roomFive : P.window.lastOffset+5≤P.length := by omega
  have actual := fourTail roomFive
  have notFour : P.window.lastOffset+5≠P.length := by
    intro boundary
    exact P.reject_long_blue_cycle (by omega) actual
  have roomSix : P.window.lastOffset+6≤P.length := by omega
  have saturated : P.window.anchors+1=m := by
    have bounded := P.window.bounded
    by_cases slack : P.window.anchors+1<m
    · have cap := span slack
      have equal : P.length=P.window.lastOffset+6 := by omega
      have sharper := P.used_predecessor_span_bound roomSix (cap.2 equal)
      exact False.elim (P.reject_long_blue_cycle (by omega) actual)
    · omega
  have length : 2*P.window.anchors+4=2*m+2 := by omega
  rw [length] at actual
  exact ⟨P,actual⟩

open Erdos556.DistinctRepresentatives MaximalCycleRecruitment

theorem canonical_exterior_data {N L : Nat} (cycle : Fin L → Fin N)
    (distinct : Function.Injective cycle) :
    (exterior cycle).Nodup ∧ L+(exterior cycle).length=N ∧
      ∀ x∈exterior cycle,∀ j,x≠cycle j := by
  classical
  let core := (List.finRange L).map cycle
  have coreDistinct : core.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange L).imp (fun different equal => different (distinct equal)))
  have exteriorDistinct : (exterior cycle).Nodup := (List.nodup_finRange N).filter _
  have outside : ∀ x∈exterior cycle,x∉core := by
    intro x inside
    exact ((mem_available x (List.finRange N) core).mp inside).2
  have combined : (core++exterior cycle).Nodup := List.nodup_append.mpr
    ⟨coreDistinct,exteriorDistinct,fun x xIn y yIn equal => outside y yIn (equal ▸ xIn)⟩
  have upper := combined.length_le_of_subset
    (show core++exterior cycle⊆List.finRange N from fun _ _ => List.mem_finRange _)
  have lower := available_budget (List.finRange N) core (List.nodup_finRange N)
  have length : core.length=L := by simp [core]
  simp only [List.length_append,List.length_finRange,length] at upper
  simp only [List.length_finRange] at lower
  change N≤(exterior cycle).length+core.length at lower
  refine ⟨exteriorDistinct,by omega,?_⟩
  intro x xIn j equal
  exact outside x xIn (List.mem_map.mpr ⟨j,List.mem_finRange j,equal.symm⟩)


theorem prepare_from_actual_max_cycle {N L m : Nat} (two : 2≤m)
    (G H : Graph N) (four : 4≤L) (cycle : Fin L → Fin N)
    (distinct : Function.Injective cycle) (maxG : ¬G.HasCycleAtLeast (L+1))
    (maxH : ¬H.HasCycleAtLeast (L+1)) (room : L+m+1≤N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) (redFirst : Bool)
    (rim : ∀ i,(if redFirst then G else H).Adj (cycle i) (cycle (cycleStep i 1))) :
    Nonempty (Prepared G H m) := by
  obtain ⟨exteriorDistinct,total,outside⟩ := canonical_exterior_data cycle distinct
  apply part0_pack two G H four cycle distinct maxG maxH (exterior cycle) rfl
    exteriorDistinct total (by omega) outside redFirst rim
  intro u uIn v vIn different base
  cases redFirst
  · exact MaximalCycleWindows.four_consecutive_have_common_complement_neighbour four H G
      (fun x y different => (covers x y different).symm) cycle distinct rim maxH u v
      (fun i => Ne.symm (outside u uIn i)) (fun i => Ne.symm (outside v vIn i)) different base
  · exact MaximalCycleWindows.four_consecutive_have_common_complement_neighbour four G H covers
      cycle distinct rim maxG u v (fun i => Ne.symm (outside u uIn i))
      (fun i => Ne.symm (outside v vIn i)) different base

/-- The weaker long-cycle alternative needed for paths. No ordinary mixed
cycle Ramsey formula or gcd switching lemma is supplied. -/
theorem long_or_wanted_cycle {N n q : Nat} (six : 6≤q) (target : 2*q+2≤n)
    (many : n+q≤N) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    (G.HasCycleAtLeast n ∨ H.HasCycleAtLeast n) ∨ H.HasCycleAtLeast (2*q+2) := by
  classical
  by_cases longG : G.HasCycleAtLeast n
  · exact Or.inl (Or.inl longG)
  by_cases longH : H.HasCycleAtLeast n
  · exact Or.inl (Or.inr longH)
  by_cases wanted : H.HasCycleAtLeast (2*q+2)
  · exact Or.inr wanted
  obtain ⟨L,four,_,actual,maxG,maxH⟩ := maximal_cycle_from_order_at_least_nine (by omega) G H covers
  have small : L<n := by
    apply Nat.lt_of_not_ge
    intro above
    rcases actual with ⟨cycle,distinct,rim⟩ | ⟨cycle,distinct,rim⟩
    · exact longG ⟨L,above,cycle,distinct,rim⟩
    · exact longH ⟨L,above,cycle,distinct,rim⟩
  have prepared : Nonempty (Prepared G H q) := by
    rcases actual with ⟨cycle,distinct,rim⟩ | ⟨cycle,distinct,rim⟩
    · exact prepare_from_actual_max_cycle (by omega) G H four cycle distinct maxG maxH (by omega) covers true rim
    · exact prepare_from_actual_max_cycle (by omega) G H four cycle distinct maxG maxH (by omega) covers false rim
  obtain ⟨P⟩ := prepared
  obtain ⟨Q,opposite⟩ := even_cycle_from_prepared six G H P covers
  exfalso
  cases flag : Q.red_first
  · have redRim : ∀ i,H.Adj (Q.cycle i) (Q.cycle (cycleStep i 1)) := by simpa [flag] using Q.red_rim
    have below : Q.length<2*q+2 := by
      apply Nat.lt_of_not_ge
      intro above
      exact wanted ⟨Q.length,above,Q.cycle,Q.cycle_injective,redRim⟩
    have oppositeG : ContainsExact G (2*q+2) := by simpa [flag] using opposite
    obtain ⟨vertices,injective,rim⟩ := oppositeG
    exact Q.max_first ⟨2*q+2,by omega,vertices,injective,rim⟩
  · have oppositeH : ContainsExact H (2*q+2) := by simpa [flag] using opposite
    obtain ⟨vertices,injective,rim⟩ := oppositeH
    exact wanted ⟨2*q+2,by omega,vertices,injective,rim⟩

#print axioms Erdos556External.PathCycleWindow.long_or_wanted_cycle
end Erdos556External.PathCycleWindow
