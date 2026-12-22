module
import all Erdos556External.AlternatingCycleWindow

/-! Private #556, Christian Hissibini. Necessary KR2001 Lemma4.3 entry.
Construct an actual one-position extension before using maximality.
The additive span guard treats small lengths without Nat underflow.
WIP, outside admitted inventory.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

def Window.lastIndex {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N} {E : List (Fin N)}
    (W : Window H cycle E m) : Fin W.anchors := ⟨W.anchors-1,by have := W.positive;omega⟩

def Window.lastOffset {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N} {E : List (Fin N)}
    (W : Window H cycle E m) : Nat := W.offset W.lastIndex

private theorem offset_le_last {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N} {E : List (Fin N)}
    (W : Window H cycle E m) (i : Fin W.anchors) : W.offset i≤W.lastOffset := by
  have bound := i.isLt
  have positive := W.positive
  by_cases before : i.val<W.anchors-1
  · exact Nat.le_of_lt (W.strict i W.lastIndex before)
  · have equal : i=W.lastIndex := Fin.ext (show i.val=W.anchors-1 by omega)
    rw [equal]
    exact Nat.le_refl _

noncomputable def Window.append {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (slack : W.anchors+1<m)
    (gap : Nat) (gapSize : gap=1 ∨ gap=2) (room : W.lastOffset+gap+4≤L)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (left : H.Adj (W.outer (Fin.last W.anchors)) (cycle (cycleStep W.base (W.lastOffset+gap))))
    (right : H.Adj (cycle (cycleStep W.base (W.lastOffset+gap))) fresh) : Window H cycle E m := by
  let outer : Fin (W.anchors+1+1) → Fin N := Fin.lastCases fresh W.outer
  let offset : Fin (W.anchors+1) → Nat := Fin.lastCases (W.lastOffset+gap) W.offset
  have gapPositive : 1≤gap := by rcases gapSize with first | second <;> omega
  refine {
    anchors := W.anchors+1
    positive := by omega
    bounded := by omega
    outer := outer
    outer_injective := injective_lastCases fresh W.outer_injective (fun i => Ne.symm (freshAvoid i))
    outer_mem := ?_
    base := W.base
    offset := offset
    first_zero := ?_
    strict := ?_
    step := ?_
    span := ?_
    left_edge := ?_
    right_edge := ?_ }
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [outer,Fin.lastCases_last] using freshIn
    | cast i => simpa only [outer,Fin.lastCases_castSucc] using W.outer_mem i
  · have zeroIndex : (⟨0,by omega⟩ : Fin (W.anchors+1))=(⟨0,by have := W.positive;omega⟩ : Fin W.anchors).castSucc := Fin.ext rfl
    change offset (⟨0,by omega⟩ : Fin (W.anchors+1))=0
    rw [zeroIndex]
    simpa only [offset,Fin.lastCases_castSucc] using W.first_zero
  · intro i j less
    induction i using Fin.lastCases with
    | last => have bound := j.isLt;change W.anchors<j.val at less;omega
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have cap := offset_le_last W i
        simp only [offset,Fin.lastCases_castSucc,Fin.lastCases_last]
        omega
      | cast j =>
        simpa only [offset,Fin.lastCases_castSucc] using W.strict i j less
  · intro i
    have bound := i.isLt
    have oldLow : i.val<W.anchors := by omega
    by_cases boundary : i.val+1=W.anchors
    · have current : (⟨i.val,by omega⟩ : Fin (W.anchors+1))=W.lastIndex.castSucc :=
        Fin.ext (show i.val=W.anchors-1 by omega)
      have following : (⟨i.val+1,by omega⟩ : Fin (W.anchors+1))=Fin.last W.anchors := Fin.ext boundary
      change offset ⟨i.val+1,by omega⟩=offset ⟨i.val,by omega⟩+1 ∨
        offset ⟨i.val+1,by omega⟩=offset ⟨i.val,by omega⟩+2
      rw [current,following]
      simp only [offset,Fin.lastCases_castSucc,Fin.lastCases_last]
      change W.lastOffset+gap=W.lastOffset+1 ∨ W.lastOffset+gap=W.lastOffset+2
      rcases gapSize with first | second
      · exact Or.inl (congrArg (fun n => W.lastOffset+n) first)
      · exact Or.inr (congrArg (fun n => W.lastOffset+n) second)
    · have nextLow : i.val+1<W.anchors := by omega
      have current : (⟨i.val,by omega⟩ : Fin (W.anchors+1))=(⟨i.val,oldLow⟩ : Fin W.anchors).castSucc := Fin.ext rfl
      have following : (⟨i.val+1,by omega⟩ : Fin (W.anchors+1))=(⟨i.val+1,nextLow⟩ : Fin W.anchors).castSucc := Fin.ext rfl
      change offset ⟨i.val+1,by omega⟩=offset ⟨i.val,by omega⟩+1 ∨
        offset ⟨i.val+1,by omega⟩=offset ⟨i.val,by omega⟩+2
      rw [current,following]
      simp only [offset,Fin.lastCases_castSucc]
      exact W.step ⟨i.val,by omega⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [offset,Fin.lastCases_last];omega
    | cast i => simpa only [offset,Fin.lastCases_castSucc] using W.span i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [outer,offset,Fin.lastCases_castSucc,Fin.lastCases_last] using left
    | cast i => simpa only [outer,offset,Fin.lastCases_castSucc] using W.left_edge i
  · intro i
    induction i using Fin.lastCases with
    | last =>
      have nextLast : (Fin.last W.anchors).succ=Fin.last (W.anchors+1) := Fin.ext rfl
      change H.Adj (cycle (cycleStep W.base (offset (Fin.last W.anchors)))) (outer (Fin.last W.anchors).succ)
      rw [nextLast]
      simpa only [outer,offset,Fin.lastCases_last] using right
    | cast i =>
      have nextIndex : i.castSucc.succ=i.succ.castSucc := Fin.ext rfl
      change H.Adj (cycle (cycleStep W.base (offset i.castSucc))) (outer i.castSucc.succ)
      rw [nextIndex]
      simpa only [outer,offset,Fin.lastCases_castSucc] using W.right_edge i

noncomputable def Window.replaceLast {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m)
    (fresh : Fin N) (freshIn : fresh∈E) (freshAvoid : ∀ i,fresh≠W.outer i)
    (edge : H.Adj (cycle (cycleStep W.base W.lastOffset)) fresh) : Window H cycle E m := by
  let old : Fin W.anchors → Fin N := fun i => W.outer i.castSucc
  let outer : Fin (W.anchors+1) → Fin N := Fin.lastCases fresh old
  have oldDistinct : Function.Injective old := by
    intro i j equal
    have indices := W.outer_injective equal
    exact Fin.ext (congrArg (fun k : Fin (W.anchors+1) => k.val) indices)
  refine { W with
    outer := outer
    outer_injective := injective_lastCases fresh oldDistinct (fun i => Ne.symm (freshAvoid i.castSucc))
    outer_mem := ?_
    left_edge := ?_
    right_edge := ?_ }
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [outer,Fin.lastCases_last] using freshIn
    | cast i => simpa only [outer,old,Fin.lastCases_castSucc] using W.outer_mem i.castSucc
  · intro i
    simpa only [outer,old,Fin.lastCases_castSucc] using W.left_edge i
  · intro i
    by_cases boundary : i.val+1=W.anchors
    · have last : i.succ=Fin.last W.anchors := Fin.ext boundary
      have index : i=W.lastIndex := Fin.ext (show i.val=W.anchors-1 by omega)
      rw [last,index]
      simpa only [Window.lastOffset,outer,Fin.lastCases_last] using edge
    · have low : i.val+1<W.anchors := by have := i.isLt;omega
      let next : Fin W.anchors := ⟨i.val+1,low⟩
      have index : i.succ=next.castSucc := Fin.ext rfl
      rw [index]
      simpa only [outer,old,Fin.lastCases_castSucc,index] using W.right_edge i

private theorem replaceLast_avoid {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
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

private theorem no_consecutive_contacts {N L : Nat} (four : 4≤L) (G : Graph N)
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

private theorem Prepared.no_blue_append {N m : Nat} {G H : Graph N} (P : Prepared G H m)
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

private theorem red_sides {N L : Nat} (four : 4≤L) (R B : Graph N)
    (covers : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (w : Fin N) (outside : ∀ i,w≠cycle i)
    (base : Fin L) (a : Nat) (contact : R.Adj w (cycle (cycleStep base (a+1)))) :
    B.Adj w (cycle (cycleStep base a)) ∧ B.Adj w (cycle (cycleStep base (a+2))) := by
  constructor
  · rcases covers w _ (outside _) with red | blue
    · have impossible := no_consecutive_contacts four R cycle distinct rim maximal w
        (fun i => Ne.symm (outside i)) (cycleStep base a) red
      rw [cycleStep_add] at impossible
      exact False.elim (impossible contact)
    · exact blue
  · rcases covers w _ (outside _) with red | blue
    · have impossible := no_consecutive_contacts four R cycle distinct rim maximal w
        (fun i => Ne.symm (outside i)) (cycleStep base (a+1)) contact
      rw [cycleStep_add,show a+1+1=a+2 by omega] at impossible
      exact False.elim (impossible red)
    · exact blue

private theorem replace_append_impossible {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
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
  have fresh := replaceLast_avoid W first firstIn firstAvoid lastEdge second secondAvoid different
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
private theorem Prepared.forced_endpoint_contacts {N m : Nat} {G H : Graph N} (P : Prepared G H m)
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
    have actual := red_sides P.four R B coverRB P.cycle P.cycle_injective P.red_rim maxR
      w (P.outside w inside) W.base (W.lastOffset+j)
    have red : R.Adj w (P.cycle (cycleStep W.base (W.lastOffset+j+1))) := by
      simpa only [x,Nat.add_assoc] using contact
    simpa only [x,Nat.add_assoc] using actual red
  obtain ⟨fresh,distinct,inE,avoidOuter,avoidPath⟩ := P.reserves 2 (by have := P.stock;omega)
  have noAppend (j : Nat) (gapSize : j=1 ∨ j=2) (i : Fin 2) :
      ¬(B.Adj finish (x j) ∧ B.Adj (x j) (fresh i)) :=
    P.no_blue_append slack j gapSize (by rcases gapSize with first | second <;> omega)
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
    exact replace_append_impossible W P.maximum slack 2 (Or.inr rfl) (by omega)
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
      exact False.elim (replace_append_impossible W P.maximum slack 1 (Or.inl rfl) (by omega)
        (fresh i) (fresh j) (inE i) (inE j) (avoidOuter i) (avoidOuter j)
        (fun equal => different (distinct equal))
        (by simpa only [x,Nat.add_zero] using B.symmetric blue)
        firstSides.1 (B.symmetric secondSides.1))
  exact ⟨fresh,distinct,inE,avoidPath,endRed,endBlue2,fun i => ⟨by simpa only [x,Nat.add_zero] using freshRed0 i,freshRed2 i⟩⟩

theorem recruit_forced_contacts {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      P.window.anchors+1<m → P.window.lastOffset+6≤P.length →
      ∃ fresh : Fin 2 → Fin (3*m+1),Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
        (∀ i k,fresh i≠P.path.vertex k) ∧
        (if P.red_first then G else H).Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
        (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) ∧
        ∀ i,(if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
          (if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) := by
  obtain ⟨P⟩ := prepare_from_no_consecutive_cycles six G H covers noGodd noHodd noGeven noHeven
  exact ⟨P,fun slack room => P.forced_endpoint_contacts covers slack room⟩

#check recruit_forced_contacts
#print axioms recruit_forced_contacts
end Erdos556External.AlternatingCycleWindow
