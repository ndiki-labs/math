module
import all Erdos556External.HamiltonianChordGeometry

/-! Private #556, Christian Hissibini.
WIP necessary parity geometry for Nikiforov--Schelp Lemma14.
The cycle has2r ACTUAL injectively labelled vertices. A cover of its
off-diagonal pairs by two actual graphs is sufficient; no assumption on
ambient vertices outside this cycle is introduced.
Not admitted separately from the intended parity-kernel consumer.
-/
namespace Erdos556External.EvenCycleParity
open RamseyC9 ExteriorBlockReduction HamiltonianChordGeometry
set_option autoImplicit false

private def parityIndex {r : Nat} (s : Fin 2) (i : Fin r) : Fin (2*r) :=
  ⟨2*i.val+s.val,by have := i.isLt;have := s.isLt;omega⟩

private def labels {N r : Nat} (cycle : Fin (2*r) → Fin N) (base : Fin (2*r))
    (s : Fin 2) (i : Fin r) := cycle (cycleStep base (parityIndex s i).val)

private theorem labels_injective {N r : Nat} (cycle : Fin (2*r) → Fin N)
    (injective : Function.Injective cycle) (base : Fin (2*r)) (s : Fin 2) :
    Function.Injective (labels cycle base s) := by
  intro i j same
  have indices := cycleRotation_injective base (injective same)
  have equal := congrArg (fun x : Fin (2*r) => x.val) indices
  change 2*i.val+s.val=2*j.val+s.val at equal
  exact Fin.ext (by omega)

private theorem labels_disjoint {N r : Nat} (cycle : Fin (2*r) → Fin N)
    (injective : Function.Injective cycle) (base : Fin (2*r)) (i j : Fin r) :
    labels cycle base 0 i ≠ labels cycle base 1 j := by
  intro same
  have indices := cycleRotation_injective base (injective same)
  have equal := congrArg (fun x : Fin (2*r) => x.val) indices
  change 2*i.val+0=2*j.val+1 at equal
  omega

private theorem parity_step {r : Nat} (base : Fin (2*r)) (s : Fin 2) (i : Fin r) :
    cycleStep (cycleStep base (parityIndex s i).val) 2=
      cycleStep base (parityIndex s (cycleStep i 1)).val := by
  have iBound := i.isLt
  by_cases last : i.val+1=r
  · have next : (cycleStep i 1).val=0 := by
      change (i.val+1)%r=0
      rw [last,Nat.mod_self]
    have turn : (parityIndex s i).val+2=2*r+s.val := by dsimp only [parityIndex];omega
    have right : (parityIndex s (cycleStep i 1)).val=s.val := by dsimp only [parityIndex];rw [next];omega
    calc
      _ = cycleStep base ((parityIndex s i).val+2) := cycleStep_add _ _ _
      _ = cycleStep base (2*r+s.val) := congrArg (cycleStep base) turn
      _ = cycleStep (cycleStep base (2*r)) s.val := (cycleStep_add _ _ _).symm
      _ = cycleStep base s.val := by rw [cycleStep_period]
      _ = _ := congrArg (cycleStep base) right.symm
  · have next : (cycleStep i 1).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
    have forward : (parityIndex s i).val+2=(parityIndex s (cycleStep i 1)).val := by
      dsimp only [parityIndex]
      rw [next]
      omega
    rw [cycleStep_add,forward]

private theorem complement_two_step {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoid : ¬ ContainsExact G (2*r-1)) (i : Fin (2*r)) :
    H.Adj (cycle i) (cycle (cycleStep i 2)) := by
  let zero : Fin (2*r) := ⟨0,by omega⟩
  let two : Fin (2*r) := ⟨2,by omega⟩
  have different : i ≠ cycleStep i 2 := by
    intro same
    have zeroStep : cycleStep i zero.val=i := by
      apply Fin.ext
      change (i.val+0)%(2*r)=i.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
    have equal : cycleStep i zero.val=cycleStep i two.val := zeroStep.trans same
    have impossible := congrArg (fun x : Fin (2*r) => x.val) (cycleRotation_injective i equal)
    change 0=2 at impossible
    omega
  rcases covers i (cycleStep i 2) different with chord | good
  · exact False.elim (avoid (short_cycle_of_two_step_chord G (by omega) cycle injective rim i chord))
  · exact good

private theorem parity_cycles {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoid : ¬ ContainsExact G (2*r-1)) (base : Fin (2*r)) (s : Fin 2) :
    Function.Injective (labels cycle base s) ∧
      ∀ i,H.Adj (labels cycle base s i) (labels cycle base s (cycleStep i 1)) := by
  refine ⟨labels_injective cycle injective base s,?_⟩
  intro i
  have step := complement_two_step three G H cycle injective rim covers avoid
    (cycleStep base (parityIndex s i).val)
  rw [parity_step base s i] at step
  exact step


private theorem covered_parities {N r : Nat} (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (base : Fin (2*r)) (i j : Fin r) :
    G.Adj (labels cycle base 0 i) (labels cycle base 1 j) ∨
      H.Adj (labels cycle base 0 i) (labels cycle base 1 j) :=
  covers _ _ (fun same => labels_disjoint cycle injective base i j (congrArg cycle same))

private theorem snoc_before {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (v : Fin N) (fresh : ∀ i,P.vertex i ≠ v)
    (edge : G.Adj b v) (i : Fin (d+2)) (before : i.val < d+1) :
    (P.snoc v fresh edge).vertex i=P.vertex ⟨i.val,before⟩ := by
  have cast : i=(⟨i.val,before⟩ : Fin (d+1)).castSucc := Fin.ext rfl
  exact (congrArg (P.snoc v fresh edge).vertex cast).trans (by
    simp only [Graph.SimplePath.snoc,Fin.lastCases_castSucc])

private theorem no_even_chord {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoidG : ¬ ContainsExact G (2*r-1)) (avoidH : ¬ ContainsExact H (2*r-1))
    (base : Fin (2*r)) (k : Fin r) :
    ¬ G.Adj (cycle base) (labels cycle base 0 k) := by
  intro chord
  let E := labels cycle base (0 : Fin 2)
  let O := labels cycle base (1 : Fin 2)
  have kPositive : 1 ≤ k.val := by
    apply Nat.le_of_not_gt
    intro zero
    have kZero : k.val=0 := by omega
    have same : cycleStep base (parityIndex (0 : Fin 2) k).val=base := by
      apply Fin.ext
      change (base.val+(2*k.val+0))%(2*r)=base.val
      rw [kZero,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
    have loop := chord
    change G.Adj (cycle base) (cycle (cycleStep base (parityIndex (0 : Fin 2) k).val)) at loop
    rw [same] at loop
    exact G.loopless _ loop
  let one : Fin r := ⟨1,by omega⟩
  let last : Fin r := ⟨r-1,by omega⟩
  let previous : Fin r := ⟨k.val-1,by have := k.isLt;omega⟩
  let b := cycleStep base (parityIndex (0 : Fin 2) k).val
  have first : G.Adj (cycle base) (cycle b) := chord
  have bNext : cycleStep b 1=cycleStep base (parityIndex (1 : Fin 2) k).val := by
    change cycleStep (cycleStep base (parityIndex (0 : Fin 2) k).val) 1=_
    rw [cycleStep_add]
    apply congrArg (cycleStep base)
    change 2*k.val+0+1=2*k.val+1
    omega
  have crossFirst : H.Adj (E one) (O k) := by
    rcases covered_parities G H cycle injective covers base one k with bad | good
    · apply False.elim
      apply avoidG
      apply short_cycle_of_shifted_chords G (by omega) cycle injective rim base b first
      rw [bNext]
      exact bad
    · exact good
  have endBack : cycleStep (cycleStep base (parityIndex (0 : Fin 2) last).val) 2=base := by
    rw [cycleStep_add,show (parityIndex (0 : Fin 2) last).val+2=2*r by
      change 2*(r-1)+0+2=2*r;omega,cycleStep_period]
  have oddForward :
      cycleStep (cycleStep base (parityIndex (1 : Fin 2) previous).val) 1=b := by
    rw [cycleStep_add]
    apply congrArg (cycleStep base)
    change 2*(k.val-1)+1+1=2*k.val+0
    omega
  have crossLast : H.Adj (E last) (O previous) := by
    rcases covered_parities G H cycle injective covers base last previous with bad | good
    · apply False.elim
      apply avoidG
      apply short_cycle_of_shifted_chords G (by omega) cycle injective rim
        (cycleStep base (parityIndex (0 : Fin 2) last).val)
        (cycleStep base (parityIndex (1 : Fin 2) previous).val) bad
      rw [endBack,oddForward]
      exact first
    · exact good
  obtain ⟨evenDistinct,evenRim⟩ := parity_cycles three G H cycle injective rim covers avoidG base 0
  obtain ⟨oddDistinct,oddRim⟩ := parity_cycles three G H cycle injective rim covers avoidG base 1
  have evenEnd : cycleStep one (r-2)=last := by
    apply Fin.ext
    change (1+(r-2))%r=r-1
    rw [show 1+(r-2)=r-1 by omega,Nat.mod_eq_of_lt (by omega)]
  have oddEnd : cycleStep k (r-1)=previous := by
    apply Fin.ext
    change (k.val+(r-1))%r=k.val-1
    rw [show k.val+(r-1)=(k.val-1)+r by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := k.isLt;omega)]
  let A := (H.path_along_cycle E evenDistinct evenRim one (show r-2 < r by omega)).reframe
    rfl (congrArg E evenEnd)
  let B := ((H.path_along_cycle O oddDistinct oddRim k (show r-1 < r by omega)).reframe
    rfl (congrArg O oddEnd)).reverse
  have freshA : ∀ i,A.vertex i ≠ O previous := by
    intro i
    exact labels_disjoint cycle injective base (cycleStep one i.val) previous
  have freshB : ∀ i,B.vertex i ≠ E one := by
    intro i
    exact (labels_disjoint cycle injective base one (cycleStep k i.rev.val)).symm
  let left := A.snoc (O previous) freshA crossLast
  let right := B.snoc (E one) freshB (H.symmetric crossFirst)
  have disjoint : ∀ i j,i.val < r-2+1 → j.val < r-1+1 → left.vertex i ≠ right.vertex j := by
    intro i j beforeI beforeJ same
    rw [snoc_before A _ freshA _ i beforeI,snoc_before B _ freshB _ j beforeJ] at same
    exact labels_disjoint cycle injective base _ _ same
  obtain ⟨vertices,distinct,edges⟩ := H.cycle_of_two_paths left right (by omega) (by omega) disjoint
  have actual : ContainsExact H ((r-2+1)+(r-1+1)) := ⟨vertices,distinct,edges⟩
  have length : (r-2+1)+(r-1+1)=2*r-1 := by omega
  rw [length] at actual
  exact avoidH actual


private theorem even_offset {r : Nat} (u v : Fin (2*r)) (parity : u.val%2=v.val%2) :
    ∃ k : Fin r,cycleStep u (2*k.val)=v := by
  have uBound := u.isLt
  have vBound := v.isLt
  by_cases ordered : u.val ≤ v.val
  · let d := v.val-u.val
    have doubled : 2*(d/2)=d := by dsimp only [d];omega
    let k : Fin r := ⟨d/2,by dsimp only [d] at *;omega⟩
    refine ⟨k,Fin.ext ?_⟩
    change (u.val+2*(d/2))%(2*r)=v.val
    rw [doubled,show u.val+d=v.val by dsimp only [d];omega,Nat.mod_eq_of_lt vBound]
  · let d := v.val+2*r-u.val
    have doubled : 2*(d/2)=d := by dsimp only [d];omega
    let k : Fin r := ⟨d/2,by dsimp only [d] at *;omega⟩
    refine ⟨k,Fin.ext ?_⟩
    change (u.val+2*(d/2))%(2*r)=v.val
    rw [doubled,show u.val+d=v.val+2*r by dsimp only [d];omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt vBound]

/-- General parity-kernel step of Nikiforov--Schelp Lemma14.
All same-parity pairs on the actual even cycle are absent in its colour
and present in the other covering colour. Both exact odd-cycle
exclusions are explicit, and the conclusion concerns the same labels. -/
theorem parity_cliques_of_even_cycle {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoidG : ¬ ContainsExact G (2*r-1)) (avoidH : ¬ ContainsExact H (2*r-1))
    (u v : Fin (2*r)) (different : u ≠ v) (parity : u.val%2=v.val%2) :
    ¬ G.Adj (cycle u) (cycle v) ∧ H.Adj (cycle u) (cycle v) := by
  obtain ⟨k,offset⟩ := even_offset u v parity
  have image : labels cycle u (0 : Fin 2) k=cycle v := by
    change cycle (cycleStep u (2*k.val+0))=cycle v
    rw [Nat.add_zero,offset]
  have absent : ¬ G.Adj (cycle u) (cycle v) := by
    have noChord := no_even_chord three G H cycle injective rim covers avoidG avoidH u k
    rwa [image] at noChord
  exact ⟨absent,(covers u v different).resolve_left absent⟩

#check parity_cliques_of_even_cycle
#print axioms parity_cliques_of_even_cycle


private theorem zero_rotation {r : Nat} (positive : 1 ≤ r) (s : Fin 2) (i : Fin r) :
    cycleStep (⟨0,by omega⟩ : Fin (2*r)) (parityIndex s i).val=parityIndex s i := by
  apply Fin.ext
  change (0+(parityIndex s i).val)%(2*r)=(parityIndex s i).val
  rw [Nat.zero_add,Nat.mod_eq_of_lt (parityIndex s i).isLt]

private theorem canonical_parity {r : Nat} (s : Fin 2) (i : Fin r) :
    (parityIndex s i).val%2=s.val := by
  have := s.isLt
  change (2*i.val+s.val)%2=s.val
  omega

private theorem canonical_class_clique {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoidG : ¬ ContainsExact G (2*r-1)) (avoidH : ¬ ContainsExact H (2*r-1))
    (s : Fin 2) (i j : Fin r) (different : i ≠ j) :
    H.Adj (labels cycle ⟨0,by omega⟩ s i) (labels cycle ⟨0,by omega⟩ s j) := by
  have indexDifferent : parityIndex s i ≠ parityIndex s j := by
    intro same
    have equal := congrArg (fun x : Fin (2*r) => x.val) same
    change 2*i.val+s.val=2*j.val+s.val at equal
    exact different (Fin.ext (by omega))
  have parity : (parityIndex s i).val%2=(parityIndex s j).val%2 := by
    rw [canonical_parity,canonical_parity]
  have edge := (parity_cliques_of_even_cycle three G H cycle injective rim covers avoidG avoidH
    (parityIndex s i) (parityIndex s j) indexDifferent parity).2
  dsimp only [labels]
  rw [zero_rotation (r := r) (by omega) s i,zero_rotation (r := r) (by omega) s j]
  exact edge

private theorem incident_cross_edges {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoidG : ¬ ContainsExact G (2*r-1)) (avoidH : ¬ ContainsExact H (2*r-1))
    (a b c d : Fin r)
    (first : H.Adj (labels cycle ⟨0,by omega⟩ 0 a) (labels cycle ⟨0,by omega⟩ 1 b))
    (second : H.Adj (labels cycle ⟨0,by omega⟩ 0 c) (labels cycle ⟨0,by omega⟩ 1 d)) :
    a=c ∨ b=d := by
  classical
  by_cases sameA : a=c
  · exact Or.inl sameA
  by_cases sameB : b=d
  · exact Or.inr sameB
  apply False.elim
  let base : Fin (2*r) := ⟨0,by omega⟩
  let E := labels cycle base (0 : Fin 2)
  let O := labels cycle base (1 : Fin 2)
  have evenDistinct := labels_injective cycle injective base 0
  have oddDistinct := labels_injective cycle injective base 1
  have evenClique := canonical_class_clique three G H cycle injective rim covers avoidG avoidH (0 : Fin 2)
  have oddClique := canonical_class_clique three G H cycle injective rim covers avoidG avoidH (1 : Fin 2)
  obtain ⟨A,inA⟩ := H.clique_paths E evenDistinct evenClique a c sameA
    (by omega : 0 < r-1) (by omega : r-1 < r)
  obtain ⟨B,inB⟩ := H.clique_paths O oddDistinct oddClique d b (fun equal => sameB equal.symm)
    (by omega : 0 < r-2) (by omega : r-2 < r)
  have freshA : ∀ i,A.vertex i ≠ O d := by
    intro i
    obtain ⟨j,eq⟩ := inA i
    rw [eq]
    exact labels_disjoint cycle injective base j d
  have freshB : ∀ i,B.vertex i ≠ E a := by
    intro i
    obtain ⟨j,eq⟩ := inB i
    rw [eq]
    exact (labels_disjoint cycle injective base a j).symm
  let left := A.snoc (O d) freshA second
  let right := B.snoc (E a) freshB (H.symmetric first)
  have disjoint : ∀ i j,i.val < r-1+1 → j.val < r-2+1 → left.vertex i ≠ right.vertex j := by
    intro i j beforeI beforeJ same
    rw [snoc_before A _ freshA _ i beforeI,snoc_before B _ freshB _ j beforeJ] at same
    obtain ⟨u,eu⟩ := inA ⟨i.val,beforeI⟩
    obtain ⟨v,ev⟩ := inB ⟨j.val,beforeJ⟩
    rw [eu,ev] at same
    exact labels_disjoint cycle injective base u v same
  obtain ⟨vertices,distinct,edges⟩ := H.cycle_of_two_paths left right (by omega) (by omega) disjoint
  have actual : ContainsExact H ((r-1+1)+(r-2+1)) := ⟨vertices,distinct,edges⟩
  have length : (r-1+1)+(r-2+1)=2*r-1 := by omega
  rw [length] at actual
  exact avoidH actual

private def skipIndex {r : Nat} (centre : Fin r) (i : Fin (r-1)) : Fin r :=
  ⟨if i.val < centre.val then i.val else i.val+1,by
    have := i.isLt
    have := centre.isLt
    split <;> omega⟩

private theorem skipIndex_injective {r : Nat} (centre : Fin r) : Function.Injective (skipIndex centre) := by
  intro i j same
  have equal := congrArg (fun x : Fin r => x.val) same
  dsimp only [skipIndex] at equal
  split at equal <;> split at equal <;> exact Fin.ext (by omega)

private theorem skipIndex_fresh {r : Nat} (centre : Fin r) (i : Fin (r-1)) : skipIndex centre i ≠ centre := by
  intro same
  have equal := congrArg (fun x : Fin r => x.val) same
  dsimp only [skipIndex] at equal
  split at equal <;> omega

/-- The exact two-clique version of Nikiforov--Schelp Lemma14 required
by the nucleus consumer. The two cliques have orders r-1,r, lie on the
SAME actual cycle and are disjoint, with a complete cut in its colour.
The full Ramsey extraction of the input even cycle is still separate. -/
theorem two_clique_kernel_of_even_cycle {N r : Nat} (three : 3 ≤ r) (G H : Graph N)
    (cycle : Fin (2*r) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j))
    (avoidG : ¬ ContainsExact G (2*r-1)) (avoidH : ¬ ContainsExact H (2*r-1)) :
    ∃ (left : Fin (r-1) → Fin N) (right : Fin r → Fin N),
      Function.Injective left ∧ Function.Injective right ∧
      (∀ i,∃ j,left i=cycle j) ∧ (∀ i,∃ j,right i=cycle j) ∧
      (∀ i j,left i ≠ right j) ∧
      (∀ i j,i ≠ j → H.Adj (left i) (left j)) ∧
      (∀ i j,i ≠ j → H.Adj (right i) (right j)) ∧
      (∀ i j,G.Adj (left i) (right j)) := by
  classical
  let base : Fin (2*r) := ⟨0,by omega⟩
  let E := labels cycle base (0 : Fin 2)
  let O := labels cycle base (1 : Fin 2)
  have evenDistinct := labels_injective cycle injective base 0
  have oddDistinct := labels_injective cycle injective base 1
  have evenClique := canonical_class_clique three G H cycle injective rim covers avoidG avoidH (0 : Fin 2)
  have oddClique := canonical_class_clique three G H cycle injective rim covers avoidG avoidH (1 : Fin 2)
  rcases star_of_incident (edge := fun i j => H.Adj (E i) (O j)) (⟨0,by omega⟩ : Fin r)
    (incident_cross_edges three G H cycle injective rim covers avoidG avoidH) with ⟨p,star⟩ | ⟨p,star⟩
  · let left := fun i => E (skipIndex p i)
    refine ⟨left,O,evenDistinct.comp (skipIndex_injective p),oddDistinct,?_,?_,?_,?_,oddClique,?_⟩
    · intro i
      exact ⟨_,rfl⟩
    · intro i
      exact ⟨_,rfl⟩
    · intro i j
      exact labels_disjoint cycle injective base (skipIndex p i) j
    · intro i j different
      exact evenClique _ _ (fun same => different (skipIndex_injective p same))
    · intro i j
      rcases covered_parities G H cycle injective covers base (skipIndex p i) j with good | bad
      · exact good
      · exact False.elim (skipIndex_fresh p i (star _ _ bad))
  · let left := fun i => O (skipIndex p i)
    refine ⟨left,E,oddDistinct.comp (skipIndex_injective p),evenDistinct,?_,?_,?_,?_,evenClique,?_⟩
    · intro i
      exact ⟨_,rfl⟩
    · intro i
      exact ⟨_,rfl⟩
    · intro i j
      exact (labels_disjoint cycle injective base j (skipIndex p i)).symm
    · intro i j different
      exact oddClique _ _ (fun same => different (skipIndex_injective p same))
    · intro i j
      rcases covered_parities G H cycle injective covers base j (skipIndex p i) with good | bad
      · exact G.symmetric good
      · exact False.elim (skipIndex_fresh p i (star _ _ bad))

#check two_clique_kernel_of_even_cycle
#print axioms two_clique_kernel_of_even_cycle

end Erdos556External.EvenCycleParity

