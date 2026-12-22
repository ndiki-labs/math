module
import all RamseyC9.KopylovNine
import all Erdos556External.ExteriorBlockReduction

/-! Private #556, Christian Hissibini. Necessary KR4.4 structural chord
consumer. Actual red cycle insertion with one genuine exterior vertex,
all disjointness constructed. Candidate, not admitted.
-/
namespace Erdos556External.MaximalCycleChordForcing
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem snoc_avoids {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (finish : Fin N) (fresh : ∀ i,P.vertex i≠finish)
    (edge : G.Adj b finish) (v : Fin N) (old : ∀ i,P.vertex i≠v) (last : finish≠v) :
    ∀ i,(P.snoc finish fresh edge).vertex i≠v := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using last
  | cast i => simpa only [Graph.SimplePath.snoc,Fin.lastCases_castSucc] using old i

theorem cycle_from_exterior_pair_and_shifted_chord {N L : Nat} (four : 4≤L) (G : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (base : Fin L) (u : Fin N) (uOutside : ∀ i,cycle i≠u)
    (u0 : G.Adj u (cycle (cycleStep base 0))) (u2 : G.Adj u (cycle (cycleStep base 2)))
    (chord : G.Adj (cycle (cycleStep base 1)) (cycle (cycleStep base 3))) :
    ContainsExact G (L+1) := by
  let x := fun j => cycle (cycleStep base j)
  have zeroStep : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%L=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  have turn : cycleStep (cycleStep base 3) (L-3)=cycleStep base 0 := by
    rw [cycleStep_add,show 3+(L-3)=L by omega,cycleStep_period,zeroStep]
  let arc := (G.path_along_cycle cycle distinct rim (cycleStep base 3)
    (l:=L-3) (by omega)).reframe rfl (congrArg cycle turn)
  have arcOutside (w : Fin N) (outside : ∀ i,cycle i≠w) : ∀ i,arc.vertex i≠w := by
    intro i
    exact outside _
  have arcAvoid (j : Nat) (positive : 1≤j) (small : j≤2) : ∀ i,arc.vertex i≠x j := by
    intro i equal
    have bound := i.isLt
    change cycle (cycleStep (cycleStep base 3) i.val)=cycle (cycleStep base j) at equal
    have shifted := distinct equal
    rw [cycleStep_add] at shifted
    let position : Fin L := ⟨(3+i.val)%L,Nat.mod_lt _ (by omega)⟩
    let target : Fin L := ⟨j,by omega⟩
    have normal : cycleStep base position.val=cycleStep base (3+i.val) := by
      apply Fin.ext
      exact Nat.add_mod_mod _ _ _
    have indices := cycleRotation_injective base (show cycleStep base position.val=cycleStep base target.val from normal.trans shifted)
    have values := congrArg (fun q : Fin L => q.val) indices
    change (3+i.val)%L=j at values
    by_cases boundary : 3+i.val=L
    · rw [boundary,Nat.mod_self] at values;omega
    · rw [Nat.mod_eq_of_lt (show 3+i.val<L by omega)] at values;omega
  have arcU := arcOutside u uOutside
  let first := arc.snoc u arcU (G.symmetric u0)
  have firstAvoid2 : ∀ i,first.vertex i≠x 2 :=
    snoc_avoids arc u arcU (G.symmetric u0) _ (arcAvoid 2 (by omega) (by omega))
      (Ne.symm (uOutside _))
  let second := first.snoc (x 2) firstAvoid2 u2
  have x2x1 : x 2≠x 1 := by
    intro equal
    have indices := cycleRotation_injective base (show cycleStep base (⟨2,by omega⟩ : Fin L).val=
      cycleStep base (⟨1,by omega⟩ : Fin L).val from distinct equal)
    have values := congrArg (fun q : Fin L => q.val) indices
    change 2=1 at values
    omega
  have firstAvoid1 : ∀ i,first.vertex i≠x 1 :=
    snoc_avoids arc u arcU (G.symmetric u0) _ (arcAvoid 1 (by omega) (by omega))
      (Ne.symm (uOutside _))
  have secondAvoid1 : ∀ i,second.vertex i≠x 1 :=
    snoc_avoids first (x 2) firstAvoid2 u2 _ firstAvoid1 x2x1
  have backwards : G.Adj (x 2) (x 1) := by
    have edge := G.symmetric (rim (cycleStep base 1))
    rw [cycleStep_add] at edge
    exact edge
  let third := second.snoc (x 1) secondAvoid1 backwards
  have actual : ContainsExact G (L-3+1+1+1+1) :=
    ⟨third.vertex,third.injective,G.cycle_embedding_of_closed_path third chord⟩
  have length : L-3+1+1+1+1=L+1 := by omega
  rwa [length] at actual

theorem forward_chord_blue {N L : Nat} (four : 4≤L) (R B : Graph N)
    (covers : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (u : Fin N)
    (uOutside : ∀ i,u≠cycle i)
    (u0 : R.Adj u (cycle (cycleStep base 0))) (u2 : R.Adj u (cycle (cycleStep base 2))) :
    B.Adj (cycle (cycleStep base 1)) (cycle (cycleStep base 3)) := by
  have different : cycle (cycleStep base 1)≠cycle (cycleStep base 3) := by
    intro equal
    have indices := cycleRotation_injective base
      (show cycleStep base (⟨1,by omega⟩ : Fin L).val=cycleStep base (⟨3,by omega⟩ : Fin L).val from distinct equal)
    have values := congrArg (fun i : Fin L => i.val) indices
    change 1=3 at values
    omega
  rcases covers _ _ different with red | blue
  · obtain ⟨vertices,injective,edges⟩ := cycle_from_exterior_pair_and_shifted_chord four R cycle distinct rim base u
      (fun i => Ne.symm (uOutside i)) u0 u2 red
    exact False.elim (maximal ⟨L+1,by omega,vertices,injective,edges⟩)
  · exact blue

private theorem reverse_next {L : Nat} (two : 2≤L) (i : Fin L) :
    cycleStep (cycleStep i 1).rev 1=i.rev := by
  apply Fin.ext
  have bound := i.isLt
  by_cases last : i.val+1=L
  · change (L-((i.val+1)%L+1)+1)%L=L-(i.val+1)
    rw [last,Nat.mod_self,show L-(0+1)+1=L by omega,Nat.mod_self]
    omega
  · have low : i.val+1<L := by omega
    change (L-((i.val+1)%L+1)+1)%L=L-(i.val+1)
    rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt (show L-(i.val+1+1)+1<L by omega)]
    omega

private theorem rotate_next {L : Nat} (base i : Fin L) :
    cycleStep (cycleStep base i.val) 1=cycleStep base (cycleStep i 1).val := by
  apply Fin.ext
  change ((base.val+i.val)%L+1)%L=(base.val+(i.val+1)%L)%L
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem backward_chord_blue {N L : Nat} (four : 4≤L) (R B : Graph N)
    (covers : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (u : Fin N)
    (uOutside : ∀ i,u≠cycle i)
    (u0 : R.Adj u (cycle (cycleStep base 0))) (u2 : R.Adj u (cycle (cycleStep base 2))) :
    B.Adj (cycle (cycleStep base (L-1))) (cycle (cycleStep base 1)) := by
  let C : Fin L → Fin N := fun i => cycle (cycleStep base i.rev.val)
  let start : Fin L := ⟨L-3,by omega⟩
  have cDistinct : Function.Injective C := by
    intro i j equal
    exact Fin.rev_inj.mp (cycleRotation_injective base (distinct equal))
  have cRim : ∀ i,R.Adj (C i) (C (cycleStep i 1)) := by
    intro i
    have edge := R.symmetric (rim (cycleStep base (cycleStep i 1).rev.val))
    rw [rotate_next,reverse_next (by omega)] at edge
    exact edge
  have localPosition (j : Nat) (small : j≤3) :
      C (cycleStep start j)=cycle (cycleStep base (if j≤2 then 2-j else L+2-j)) := by
    apply congrArg cycle
    apply congrArg (cycleStep base)
    by_cases before : j≤2
    · simp only [ite_eq_left before]
      change L-((L-3+j)%L+1)=2-j
      rw [Nat.mod_eq_of_lt (show L-3+j<L by omega)]
      omega
    · simp only [ite_eq_right before]
      change L-((L-3+j)%L+1)=L+2-j
      rw [show L-3+j=L+(j-3) by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (show j-3<L by omega)]
      omega
  have first : R.Adj u (C (cycleStep start 0)) := by
    rw [localPosition 0 (by omega)]
    exact u2
  have second : R.Adj u (C (cycleStep start 2)) := by
    rw [localPosition 2 (by omega)]
    exact u0
  have edge := forward_chord_blue four R B covers C cDistinct cRim maximal start u
    (fun i => uOutside _) first second
  rw [localPosition 1 (by omega),localPosition 3 (by omega)] at edge
  exact B.symmetric edge

#check forward_chord_blue
#check backward_chord_blue
end Erdos556External.MaximalCycleChordForcing
